(* etna-rocq-rbt insert_1. S = insert(k, v, t); Sb = RE.rbt.gen.Sb_insert_1, Sf = RE.rbt.gen.Sf;
   valid x = isRBT t; P = InsertPost (every k2) ∧ InsertModel (as in the Lean proof); b = Pred.member. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_insert_1 SpecSb_insert_1.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.insert_1 Require Import Pred.
Module Sb := Sb_insert_1.
Module SpecSb := SpecSb_insert_1.
Local Open Scope Z_scope.

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  (forall k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSb.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.
Definition P_sf (x : Input) : Prop :=
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.

Lemma post_false t0 k0 k2 v0 : SpecSf.isRBT t0 = true ->
  Sf.find k2 (Sb.insert k0 v0 t0) <> (if k0 =? k2 then Some v0 else Sf.find k2 t0) ->
  SpecSb.prop_InsertPost t0 k0 k2 v0 = Some false.
Proof.
  intros Hv Hne. unfold SpecSb.prop_InsertPost, implies. rewrite impBB.
  change (SpecSb.isRBT t0) with (SpecSf.isRBT t0). rewrite Hv. f_equal. cbv zeta.
  change Sb.find with Sf.find.
  destruct (Z.eqb_spec k0 k2); apply dec_false; auto.
Qed.

Lemma sb_insert k0 v0 t0 : Sb.insert k0 v0 t0 = T B E k0 v0 E.
Proof. destruct k0, t0; reflexivity. Qed.

Lemma member_key x : valid x -> member x = true -> exists k2, InT k2 x.(t) /\ k2 <> x.(k).
Proof.
  intros Hv. apply valid_iff in Hv as (Bt & _ & _).
  destruct x as [k0 v0 [|c l k' v' r]]; unfold member; simpl in *; [discriminate|].
  intros H. destruct (Z.eqb_spec k' k0); [|exists k'; auto].
  subst. destruct Bt as (Hl & Hr & _). destruct l as [|cl ll kl vl lr].
  - destruct r as [|cr rl kr vr rr]; simpl in H; [discriminate|].
    exists kr. simpl in Hr. split; [simpl; auto|lia].
  - exists kl. simpl in Hl. split; [simpl; auto|lia].
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ an InsertPost instance fails on Sb, at a key k2 of t. *)
Theorem bug_soundness x : valid x -> member x = true ->
  exists k2, InT k2 x.(t) /\ SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some false.
Proof.
  intros Hv Hm. destruct (member_key x Hv Hm) as [k2 [Hin Hne]].
  exists k2. split; auto. apply post_false; [exact Hv|].
  pose proof Hv as (Bt & _ & _)%valid_iff.
  destruct (find_InT_some k2 _ Bt Hin) as [w Hw].
  rewrite sb_insert, Hw. destruct (Z.eqb_spec x.(k) k2); [lia|]. simpl.
  destruct (k2 <?? x.(k)); [discriminate|]. destruct (x.(k) <?? k2); [discriminate|lia].
Qed.

Lemma bug_soundness_k x : valid x -> member x = true -> exists k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some false.
Proof. intros Hv Hm. destruct (bug_soundness x Hv Hm) as (k2 & _ & H). eauto. Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [HP _]. destruct (bug_soundness x Hv Hm) as [k2 [_ H]]. exact (HP k2 H). Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Theorem fix_soundness x : member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  rewrite sb_insert, insert_ins.
  destruct x as [k0 v0 [|c l k' v' r]]; unfold member; simpl; intros H; [reflexivity|].
  apply negb_false_iff, andb_true_iff in H as [Hleaf Hk]. apply Z.eqb_eq in Hk. subst.
  destruct l, r; simpl in Hleaf; try discriminate.
  rewrite ltdec_r, ltdec_r by lia. destruct c; reflexivity.
Qed.

(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input). *)
Theorem fix_correctness x : valid x -> member x = true ->
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some true) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) = Some true.
Proof. intros Hv _. split; [intros k2; apply sf_InsertPost|apply sf_InsertModel]; auto. Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> P_sf x.
Proof.
  intros Hv Hm. destruct (fix_correctness x Hv Hm) as [H1 H2].
  split; [intros k2; rewrite H1|rewrite H2]; discriminate.
Qed.

(* EXACT FOOTPRINT, r = ¬b. *)
Lemma prop_congr t0 k0 k2 v0 :
  Sb.insert k0 v0 t0 = Sf.insert k0 v0 t0 ->
  SpecSb.prop_InsertPost t0 k0 k2 v0 = SpecSf.prop_InsertPost t0 k0 k2 v0.
Proof. intros H. unfold SpecSb.prop_InsertPost, SpecSf.prop_InsertPost. rewrite H. reflexivity. Qed.

Theorem footprint_sound x : valid x -> member x = false ->
  Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof. intros Hv Hm. apply fix_soundness; auto. Qed.

Theorem footprint_exact x : valid x -> member x = true ->
  Sb.insert x.(k) x.(v) x.(t) <> Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm Heq. destruct (bug_soundness_k x Hv Hm) as [k2 Hb].
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm) k2) in Hb. discriminate.
Qed.
