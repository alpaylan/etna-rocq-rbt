(* etna-rocq-rbt insert_3. S = insert(k, v, t); Sb = RE.rbt.gen.Sb_insert_3, Sf = RE.rbt.gen.Sf;
   valid x = isRBT t; P = InsertPost (every k2) ∧ InsertModel; b = Pred.member. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_insert_3 SpecSb_insert_3.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.insert_3 Require Import Pred.
Module Sb := Sb_insert_3.
Module SpecSb := SpecSb_insert_3.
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


(* Sb's local `ins`, as a named Fixpoint (same body). *)
Fixpoint insb (x vx : Z) (s : Tree) : Tree :=
  match s with
  | E => T R E x vx E
  | T rb a y vy b =>
      if x <?? y then Sf.balance rb (insb x vx a) y vy b
      else if y <?? x then Sf.balance rb a y vy (insb x vx b)
      else T rb a y vy b
  end.

Lemma sb_insert k0 v0 t0 : Sb.insert k0 v0 t0 = Sf.blacken (insb k0 v0 t0).
Proof. destruct k0; reflexivity. Qed.

Lemma member_gen k0 v0 t0 : key_with_other_value k0 v0 t0 = true ->
  toList (insb k0 v0 t0) = toList t0 /\ exists w, Sf.find k0 t0 = Some w /\ w <> v0.
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [discriminate|]. intros H.
  destruct (Z.ltb_spec k0 k'); [|destruct (Z.ltb_spec k' k0)].
  - zdec. destruct (IHl H) as [Hl Hw]. split; [rewrite balance_toList, Hl; reflexivity|exact Hw].
  - zdec. destruct (IHr H) as [Hr Hw]. split; [rewrite balance_toList, Hr; reflexivity|exact Hw].
  - zdec. rewrite negb_true_iff, Z.eqb_neq in H.
    assert (k0 = k') by lia. subst. split; [reflexivity|]. exists v'. split; auto.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ InsertPost fails on Sb at k2 = k. *)
Theorem bug_soundness x : valid x -> member x = true ->
  SpecSb.prop_InsertPost x.(t) x.(k) x.(k) x.(v) = Some false.
Proof.
  intros Hv Hm. destruct (member_gen _ _ _ Hm) as [Hl [w [Hw Hne]]].
  pose proof Hv as (Bt & _ & _)%valid_iff.
  apply post_false; [exact Hv|]. rewrite Z.eqb_refl, sb_insert, blacken_find.
  rewrite <- (same_toList_find x.(t)); [|exact Bt|symmetry; exact Hl]. rewrite Hw. congruence.
Qed.

Lemma bug_soundness_k x : valid x -> member x = true -> exists k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some false.
Proof. intros Hv Hm. exists x.(k). apply bug_soundness; auto. Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [HP _]. exact (HP _ (bug_soundness x Hv Hm)). Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Theorem fix_soundness x : member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  rewrite sb_insert, insert_ins. destruct x as [k0 v0 t0]. unfold member; simpl. intros H. f_equal.
  induction t0 as [|c l IHl k' v' r IHr]; simpl in *; [reflexivity|].
  destruct (Z.ltb_spec k0 k'); [|destruct (Z.ltb_spec k' k0)].
  - zdec. rewrite IHl; auto.
  - zdec. rewrite IHr; auto.
  - zdec. rewrite negb_false_iff, Z.eqb_eq in H. subst. reflexivity.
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
