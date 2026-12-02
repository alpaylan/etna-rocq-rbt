(* etna-rocq-rbt delete_4. S = delete(k, t); Sb = RE.rbt.gen.Sb_delete_4, Sf = RE.rbt.gen.Sf;
   valid x = isRBT t; P = DeletePost (every k2) ∧ DeleteModel (as in the Lean proof); b = Pred.member.
   Fuel: the workload's delete runs del with `Axiom fuel` (and join with it too); fix correctness
   and the footprint's exact direction assume 2 * size t < fuel (Lean: size t < 2^32 with
   FUEL = 10000 and the RBT height bound). Bug and fix soundness need no fuel bound. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_delete_4 SpecSb_delete_4.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.delete_4 Require Import Pred.
Module Sb := Sb_delete_4.
Module SpecSb := SpecSb_delete_4.
Local Open Scope Z_scope.

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  (forall k2, SpecSb.prop_DeletePost x.(t) x.(k) k2 <> Some false) /\
  SpecSb.prop_DeleteModel x.(t) x.(k) <> Some false.
Definition P_sf (x : Input) : Prop :=
  (forall k2, SpecSf.prop_DeletePost x.(t) x.(k) k2 <> Some false) /\
  SpecSf.prop_DeleteModel x.(t) x.(k) <> Some false.

Lemma post_false t0 k0 k2 : SpecSf.isRBT t0 = true ->
  match Sb.delete k0 t0 with
  | None => True
  | Some t' => Sf.find k2 t' <> (if k0 =? k2 then None else Sf.find k2 t0)
  end ->
  SpecSb.prop_DeletePost t0 k0 k2 = Some false.
Proof.
  intros Hv Hne. unfold SpecSb.prop_DeletePost, implies. rewrite impBB.
  change (SpecSb.isRBT t0) with (SpecSf.isRBT t0). rewrite Hv. f_equal.
  destruct (Sb.delete k0 t0) as [t'|]; [|reflexivity]. change Sb.find with Sf.find. apply dec_false. exact Hne.
Qed.

Lemma sb_delete x0 t0 : Sb.delete x0 t0 = match Sb.del x0 t0 fuel with None => None | Some t' => Some (Sf.blacken t') end.
Proof. unfold Sb.delete. rewrite obind_eq. reflexivity. Qed.

Lemma sb_join a b : Sb.join a b = Sf.join a b. Proof. reflexivity. Qed.

Lemma sb_del_keys x0 f : forall t0 t', Sb.del x0 t0 f = Some t' -> forall z, InT z t' -> InT z t0.
Proof.
  induction f as [|f IH]; intros t0 t' H z Hz; [discriminate|].
  destruct t0 as [|c a y vy b]; [injection H as <-; exact Hz|]. simpl in H.
  destruct (x0 <?? y); [right; left; eapply IH; eauto|].
  destruct (y <?? x0); [right; right; eapply IH; eauto|].
  rewrite sb_join in H. apply join_toList in H.
  destruct (InT_toList _ _ Hz) as [w Hw]. rewrite H in Hw. apply in_app_or in Hw as [Hw|Hw];
    apply toList_In in Hw; simpl in Hw |- *; tauto.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ DeletePost fails on Sb at the root key (no fuel bound needed). *)
Theorem bug_soundness x : valid x -> member x = true ->
  exists k2, InT k2 x.(t) /\ SpecSb.prop_DeletePost x.(t) x.(k) k2 = Some false.
Proof.
  intros Hv Hm. pose proof Hv as (Bt & _ & _)%valid_iff.
  destruct x as [k0 [|c a y vy b]]; unfold member in Hm; simpl in *; [discriminate|].
  rewrite negb_true_iff, Z.eqb_neq in Hm. destruct Bt as (Ha & Hb & _ & _).
  exists y. split; [auto|]. apply post_false; [exact Hv|].
  rewrite sb_delete. destruct (Sb.del k0 (T c a y vy b) fuel) as [t''|] eqn:Hd; [|exact I].
  rewrite blacken_find. destruct (Z.eqb_spec k0 y); [lia|]. simpl. zdec.
  rewrite find_notin; [discriminate|]. intros Hin.
  destruct fuel as [|f]; [discriminate|]. simpl in Hd.
  rewrite ForallT_In in Ha, Hb.
  destruct (k0 <?? y); [pose proof (sb_del_keys _ _ _ _ Hd _ Hin); specialize (Ha _ H); lia|].
  destruct (y <?? k0); [pose proof (sb_del_keys _ _ _ _ Hd _ Hin); specialize (Hb _ H); lia|]. lia.
Qed.

Lemma bug_soundness_k x : valid x -> member x = true -> exists k2, SpecSb.prop_DeletePost x.(t) x.(k) k2 = Some false.
Proof. intros Hv Hm. destruct (bug_soundness x Hv Hm) as (k2 & _ & H). eauto. Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [HP _]. destruct (bug_soundness x Hv Hm) as [k2 [_ H]]. exact (HP k2 H). Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (no validity, no fuel bound). *)
Theorem fix_soundness x : member x = false -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof.
  destruct x as [k0 [|c a y vy b]]; unfold member; simpl; intros Hm.
  - unfold Sb.delete, Sf.delete. destruct fuel; reflexivity.
  - rewrite negb_false_iff, Z.eqb_eq in Hm. subst. unfold Sb.delete, Sf.delete.
    destruct fuel; [reflexivity|]. simpl. zdec. rewrite sb_join, ?obind_eq.
    destruct (Sf.join a b); reflexivity.
Qed.

(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input with enough fuel). *)
Theorem fix_correctness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  (forall k2, SpecSf.prop_DeletePost x.(t) x.(k) k2 = Some true) /\
  SpecSf.prop_DeleteModel x.(t) x.(k) = Some true.
Proof. intros Hv _ Hf. split; [intros k2; apply sf_DeletePost|apply sf_DeleteModel]; auto. Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> P_sf x.
Proof.
  intros Hv Hm Hf. destruct (fix_correctness x Hv Hm Hf) as [H1 H2].
  split; [intros k2; rewrite H1|rewrite H2]; discriminate.
Qed.

(* EXACT FOOTPRINT, r = ¬b. *)
Lemma prop_congr t0 k0 k2 :
  Sb.delete k0 t0 = Sf.delete k0 t0 -> SpecSb.prop_DeletePost t0 k0 k2 = SpecSf.prop_DeletePost t0 k0 k2.
Proof. intros H. unfold SpecSb.prop_DeletePost, SpecSf.prop_DeletePost. rewrite H. reflexivity. Qed.

Theorem footprint_sound x : valid x -> member x = false ->
  Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof. intros Hv Hm. apply fix_soundness; auto. Qed.

Theorem footprint_exact x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t).
Proof.
  intros Hv Hm Hf Heq. destruct (bug_soundness_k x Hv Hm) as [k2 Hb].
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm Hf) k2) in Hb. discriminate.
Qed.
