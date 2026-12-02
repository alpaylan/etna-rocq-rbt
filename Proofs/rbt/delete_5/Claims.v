(* etna-rocq-rbt delete_5. S = delete(k, t); Sb = RE.rbt.gen.Sb_delete_5, Sf = RE.rbt.gen.Sf;
   valid x = isRBT t; P = DeletePost (every k2) ∧ DeleteModel; b = Pred.member.
   Fuel: fix soundness, fix correctness and the footprint assume 2 * size t < fuel (the Lean fix
   soundness assumed validity instead, which bounds the height; here no colour invariant is
   needed). Bug soundness needs no fuel bound. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_delete_5 SpecSb_delete_5.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.delete_5 Require Import Pred.
Module Sb := Sb_delete_5.
Module SpecSb := SpecSb_delete_5.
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
Lemma sb_balLeft : Sb.balLeft = Sf.balLeft. Proof. reflexivity. Qed.
Lemma sb_balRight : Sb.balRight = Sf.balRight. Proof. reflexivity. Qed.

Lemma contains_InT k0 t0 : contains k0 t0 = true <-> InT k0 t0.
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [split; [discriminate|tauto]|].
  rewrite !orb_true_iff, IHl, IHr, Z.eqb_eq. intuition.
Qed.

(* Deleting an absent key (either code): the in-order list is unchanged. *)
Lemma sb_del_absent x0 f :
  (forall t0 t', ~ InT x0 t0 -> Sb.del x0 t0 f = Some t' -> toList t' = toList t0) /\
  (forall dl dy dvy dr t', ~ InT x0 dl -> Sb.delLeft x0 dl dy dvy dr f = Some t' ->
     toList t' = toList dl ++ (dy, dvy) :: toList dr) /\
  (forall dl dy dvy dr t', ~ InT x0 dr -> Sb.delRight x0 dl dy dvy dr f = Some t' ->
     toList t' = toList dl ++ (dy, dvy) :: toList dr).
Proof.
  induction f as [|f [IHD [IHL IHR]]]; [repeat split; intros; discriminate|].
  repeat split.
  - intros t0 t' Hn H. destruct t0 as [|c a y vy b]; [injection H as <-; reflexivity|].
    simpl in H. simpl in Hn.
    destruct (y <?? x0); [|destruct (x0 <?? y)]; rewrite ?obind_eq in H.
    + destruct (Sb.delLeft x0 a y vy b f) eqn:Hd; [|discriminate]. injection H as <-. eapply IHL; eauto.
    + destruct (Sb.delRight x0 a y vy b f) eqn:Hd; [|discriminate]. injection H as <-. eapply IHR; eauto.
    + exfalso. apply Hn. left. lia.
  - intros dl dy dvy dr t' Hn H. simpl in H.
    destruct dl as [|[] al ax avx ar]; rewrite ?obind_eq in H.
    + destruct (Sb.del x0 E f) eqn:Hd; [|discriminate]. injection H as <-. simpl. rewrite (IHD _ _ Hn Hd). reflexivity.
    + destruct (Sb.del x0 (T R al ax avx ar) f) eqn:Hd; [|discriminate]. injection H as <-. simpl.
      rewrite (IHD _ _ Hn Hd). reflexivity.
    + destruct (Sb.del x0 (T B al ax avx ar) f) eqn:Hd; [|discriminate]. rewrite ?obind_eq in H.
      destruct (Sb.balLeft t dy dvy dr) eqn:Hb; [|discriminate]. injection H as <-.
      rewrite sb_balLeft in Hb. rewrite (balLeft_toList _ _ _ _ _ Hb), (IHD _ _ Hn Hd). reflexivity.
  - intros dl dy dvy dr t' Hn H. simpl in H.
    destruct dr as [|[] bl bx bvx br]; rewrite ?obind_eq in H.
    + destruct (Sb.del x0 E f) eqn:Hd; [|discriminate]. injection H as <-. simpl. rewrite (IHD _ _ Hn Hd). reflexivity.
    + destruct (Sb.del x0 (T R bl bx bvx br) f) eqn:Hd; [|discriminate]. injection H as <-. simpl.
      rewrite (IHD _ _ Hn Hd). reflexivity.
    + destruct (Sb.del x0 (T B bl bx bvx br) f) eqn:Hd; [|discriminate]. rewrite ?obind_eq in H.
      destruct (Sb.balRight dl dy dvy t) eqn:Hb; [|discriminate]. injection H as <-.
      rewrite sb_balRight in Hb. rewrite (balRight_toList _ _ _ _ _ Hb), (IHD _ _ Hn Hd). reflexivity.
Qed.

(* With enough fuel, deleting an absent key returns the tree with a black root reddened, in
   both codes (they only differ in which side they descend, and neither finds the key). *)
Definition rd (t0 : Tree) : Tree := match t0 with T B l k0 v0 r => T R l k0 v0 r | _ => t0 end.

Lemma del_absent_both x0 : forall f t0, ~ InT x0 t0 -> (2 * Sf.size t0 < f)%nat ->
  Sb.del x0 t0 f = Some (rd t0) /\ Sf.del x0 t0 f = Some (rd t0).
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 Hn Hf.
  destruct f as [|f']; [lia|].
  destruct t0 as [|c a y vy b]; [split; reflexivity|].
  simpl in Hf. destruct f' as [|f'']; [lia|]. simpl in Hn.
  assert (Na : ~ InT x0 a) by tauto. assert (Nb : ~ InT x0 b) by tauto.
  destruct (IH f'' ltac:(lia) a Na ltac:(lia)) as [SA FA].
  destruct (IH f'' ltac:(lia) b Nb ltac:(lia)) as [SB FB].
  assert (Erd : rd (T c a y vy b) = T R a y vy b) by (destruct c; reflexivity).
  rewrite Erd. split.
  - simpl. destruct (y <?? x0); [|destruct (x0 <?? y)].
    + destruct a as [|[] al ax avx ar]; simpl; rewrite ?obind_eq; rewrite SA; reflexivity.
    + destruct b as [|[] bl bx bvx br]; simpl; rewrite ?obind_eq; rewrite SB; try reflexivity.
      destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity.
    + exfalso. apply Hn. left. lia.
  - simpl. destruct (x0 <?? y); [|destruct (y <?? x0)].
    + destruct a as [|[] al ax avx ar]; simpl; rewrite ?obind_eq; rewrite FA; reflexivity.
    + destruct b as [|[] bl bx bvx br]; simpl; rewrite ?obind_eq; rewrite FB; try reflexivity.
      destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity.
    + exfalso. apply Hn. left. lia.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ DeletePost fails on Sb at k2 = k (no fuel bound needed). *)
Theorem bug_soundness x : valid x -> member x = true ->
  SpecSb.prop_DeletePost x.(t) x.(k) x.(k) = Some false.
Proof.
  intros Hv Hm. pose proof Hv as (Bt & _ & _)%valid_iff.
  unfold member in Hm. apply andb_true_iff in Hm as [Hc Hroot]. apply contains_InT in Hc.
  apply post_false; [exact Hv|]. rewrite sb_delete.
  destruct (Sb.del x.(k) x.(t) fuel) as [t''|] eqn:Hd; [|exact I].
  rewrite blacken_find, Z.eqb_refl.
  destruct x as [k0 [|c a y vy b]]; simpl in *; [contradiction|].
  rewrite negb_true_iff, Z.eqb_neq in Hroot. pose proof Bt as (Ha & Hb & _ & _).
  assert (Ht : toList t'' = toList (T c a y vy b)).
  { destruct fuel as [|f]; [discriminate|]. simpl in Hd.
    destruct Hc as [->|[Hc|Hc]]; [lia| |].
    - assert (k0 < y) by (rewrite ForallT_In in Ha; auto).
      assert (~ InT k0 b) by (intros Hin; rewrite ForallT_In in Hb; specialize (Hb _ Hin); lia).
      zdec_in Hd. rewrite ?obind_eq in Hd. destruct (Sb.delRight k0 a y vy b f) eqn:Hdr; [|discriminate].
      injection Hd as <-. eapply (proj2 (proj2 (sb_del_absent k0 f))); eauto.
    - assert (y < k0) by (rewrite ForallT_In in Hb; auto).
      assert (~ InT k0 a) by (intros Hin; rewrite ForallT_In in Ha; specialize (Ha _ Hin); lia).
      zdec_in Hd. rewrite ?obind_eq in Hd. destruct (Sb.delLeft k0 a y vy b f) eqn:Hdl; [|discriminate].
      injection Hd as <-. eapply (proj1 (proj2 (sb_del_absent k0 f))); eauto. }
  rewrite (same_toList_find t'' (T c a y vy b)).
  - destruct (find_InT_some k0 (T c a y vy b) Bt ltac:(simpl; auto)) as [w Hw]. rewrite Hw. discriminate.
  - apply (same_toList_Bst (T c a y vy b)); [symmetry; exact Ht|exact Bt].
  - exact Ht.
Qed.

Lemma bug_soundness_k x : valid x -> member x = true -> exists k2, SpecSb.prop_DeletePost x.(t) x.(k) k2 = Some false.
Proof. intros Hv Hm. exists x.(k). apply bug_soundness; auto. Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [HP _]. exact (HP _ (bug_soundness x Hv Hm)). Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (no validity; fuel bound 2 * size t < fuel). *)
Theorem fix_soundness x : member x = false -> (2 * Sf.size x.(t) < fuel)%nat ->
  Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof.
  intros Hm Hf. unfold member in Hm. rewrite sb_delete. unfold Sf.delete. rewrite obind_eq.
  destruct (contains x.(k) x.(t)) eqn:Hc.
  - destruct x as [k0 [|c a y vy b]]; simpl in *; [discriminate|].
    rewrite negb_false_iff, Z.eqb_eq in Hm. subst.
    destruct fuel; [reflexivity|]. simpl. zdec. rewrite sb_join, ?obind_eq.
    destruct (Sf.join a b); reflexivity.
  - assert (Hn : ~ InT x.(k) x.(t)) by (rewrite <- contains_InT; congruence).
    destruct (del_absent_both x.(k) fuel x.(t) Hn Hf) as [-> ->]. reflexivity.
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

Theorem footprint_sound x : valid x -> member x = false -> (2 * Sf.size x.(t) < fuel)%nat ->
  Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof. intros Hv Hm Hf. apply fix_soundness; auto. Qed.

Theorem footprint_exact x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t).
Proof.
  intros Hv Hm Hf Heq. destruct (bug_soundness_k x Hv Hm) as [k2 Hb].
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm Hf) k2) in Hb. discriminate.
Qed.
