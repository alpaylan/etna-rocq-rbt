(* etna-rocq-rbt miscolor_delete. S = delete(k, t); Sb = RE.rbt.gen.Sb_miscolor_delete (delete returns
   del's result without blackening it), Sf = RE.rbt.gen.Sf; valid x = isRBT t; P = DeleteValid (as in
   the Lean proof); b = Pred.member (del_class = RED_RED).
   Plain fix soundness is false (collateral: del_class = RED_OK changes only the root colour), so the
   claim is REFINED fix soundness with the Lean α = (in-order list, isRBT) of the Some result, and
   P factors through it (P_factors). Fuel: all claims assume 2 * size t < fuel. *)
From Coq Require Import List ZArith Lia Bool Arith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_miscolor_delete SpecSb_miscolor_delete.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.miscolor_delete Require Import Pred.
Module Sb := Sb_miscolor_delete.
Module SpecSb := SpecSb_miscolor_delete.
Local Open Scope Z_scope.

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.

Definition P_sb (x : Input) : Prop := SpecSb.prop_DeleteValid x.(t) x.(k) <> Some false.
Definition P_sf (x : Input) : Prop := SpecSf.prop_DeleteValid x.(t) x.(k) <> Some false.

Lemma roi_ne t0 : negb (Nat.eqb (red_over_input t0) BLACKISH) = is_red t0.
Proof. destruct t0 as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; reflexivity. Qed.

Lemma red_over_ne a b : Nat.eqb (red_over a b) BLACKISH = false.
Proof. destruct a, b; reflexivity. Qed.

Lemma blc l k0 v0 r t' : invc r -> Sf.balLeft l k0 v0 r = Some t' ->
  red_over_input t' = bal_left_class (red_over_input l) r.
Proof.
  intros Cr H. unfold Sf.balLeft, Sf.redden, Sf.balance in *. des_all; simpl in *; try discriminate;
    injection H as <-; simpl in *; des_all; simpl in *; intuition.
  all: unfold bal_left_class; rewrite red_over_ne; reflexivity.
Qed.

Lemma brc l k0 v0 r t' : invc l -> Sf.balRight l k0 v0 r = Some t' ->
  red_over_input t' = bal_right_class l (red_over_input r).
Proof.
  intros Cl H. unfold Sf.balRight, Sf.redden, Sf.balance in *. des_all; simpl in *; try discriminate;
    injection H as <-; simpl in *; des_all; simpl in *; intuition.
  all: unfold bal_right_class; rewrite red_over_ne; reflexivity.
Qed.

Lemma red_over_true_r a : red_over a true = RED_RED. Proof. destruct a; reflexivity. Qed.

Lemma jc f : forall a b t', (Sf.size a + Sf.size b < f)%nat -> invh a -> invh b -> bh a = bh b ->
  invc a -> invc b -> Sf._join a b f = Some t' -> red_over_input t' = join_class a b.
Proof.
  induction f as [|f IH]; intros a b t' Hf Ha Hb Hab Ca Cb H; [discriminate|].
  rewrite join_class_eq.
  destruct a as [|ca a1 ak av a2]; [injection H as <-; reflexivity|].
  destruct b as [|cb b1 bk bv b2]; [destruct ca; injection H as <-; reflexivity|].
  simpl in Hf. destruct ca, cb; simpl in H; simpl in Ha, Hb, Hab, Ca, Cb.
  - destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj; [|discriminate].
    destruct bc as [|[] b' z vz c']; injection H as <-; simpl; rewrite ?red_over_true_r; reflexivity.
  - rewrite ?obind_eq in H. destruct (Sf._join a2 (T B b1 bk bv b2) f) as [t''|] eqn:Hj; [|discriminate].
    injection H as <-. simpl. rewrite <- (roi_ne t''), (IH a2 (T B b1 bk bv b2) t''); auto; simpl in *; try tauto; try lia; intuition discriminate.
  - destruct (Sf._join (T B a1 ak av a2) b1 f) as [t''|] eqn:Hj; [|discriminate].
    injection H as <-. simpl. rewrite <- (roi_ne t''), (IH (T B a1 ak av a2) b1 t''); auto; simpl in *; try tauto; try lia; intuition discriminate.
  - destruct (join_inv f a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia) ltac:(tauto) ltac:(tauto))
      as (bc & Hj & BI & BB & BC2 & _).
    rewrite Hj in H.
    assert (Ej : red_over_input bc = join_class a2 b1) by (apply (IH a2 b1); auto; try tauto; lia).
    rewrite <- Ej. destruct bc as [|cbc b' z vz c'] eqn:Ebc; [|destruct cbc]; cbn beta iota in H.
    2: { injection H as <-. simpl. rewrite red_over_ne. reflexivity. }
    all: apply blc in H; [rewrite H; unfold bal_left_class; destruct a1 as [|[] ? ? ? ?]; simpl; rewrite ?red_over_ne;
                          destruct b2 as [|[] ? ? ? ?]; reflexivity|].
    all: simpl in *; repeat split; try tauto; try discriminate.
Qed.

Arguments Sf.balLeft : simpl never.
Arguments Sf.balRight : simpl never.
Arguments Sf.join : simpl never.

Lemma dc x0 : forall f t0 o, (2 * Sf.size t0 < f)%nat -> (Sf.size t0 < fuel)%nat -> invh t0 -> invc t0 ->
  Sf.del x0 t0 f = Some o -> red_over_input o = del_class x0 t0.
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 o Hf Hfu Ht Ct H.
  destruct f as [|f']; [lia|].
  destruct t0 as [|c a y vy b]; [injection H as <-; reflexivity|].
  simpl in Hf, Hfu. destruct f' as [|f'']; [lia|].
  pose proof Ht as (Ha & Hb & Hab). pose proof Ct as (Ca & Cb & Cc).
  assert (Hfa : (2 * Sf.size a < f'')%nat) by lia. assert (Hfb : (2 * Sf.size b < f'')%nat) by lia.
  assert (Hua : (Sf.size a < fuel)%nat) by lia. assert (Hub : (Sf.size b < fuel)%nat) by lia.
  simpl del_class. simpl in H.
  destruct (Z.ltb_spec x0 y); [|destruct (Z.ltb_spec y x0)]; zdec_in H; rewrite ?obind_eq in H.
  - destruct a as [|ca a1 ak av a2]; [|destruct ca]; simpl in H.
    + rewrite del_E in H by lia. injection H as <-. reflexivity.
    + destruct (Sf.del x0 (T R a1 ak av a2) f'') as [a'|] eqn:Hd; [|discriminate]. injection H as <-.
      rewrite <- (IH f'' ltac:(lia) _ _ Hfa Hua Ha Ca Hd).
      simpl. rewrite roi_ne. reflexivity.
    + destruct (Sf.del x0 (T B a1 ak av a2) f'') as [a'|] eqn:Hd; [|discriminate]. rewrite ?obind_eq in H.
      destruct (Sf.balLeft a' y vy b) as [o'|] eqn:Hbl; [|discriminate]. injection H as <-.
      rewrite (blc _ _ _ _ _ Cb Hbl).
      rewrite (IH f'' ltac:(lia) _ _ Hfa Hua Ha Ca Hd). reflexivity.
  - destruct b as [|cb b1 bk bv b2]; [|destruct cb]; simpl in H.
    + rewrite del_E in H by lia. destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; injection H as <-; reflexivity.
    + destruct (Sf.del x0 (T R b1 bk bv b2) f'') as [b'|] eqn:Hd; [|discriminate].
      assert (Hb' : Some (T R a y vy b') = Some o) by (destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; exact H).
      injection Hb' as <-.
      rewrite <- (IH f'' ltac:(lia) _ _ Hfb Hub Hb Cb Hd).
      simpl. rewrite roi_ne. reflexivity.
    + destruct (Sf.del x0 (T B b1 bk bv b2) f'') as [b'|] eqn:Hd; [|discriminate]. rewrite ?obind_eq in H.
      destruct (Sf.balRight a y vy b') as [o'|] eqn:Hbr; [|discriminate]. injection H as <-.
      rewrite (brc _ _ _ _ _ Ca Hbr).
      rewrite (IH f'' ltac:(lia) _ _ Hfb Hub Hb Cb Hd). reflexivity.
  - unfold Sf.join in H. destruct (Sf._join a b fuel) as [o'|] eqn:Hj; [|discriminate]. injection H as <-.
    apply (jc fuel a b); auto; lia.
Qed.

(* ---- Sb and Sf on a valid input ---- *)
Lemma sb_delete x0 t0 : Sb.delete x0 t0 = Sf.del x0 t0 fuel. Proof. reflexivity. Qed.

Lemma both x : valid x -> (2 * Sf.size x.(t) < fuel)%nat ->
  exists o, Sb.delete x.(k) x.(t) = Some o /\ Sf.delete x.(k) x.(t) = Some (Sf.blacken o) /\
    red_over_input o = del_class x.(k) x.(t) /\ invh o /\ invc2 o /\ toList o = deleteKey x.(k) (toList x.(t)).
Proof.
  intros Hv Hf. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (del_inv x.(k) fuel x.(t) Hf ltac:(lia) Ht Ct) as (o & Hd & I0 & CR & CB).
  exists o. rewrite sb_delete. unfold Sf.delete. rewrite Hd, obind_eq. repeat split; auto.
  - apply (dc x.(k) fuel x.(t)); auto. lia.
  - destruct (color_of x.(t)); [apply invc_invc2, (CR eq_refl)|apply (CB eq_refl)].
  - apply (proj1 (del_toList x.(k) fuel)) in Hd; auto.
Qed.

Lemma roi_red_red o : red_over_input o = RED_RED -> ~ invc o.
Proof. destruct o as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl; cbv [red_over BLACKISH RED_OK RED_RED orb] in *; intuition discriminate. Qed.

Lemma roi_not_red_red o : red_over_input o <> RED_RED -> invc2 o -> invc o.
Proof. destruct o as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl; cbv [red_over BLACKISH RED_OK RED_RED orb] in *; intuition discriminate. Qed.

Lemma roi_blackish o : red_over_input o = BLACKISH <-> Sf.blacken o = o.
Proof. destruct o as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl; cbv [red_over BLACKISH RED_OK RED_RED orb] in *; split; congruence. Qed.

(* DeleteValid as a function of S's (option) output, and the projection α. *)
Definition DVout (o : option Tree) : option bool := match o with None => Some false | Some t' => Some (SpecSf.isRBT t') end.

Lemma sb_DV t0 k0 : SpecSb.prop_DeleteValid t0 k0 = impliesBO (SpecSf.isRBT t0) (DVout (Sb.delete k0 t0)). Proof. reflexivity. Qed.
Lemma sf_DV t0 k0 : SpecSf.prop_DeleteValid t0 k0 = impliesBO (SpecSf.isRBT t0) (DVout (Sf.delete k0 t0)). Proof. reflexivity. Qed.

Definition alpha (o : option Tree) : option (list (Z * Z) * bool) :=
  match o with None => None | Some t' => Some (toList t', SpecSf.isRBT t') end.

(* FACTORING LEMMA: DeleteValid reads S's output only through α. *)
Theorem P_factors t0 k0 : alpha (Sb.delete k0 t0) = alpha (Sf.delete k0 t0) ->
  SpecSb.prop_DeleteValid t0 k0 = SpecSf.prop_DeleteValid t0 k0.
Proof.
  intros H. rewrite sb_DV, sf_DV. f_equal.
  destruct (Sb.delete k0 t0), (Sf.delete k0 t0); simpl in H; try discriminate; [|reflexivity].
  simpl. injection H as _ ->. reflexivity.
Qed.

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ DeleteValid fails on Sb. ---- *)
Theorem bug_soundness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  SpecSb.prop_DeleteValid x.(t) x.(k) = Some false.
Proof.
  intros Hv Hm Hf. destruct (both x Hv Hf) as (o & Hb & _ & Hc & _ & _ & _).
  rewrite sb_DV, Hv, Hb, impBO. simpl. f_equal. apply isRBT_false.
  intros (_ & _ & Co). unfold member in Hm. apply Nat.eqb_eq in Hm. rewrite <- Hc in Hm.
  exact (roi_red_red o Hm Co).
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> ~ P_sb x.
Proof. intros Hv Hm Hf HP. exact (HP (bug_soundness x Hv Hm Hf)). Qed.

(* ---- FIX SOUNDNESS, refined: ¬b ⇒ α(Sb) = α(Sf). ---- *)
Theorem refined_fix_soundness x : valid x -> member x = false -> (2 * Sf.size x.(t) < fuel)%nat ->
  alpha (Sb.delete x.(k) x.(t)) = alpha (Sf.delete x.(k) x.(t)).
Proof.
  intros Hv Hm Hf. pose proof Hv as (Bt & _ & _)%valid_iff.
  destruct (both x Hv Hf) as (o & Hb & Hs & Hc & Io & C2 & Lo).
  rewrite Hb, Hs. simpl. rewrite blacken_toList. f_equal. f_equal.
  assert (Bo : Bst o) by (apply Srt_Bst; rewrite Lo; apply deleteKey_Srt, toList_Srt, Bt).
  unfold member in Hm. apply Nat.eqb_neq in Hm. rewrite <- Hc in Hm.
  rewrite (proj2 (isRBT_iff o)), (proj2 (isRBT_iff (Sf.blacken o))); auto.
  - repeat split; auto using blacken_invh, blacken_invc.
    apply (same_toList_Bst o); [symmetry; apply blacken_toList|exact Bo].
  - repeat split; auto. apply roi_not_red_red; auto.
Qed.

Theorem fix_soundness_P x : valid x -> member x = false -> (2 * Sf.size x.(t) < fuel)%nat -> (P_sb x <-> P_sf x).
Proof. intros Hv Hm Hf. unfold P_sb, P_sf. rewrite P_factors by (apply refined_fix_soundness; auto). tauto. Qed.

(* ---- FIX CORRECTNESS ---- *)
Theorem fix_correctness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  SpecSf.prop_DeleteValid x.(t) x.(k) = Some true.
Proof. intros Hv _ Hf. apply sf_DeleteValid; auto. Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> P_sf x.
Proof. intros Hv Hm Hf. unfold P_sf. rewrite fix_correctness by auto. discriminate. Qed.

(* ---- EXACT FOOTPRINT: r = (del_class = BLACKISH), the Lean r. ---- *)
Definition r_fp (x : Input) : Prop := del_class x.(k) x.(t) = BLACKISH.

Theorem footprint_iff x : valid x -> (2 * Sf.size x.(t) < fuel)%nat ->
  (Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t) <-> r_fp x).
Proof.
  intros Hv Hf. destruct (both x Hv Hf) as (o & Hb & Hs & Hc & _ & _ & _).
  unfold r_fp. rewrite Hb, Hs, <- Hc, roi_blackish. split; [injection 1; auto|intros ->; reflexivity].
Qed.

Theorem footprint_sound x : valid x -> (2 * Sf.size x.(t) < fuel)%nat -> r_fp x ->
  Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof. intros Hv Hf. apply footprint_iff; auto. Qed.

Theorem footprint_exact x : valid x -> (2 * Sf.size x.(t) < fuel)%nat -> ~ r_fp x ->
  Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t).
Proof. intros Hv Hf Hr Heq. apply Hr, footprint_iff; auto. Qed.

(* F ∖ b = {del_class = RED_OK}: the collateral change (only the root colour). *)
Theorem collateral x : valid x -> (2 * Sf.size x.(t) < fuel)%nat ->
  (Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t) /\ member x = false) <-> del_class x.(k) x.(t) = RED_OK.
Proof.
  intros Hv Hf. destruct (both x Hv Hf) as (o & Hb & Hs & Hc & _ & _ & _).
  rewrite footprint_iff by auto. unfold r_fp, member. rewrite <- Hc.
  destruct o as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl; cbv [red_over BLACKISH RED_OK RED_RED orb] in *; split; intuition (try discriminate; try congruence).
Qed.
