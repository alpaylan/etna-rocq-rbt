(* etna-rocq-rbt miscolor_balLeft. S = delete(k, t); Sb = RE.rbt.gen.Sb_miscolor_balLeft (balLeft's third
   case skips `redden c`), Sf = RE.rbt.gen.Sf; valid x = isRBT t; P = DeleteValid (as in the Lean
   proof); b = Pred.member (= hits).
   Argument (as in Lean): del_red is exactly the root colour of del on a black or empty tree
   (del_red_ok); off `hits` the buggy third case is never reached, so Sb = Sf (fix_gen); on `hits`
   Sb's result keeps a node whose children have different black heights (bug_gen).
   Fuel: bug soundness, fix correctness and the footprint's exact direction assume
   2 * size t < fuel; fix soundness needs no fuel bound. *)
From Coq Require Import List ZArith Lia Bool Arith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_miscolor_balLeft SpecSb_miscolor_balLeft.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.miscolor_balLeft Require Import Pred.
Module Sb := Sb_miscolor_balLeft.
Module SpecSb := SpecSb_miscolor_balLeft.
Local Open Scope Z_scope.

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.
Definition P_sb (x : Input) : Prop := SpecSb.prop_DeleteValid x.(t) x.(k) <> Some false.
Definition P_sf (x : Input) : Prop := SpecSf.prop_DeleteValid x.(t) x.(k) <> Some false.

Lemma sb_balLeft_eq l k0 v0 r : RbtLib.is_red l \/ ~ RbtLib.is_red r -> Sb.balLeft l k0 v0 r = Sf.balLeft l k0 v0 r.
Proof.
  intros H. destruct l as [|[] ? ? ? ?]; [| reflexivity |];
  destruct r as [|[] [|[] ? ? ? ?] ? ? ?]; simpl in H; try reflexivity; tauto.
Qed.

Lemma sb_join_eq f : forall a b, Sb._join a b f = Sf._join a b f.
Proof.
  induction f as [|f IH]; intros a b; [reflexivity|].
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2]; try reflexivity; simpl; rewrite ?IH; try reflexivity.
Qed.

Lemma isr t0 : is_red t0 = true <-> RbtLib.is_red t0.
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; intuition discriminate. Qed.

Lemma join_red_ok f : forall a b j, invc a -> invc b -> Sf._join a b f = Some j ->
  (join_red a b = true <-> RbtLib.is_red j).
Proof.
  induction f as [|f IH]; intros a b j Ca Cb Hj; [discriminate|].
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2]; simpl in Hj; rewrite ?obind_eq in Hj.
  all: try (injection Hj as <-; simpl; rewrite ?isr; intuition discriminate).
  - destruct (Sf._join a2 b1 f) as [[|[] ? ? ? ?]|]; try discriminate; injection Hj as <-; simpl; intuition.
  - destruct (Sf._join a2 (T B b1 bk bv b2) f); try discriminate; injection Hj as <-; simpl; intuition.
  - destruct (Sf._join (T B a1 ak av a2) b1 f); try discriminate; injection Hj as <-; simpl; intuition.
  - simpl in Ca, Cb. destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj'; [|discriminate].
    pose proof (IH a2 b1 bc ltac:(tauto) ltac:(tauto) Hj') as Ej. simpl. rewrite !orb_true_iff, Ej, !isr.
    destruct bc as [|cbc b' z vz c'] eqn:Ebc; [|destruct cbc].
    2: { injection Hj as <-. simpl. tauto. }
    all: unfold Sf.balLeft, Sf.balance in Hj; destruct a1 as [|[] ? ? ? ?];
         try (injection Hj as <-; simpl; tauto).
    all: destruct b2 as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; injection Hj as <-; simpl in *; tauto.
Qed.

Arguments Sf.balLeft : simpl never.
Arguments Sf.balRight : simpl never.
Arguments Sf.join : simpl never.

Ltac fin_bal H :=
  unfold Sf.balLeft, Sf.balRight, Sf.redden, Sf.balance in H; des_all; simpl in *;
  try discriminate; injection H as <-; simpl in *; intuition discriminate.

Lemma del_red_ok x0 : forall f t0 o, invc t0 -> ~ RbtLib.is_red t0 -> Sf.del x0 t0 f = Some o ->
  (del_red x0 t0 = true <-> RbtLib.is_red o).
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 o Ct Nt H.
  destruct f as [|f']; [discriminate|].
  destruct t0 as [|c a y vy b]; [injection H as <-; simpl; intuition discriminate|].
  destruct c; [simpl in Nt; tauto|]. clear Nt.
  pose proof Ct as (Ca & Cb & _). simpl del_red. simpl in H.
  destruct (Z.eqb_spec x0 y) as [->|Hne].
  - zdec_in H. rewrite ?obind_eq in H. unfold Sf.join in H.
    destruct (Sf._join a b fuel) as [j|] eqn:Hj; [|discriminate]. injection H as <-.
    apply (join_red_ok fuel); auto.
  - destruct (Z.ltb_spec x0 y); zdec_in H; rewrite ?obind_eq in H.
    + destruct f' as [|f'']; [simpl in H; discriminate|].
      destruct a as [|[] a1 ak av a2]; simpl in H; rewrite ?obind_eq in H.
      * destruct f''; simpl in H; [discriminate|]. injection H as <-. simpl. intuition discriminate.
      * destruct (Sf.del x0 (T R a1 ak av a2) f''); [|discriminate]. injection H as <-. simpl. intuition discriminate.
      * destruct (Sf.del x0 (T B a1 ak av a2) f'') as [a'|] eqn:Hd; [|discriminate]. rewrite ?obind_eq in H.
        simpl negb. cbn [orb].
        destruct (del_red x0 (T B a1 ak av a2)) eqn:Hdr.
        -- apply (IH f'' ltac:(lia) _ _ Ca ltac:(simpl; tauto) Hd) in Hdr.
           destruct a' as [|[] ? ? ? ?]; simpl in Hdr; try tauto.
           destruct (Sf.balLeft _ y vy b) eqn:Hb; [|discriminate]. injection H as <-.
           unfold Sf.balLeft in Hb. injection Hb as <-. simpl. tauto.
        -- assert (Na : ~ RbtLib.is_red a').
           { intros Ra. apply (IH f'' ltac:(lia) _ _ Ca ltac:(simpl; tauto) Hd) in Ra. congruence. }
           destruct (Sf.balLeft a' y vy b) as [o'|] eqn:Hb; [|discriminate]. injection H as <-.
           destruct a' as [|[] ? ? ? ?]; simpl in Na; try tauto; fin_bal Hb.
    + destruct (Z.ltb_spec y x0); [|lia]. zdec_in H. rewrite ?obind_eq in H.
      destruct f' as [|f'']; [simpl in H; discriminate|].
      destruct b as [|[] b1 bk bv b2]; simpl in H; rewrite ?obind_eq in H.
      * destruct f''; simpl in H; [destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; discriminate|].
        destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; injection H as <-; simpl; intuition discriminate.
      * destruct (Sf.del x0 (T R b1 bk bv b2) f''); [|destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; discriminate].
        destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; injection H as <-; simpl; intuition discriminate.
      * destruct (Sf.del x0 (T B b1 bk bv b2) f'') as [b'|] eqn:Hd;
          [|destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; discriminate].
        assert (H' : Sf.balRight a y vy b' = Some o).
        { destruct (Sf.balRight a y vy b') eqn:Hbr; destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; simpl in H;
            rewrite ?obind_eq, ?Hbr in H; try discriminate; congruence. }
        clear H. simpl negb. cbn [orb].
        destruct (del_red x0 (T B b1 bk bv b2)) eqn:Hdr.
        -- apply (IH f'' ltac:(lia) _ _ Cb ltac:(simpl; tauto) Hd) in Hdr.
           destruct b' as [|[] ? ? ? ?]; simpl in Hdr; try tauto.
           unfold Sf.balRight in H'. destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; injection H' as <-; simpl; tauto.
        -- assert (Nb : ~ RbtLib.is_red b').
           { intros Rb. apply (IH f'' ltac:(lia) _ _ Cb ltac:(simpl; tauto) Hd) in Rb. congruence. }
           destruct b' as [|[] ? ? ? ?]; simpl in Nb; try tauto; fin_bal H'.
Qed.

Lemma sb_balRight_eq : Sb.balRight = Sf.balRight. Proof. reflexivity. Qed.

Lemma fix_gen x0 : forall f t0, invc t0 -> hits x0 t0 = false -> Sb.del x0 t0 f = Sf.del x0 t0 f.
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 Ct Hh.
  destruct f as [|f']; [reflexivity|].
  destruct t0 as [|c a y vy b]; [reflexivity|]. pose proof Ct as (Ca & Cb & _).
  simpl. simpl in Hh.
  destruct (Z.ltb_spec x0 y); [|destruct (Z.ltb_spec y x0)]; zdec; rewrite ?obind_eq.
  - destruct f' as [|f'']; [reflexivity|]. simpl.
    destruct a as [|[] a1 ak av a2]; simpl in Hh; rewrite ?obind_eq.
    + rewrite IH by (auto; lia). reflexivity.
    + rewrite IH by (auto; lia). reflexivity.
    + apply orb_false_iff in Hh as [Hh1 Hh2].
      rewrite IH by (auto; lia). destruct (Sf.del x0 (T B a1 ak av a2) f'') as [a'|] eqn:Hd; [|reflexivity].
      rewrite ?obind_eq. rewrite sb_balLeft_eq; [reflexivity|].
      apply andb_false_iff in Hh2 as [Hd'|Hb].
      * left. rewrite negb_false_iff in Hd'. apply (del_red_ok x0 f'' _ _ Ca ltac:(simpl; tauto) Hd), Hd'.
      * right. rewrite <- isr. congruence.
  - destruct f' as [|f'']; [reflexivity|]. simpl.
    destruct b as [|[] b1 bk bv b2]; rewrite ?obind_eq.
    + rewrite IH by (auto; lia). destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity.
    + rewrite IH by (auto; lia). destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity.
    + rewrite IH by (auto; lia). destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity.
  - unfold Sb.join, Sf.join. rewrite sb_join_eq. reflexivity.
Qed.

(* A node whose children have different black heights. *)
Fixpoint BadH (t0 : Tree) : Prop :=
  match t0 with E => False | T _ l _ _ r => bh l <> bh r \/ BadH l \/ BadH r end.

Lemma BadH_invh t0 : BadH t0 -> ~ invh t0.
Proof. induction t0 as [|c l IHl k' v' r IHr]; simpl; [tauto|]. intuition. Qed.

Lemma balance_id c l k0 v0 r : invc l -> invc r -> Sf.balance c l k0 v0 r = T c l k0 v0 r.
Proof. destruct c; [reflexivity|]. unfold Sf.balance. intros Hl Hr. des_trees; simpl in *; intuition. Qed.

Lemma bug_gen x0 : forall f t0, (2 * Sf.size t0 < f)%nat -> (Sf.size t0 < fuel)%nat -> invh t0 -> invc t0 ->
  hits x0 t0 = true -> exists o, Sb.del x0 t0 f = Some o /\ RbtLib.is_red o /\ BadH o.
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 Hf Hfu Ht Ct Hh.
  destruct f as [|f']; [lia|].
  destruct t0 as [|c a y vy b]; [discriminate|]. simpl in Hf, Hfu. destruct f' as [|f'']; [lia|].
  pose proof Ht as (Ha & Hb & Hab). pose proof Ct as (Ca & Cb & Cc).
  assert (Hfa : (2 * Sf.size a < f'')%nat) by lia. assert (Hfb : (2 * Sf.size b < f'')%nat) by lia.
  simpl in Hh. simpl Sb.del.
  destruct (Z.ltb_spec x0 y); [|destruct (Z.ltb_spec y x0)]; zdec; rewrite ?obind_eq; [| |discriminate].
  - simpl Sb.delLeft. destruct a as [|[] a1 ak av a2]; cbn [is_black] in Hh; [discriminate| |]; rewrite ?obind_eq.
    + destruct (IH f'' ltac:(lia) _ Hfa ltac:(lia) Ha Ca Hh) as (a' & Hd & Ra & Ba).
      rewrite Hd. exists (T R a' y vy b). split; [reflexivity|]. simpl. tauto.
    + apply orb_true_iff in Hh as [Hh|Hh].
      * destruct (IH f'' ltac:(lia) _ Hfa ltac:(lia) Ha Ca Hh) as (a' & Hd & Ra & Ba).
        rewrite Hd. rewrite ?obind_eq. destruct a' as [|[] a'1 ? ? a'2]; simpl in Ra; try tauto.
        exists (T R (T B a'1 z z0 a'2) y vy b). split; [reflexivity|]. simpl in *. tauto.
      * apply andb_true_iff in Hh as [Hd' Hrb]. rewrite negb_true_iff in Hd'.
        destruct (Bool.bool_dec (hits x0 (T B a1 ak av a2)) true) as [Hha|Hha].
        { destruct (IH f'' ltac:(lia) _ Hfa ltac:(lia) Ha Ca Hha) as (a' & Hd & Ra & Ba).
          rewrite Hd. rewrite ?obind_eq. destruct a' as [|[] a'1 ? ? a'2]; simpl in Ra; try tauto.
          exists (T R (T B a'1 z z0 a'2) y vy b). split; [reflexivity|]. simpl in *. tauto. }
        apply not_true_iff_false in Hha.
        rewrite (fix_gen x0 f'' _ Ca Hha).
        destruct (del_inv x0 f'' (T B a1 ak av a2) Hfa ltac:(lia) Ha Ca) as (a' & Hd & AI & _ & AB).
        destruct (AB eq_refl) as [ABh AC]. rewrite Hd. rewrite ?obind_eq.
        assert (Na : ~ RbtLib.is_red a').
        { intros Ra. apply (del_red_ok x0 f'' _ _ Ca ltac:(simpl; tauto) Hd) in Ra. congruence. }
        destruct c; [destruct (Cc eq_refl) as [_ Nx]; apply isr in Hrb; contradiction|].
        destruct b as [|[] bl bz bv c2]; simpl in Hrb; try discriminate.
        simpl in Hb, Cb, Hab, ABh. destruct Hb as (Hbl & Hc2 & Hbb). destruct Cb as (Cbl & Cc2 & Cbc).
        destruct (Cbc eq_refl) as [Nbl Nc2].
        destruct bl as [|[] ba bby bbv bb]; simpl in Hab, Nbl; [lia|tauto|].
        destruct c2 as [|[] c21 c2y c2v c22]; simpl in Hbb, Nc2; [lia|tauto|].
        destruct a' as [|[] a'1 ? ? a'2]; simpl in Na; try tauto.
        all: eexists; split; [reflexivity|]; split; [simpl; tauto|].
        all: rewrite balance_id by (simpl in *; tauto).
        all: simpl in *; right; right; left; lia.
  - simpl Sb.delRight. destruct b as [|[] b1 bk bv b2]; [discriminate| |]; rewrite ?obind_eq.
    + destruct (IH f'' ltac:(lia) _ Hfb ltac:(lia) Hb Cb Hh) as (b' & Hd & Rb & Bb).
      rewrite Hd. exists (T R a y vy b'). split; [destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity|]. simpl. tauto.
    + destruct (IH f'' ltac:(lia) _ Hfb ltac:(lia) Hb Cb Hh) as (b' & Hd & Rb & Bb).
      rewrite Hd. destruct b' as [|[] b'1 ? ? b'2]; simpl in Rb; try tauto.
      exists (T R a y vy (T B b'1 z z0 b'2)).
      split; [destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity|]. simpl in *. tauto.
Qed.

Lemma BadH_blacken t0 : BadH t0 -> BadH (Sf.blacken t0).
Proof. destruct t0; simpl; tauto. Qed.

Lemma sb_delete x0 t0 : Sb.delete x0 t0 = match Sb.del x0 t0 fuel with None => None | Some t' => Some (Sf.blacken t') end.
Proof. unfold Sb.delete. rewrite obind_eq. reflexivity. Qed.

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ DeleteValid fails on Sb. ---- *)
Theorem bug_soundness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  SpecSb.prop_DeleteValid x.(t) x.(k) = Some false.
Proof.
  intros Hv Hm Hf. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (bug_gen x.(k) fuel x.(t) Hf ltac:(lia) Ht Ct Hm) as (o & Hd & _ & Bo).
  unfold SpecSb.prop_DeleteValid, implies. rewrite impBO. change (SpecSb.isRBT x.(t)) with (SpecSf.isRBT x.(t)).
  rewrite Hv, sb_delete, Hd. f_equal. change SpecSb.isRBT with SpecSf.isRBT. apply isRBT_false.
  intros (_ & Hh & _). exact (BadH_invh _ (BadH_blacken _ Bo) Hh).
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> ~ P_sb x.
Proof. intros Hv Hm Hf HP. exact (HP (bug_soundness x Hv Hm Hf)). Qed.

(* ---- FIX SOUNDNESS: valid ∧ ¬b ⇒ Sb = Sf (validity used: no red-red; no fuel bound). ---- *)
Theorem fix_soundness x : valid x -> member x = false -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof.
  intros Hv Hm. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  rewrite sb_delete. unfold Sf.delete. rewrite obind_eq, (fix_gen x.(k) fuel x.(t) Ct Hm). reflexivity.
Qed.

(* ---- FIX CORRECTNESS ---- *)
Theorem fix_correctness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  SpecSf.prop_DeleteValid x.(t) x.(k) = Some true.
Proof. intros Hv _ Hf. apply sf_DeleteValid; auto. Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> P_sf x.
Proof. intros Hv Hm Hf. unfold P_sf. rewrite fix_correctness by auto. discriminate. Qed.

(* ---- EXACT FOOTPRINT, r = ¬b ---- *)
Lemma prop_congr t0 k0 : Sb.delete k0 t0 = Sf.delete k0 t0 -> SpecSb.prop_DeleteValid t0 k0 = SpecSf.prop_DeleteValid t0 k0.
Proof. intros H. unfold SpecSb.prop_DeleteValid, SpecSf.prop_DeleteValid. rewrite H. reflexivity. Qed.

Theorem footprint_sound x : valid x -> member x = false -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof. apply fix_soundness. Qed.

Theorem footprint_exact x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t).
Proof.
  intros Hv Hm Hf Heq. pose proof (bug_soundness x Hv Hm Hf) as Hb.
  rewrite prop_congr in Hb by exact Heq. rewrite fix_correctness in Hb by auto. discriminate.
Qed.
