(* etna-rocq-rbt miscolor_join_2. S = delete(k, t); Sb = RE.rbt.gen.Sb_miscolor_join_2 (_join's black-black
   arm, when the inner join is red, colours the two new children red instead of black), Sf =
   RE.rbt.gen.Sf; valid x = isRBT t; P = DeleteValid (as in the Lean proof); b = Pred.member
   (= hits k t true).
   Argument (as in Lean, McJ2): off join_bad the buggy join is the correct one (join_eq), so off
   hits(k, t, false) Sb = Sf (found_eq). Where join_bad holds, the buggy join returns a red tree that
   is inconsistent or one black level short, and inconsistent unless only the top (black-black)
   call is miscoloured (join_bad_inv); along del's search path below the found node this gives an
   inconsistent tree (del_bad). At the root key, with only the top call miscoloured, Sb's blackened
   result is consistent; it is valid exactly when top_bad_repaired holds (no red grandchild), which
   b excludes, and otherwise it has a red node with a red child.
   Plain fix soundness is false (the top_bad_repaired root case changes only the colours of the
   root's children), so the claim is REFINED fix soundness with the Lean α = (in-order list, isRBT)
   of the Some output, and P factors through it (P_factors). The exact footprint is the Lean
   r = ¬hits(k, t, false). DeleteDelete (dd_refined) is the metamorphic result of
   Lean's AlphaDeleteDelete.lean.
   Fuel: every claim except footprint_sound assumes 2 * size t < fuel; footprint_sound needs neither
   validity nor a fuel bound. *)
From Coq Require Import List ZArith Lia Bool Arith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_miscolor_join_2 SpecSb_miscolor_join_2.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.miscolor_join_2 Require Import Pred.
Module Sb := Sb_miscolor_join_2.
Module SpecSb := SpecSb_miscolor_join_2.
Local Open Scope Z_scope.

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.
Definition P_sb (x : Input) : Prop := SpecSb.prop_DeleteValid x.(t) x.(k) <> Some false.
Definition P_sf (x : Input) : Prop := SpecSf.prop_DeleteValid x.(t) x.(k) <> Some false.

(* ---- Sb's functions the mutant leaves unchanged ---- *)
Lemma sb_balLeft l k0 v0 r : Sb.balLeft l k0 v0 r = Sf.balLeft l k0 v0 r. Proof. reflexivity. Qed.
Lemma sb_balRight l k0 v0 r : Sb.balRight l k0 v0 r = Sf.balRight l k0 v0 r. Proof. reflexivity. Qed.
Lemma sb_delete x0 t0 : Sb.delete x0 t0 = match Sb.del x0 t0 fuel with None => None | Some t' => Some (Sf.blacken t') end.
Proof. unfold Sb.delete. rewrite obind_eq. reflexivity. Qed.

Arguments Sb.balLeft : simpl never.
Arguments Sb.balRight : simpl never.
Arguments Sb.join : simpl never.

Lemma isr t0 : is_red t0 = true <-> RbtLib.is_red t0.
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; intuition discriminate. Qed.

Lemma nr_false t0 : ~ RbtLib.is_red t0 -> is_red t0 = false.
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; tauto. Qed.

(* The tree has a red child. *)
Definition hrc (t0 : Tree) : bool := match t0 with E => false | T _ l _ _ r => is_red l || is_red r end.

Ltac bhtac := simpl in *; intuition (try lia; try discriminate).

(* ---- balLeft facts that need no colour invariant ---- *)
Lemma balLeft_TB l k0 v0 r1 rk rv r2 : exists o, Sf.balLeft l k0 v0 (T B r1 rk rv r2) = Some o /\
  is_red o = (is_red l || is_red r1 || is_red r2) /\
  (invh l -> invh r1 -> invh r2 -> bh r1 = bh r2 -> bh l = bh r1 -> invh o /\ bh o = S (bh l)) /\
  (is_red o = true -> hrc o = false).
Proof.
  unfold Sf.balLeft, Sf.balance.
  destruct l as [|[] ? ? ? ?]; destruct r1 as [|[] ? ? ? ?]; destruct r2 as [|[] ? ? ? ?];
    eexists; (split; [reflexivity|]); simpl; (split; [reflexivity|]); intuition (try lia; try discriminate).
Qed.

(* ---- The correct join: root colour = join_red; consistency without colour invariants;
        on a red result, a red child iff join_has_red_child ---- *)
Lemma sf_join_red f : forall a b j, Sf._join a b f = Some j -> is_red j = join_red a b.
Proof.
  induction f as [|f IH]; intros a b j H; [discriminate|].
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2]; simpl in H; rewrite ?obind_eq in H.
  all: try (injection H as <-; reflexivity).
  - destruct (Sf._join a2 b1 f) as [[|[] ? ? ? ?]|]; try discriminate; injection H as <-; reflexivity.
  - destruct (Sf._join a2 (T B b1 bk bv b2) f); try discriminate; injection H as <-; reflexivity.
  - destruct (Sf._join (T B a1 ak av a2) b1 f); try discriminate; injection H as <-; reflexivity.
  - destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj; [|discriminate].
    pose proof (IH _ _ _ Hj) as Ej. simpl. rewrite <- Ej.
    destruct bc as [|[] b' z vz c'].
    2: { injection H as <-. reflexivity. }
    all: match type of H with Sf.balLeft _ _ _ (T B ?r1 _ _ _) = _ =>
           destruct (balLeft_TB a1 ak av r1 bk bv b2) as (o & Ho & Ro & _) end.
    all: rewrite Ho in H; injection H as <-; rewrite Ro; simpl; rewrite ?orb_false_r; reflexivity.
Qed.

Lemma sf_join_invh f : forall a b, (Sf.size a + Sf.size b < f)%nat -> invh a -> invh b -> bh a = bh b ->
  exists j, Sf._join a b f = Some j /\ invh j /\ bh j = bh a.
Proof.
  induction f as [|f IH]; intros a b Hf Ha Hb Hab; [lia|].
  destruct a as [|ca a1 ak av a2]; [exists b; auto|].
  destruct b as [|cb b1 bk bv b2]; [exists (T ca a1 ak av a2); destruct ca; auto|].
  simpl in Hf. destruct ca, cb; simpl in Ha, Hb, Hab; simpl; rewrite ?obind_eq.
  - destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia)) as (bc & Hj & I & Bc).
    rewrite Hj. destruct bc as [|[] ? ? ? ?]; eexists; (split; [reflexivity|]); bhtac.
  - destruct (IH a2 (T B b1 bk bv b2) ltac:(simpl; lia) ltac:(tauto) ltac:(simpl; tauto) ltac:(simpl; lia))
      as (t' & Hj & I & Bc).
    rewrite Hj. eexists; (split; [reflexivity|]); bhtac.
  - destruct (IH (T B a1 ak av a2) b1 ltac:(simpl; lia) ltac:(simpl; tauto) ltac:(tauto) ltac:(simpl; lia))
      as (t' & Hj & I & Bc).
    rewrite Hj. eexists; (split; [reflexivity|]); bhtac.
  - destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia)) as (bc & Hj & I & Bc).
    rewrite Hj. destruct bc as [|[] b' z vz c'].
    2: { eexists; (split; [reflexivity|]); bhtac. }
    all: match goal with |- context [Sf.balLeft _ _ _ (T B ?r1 _ _ _)] =>
           destruct (balLeft_TB a1 ak av r1 bk bv b2) as (o & Ho & _ & Og & _) end.
    all: rewrite Ho; exists o; split; [reflexivity|].
    all: simpl in I, Bc; destruct (Og ltac:(tauto) ltac:(simpl; tauto) ltac:(tauto) ltac:(simpl; lia) ltac:(simpl; lia)) as [O1 O2].
    all: split; [exact O1|simpl; lia].
Qed.

Lemma sf_join_hrc f : forall a b j, invc a -> invc b -> Sf._join a b f = Some j -> is_red j = true ->
  hrc j = join_has_red_child a b.
Proof.
  induction f as [|f IH]; intros a b j Ca Cb H Rj; [discriminate|].
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2]; simpl in H; rewrite ?obind_eq in H.
  all: try (injection H as <-; simpl in Rj |- *; try discriminate; reflexivity).
  - destruct (Sf._join a2 b1 f) as [[|[] ? ? ? ?]|]; try discriminate; injection H as <-;
      simpl; rewrite ?orb_true_r; reflexivity.
  - simpl in Ca. destruct (Sf._join a2 (T B b1 bk bv b2) f) as [t'|] eqn:Hj; try discriminate. injection H as <-.
    simpl. rewrite (nr_false a1) by tauto. rewrite (sf_join_red _ _ _ _ Hj). reflexivity.
  - simpl in Cb. destruct (Sf._join (T B a1 ak av a2) b1 f) as [t'|] eqn:Hj; try discriminate. injection H as <-.
    simpl. rewrite (nr_false b2) by tauto. rewrite (sf_join_red _ _ _ _ Hj), orb_false_r. reflexivity.
  - destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj; [|discriminate].
    destruct bc as [|[] b' z vz c'].
    2: { injection H as <-. reflexivity. }
    all: match type of H with Sf.balLeft _ _ _ (T B ?r1 _ _ _) = _ =>
           destruct (balLeft_TB a1 ak av r1 bk bv b2) as (o & Ho & _ & _ & Oh) end.
    all: rewrite Ho in H; injection H as <-; simpl; apply Oh, Rj.
Qed.

(* ---- FIX: off join_bad the buggy join is the correct one; off hits(k, t, false) Sb = Sf ---- *)
Lemma join_eq f : forall a b, join_bad a b = false -> Sb._join a b f = Sf._join a b f.
Proof.
  induction f as [|f IH]; intros a b Hh; [reflexivity|].
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2]; try reflexivity.
  all: rewrite join_bad_eq in Hh; simpl in Hh; simpl.
  - rewrite IH by exact Hh. reflexivity.
  - rewrite IH by exact Hh. reflexivity.
  - rewrite IH by exact Hh. reflexivity.
  - apply orb_false_iff in Hh as [Ht Hi]. rewrite IH by exact Hi.
    destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj; [|reflexivity].
    rewrite <- (sf_join_red _ _ _ _ Hj) in Ht.
    destruct bc as [|[] ? ? ? ?]; try discriminate; apply sb_balLeft.
Qed.

Lemma found_eq x0 : forall f t0, hits x0 t0 false = false -> Sb.del x0 t0 f = Sf.del x0 t0 f.
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 Hh.
  destruct f as [|f']; [reflexivity|].
  destruct t0 as [|c a y vy b]; [reflexivity|]. simpl in Hh. simpl.
  destruct (Z.ltb_spec x0 y); [|destruct (Z.ltb_spec y x0)]; zdec; rewrite ?obind_eq.
  - destruct f' as [|f'']; [reflexivity|]. simpl.
    destruct a as [|[] a1 ak av a2]; rewrite ?obind_eq; rewrite IH by (auto; lia); try reflexivity.
    all: destruct (Sf.del x0 (T B a1 ak av a2) f''); [|reflexivity]; rewrite ?obind_eq, sb_balLeft; reflexivity.
  - destruct f' as [|f'']; [reflexivity|]. simpl.
    destruct b as [|[] b1 bk bv b2]; rewrite ?obind_eq; rewrite IH by (auto; lia);
      destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; try reflexivity.
    all: try (destruct (Sf.del x0 (T B b1 bk bv b2) f''); [|reflexivity]; rewrite ?obind_eq, sb_balRight; reflexivity).
  - unfold Sb.join, Sf.join. rewrite join_eq by (rewrite andb_true_r in Hh; exact Hh). reflexivity.
Qed.

(* ---- BUG: the buggy join where join_bad holds ---- *)
Definition special (a b : Tree) : Prop :=
  exists a1 ak av a2 b1 bk bv b2, a = T B a1 ak av a2 /\ b = T B b1 bk bv b2 /\
    join_red a2 b1 = true /\ join_bad a2 b1 = false.

Lemma join_bad_inv f : forall a b, (Sf.size a + Sf.size b < f)%nat -> invh a -> invh b -> bh a = bh b ->
  join_bad a b = true ->
  exists j, Sb._join a b f = Some j /\ is_red j = true /\ (~ invh j \/ bh j <> bh a) /\
    (~ special a b -> ~ invh j).
Proof.
  induction f as [|f IH]; intros a b Hf Ha Hb Hab Hj0; [lia|].
  destruct a as [|ca a1 ak av a2]; [rewrite join_bad_eq in Hj0; discriminate|].
  destruct b as [|cb b1 bk bv b2]; [destruct ca; discriminate|].
  rewrite join_bad_eq in Hj0. simpl in Hf.
  destruct ca, cb; simpl in Ha, Hb, Hab, Hj0; simpl; rewrite ?obind_eq.
  - destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia) Hj0) as (bc & Hj & Rbc & Bbc & _).
    rewrite Hj. destruct bc as [|[] b' z vz c']; try discriminate.
    eexists; (split; [reflexivity|]); (split; [reflexivity|]).
    assert (N : ~ invh (T R (T R a1 ak av b') z vz (T R c' bk bv b2))) by bhtac.
    split; [left; exact N|intros _; exact N].
  - destruct (IH a2 (T B b1 bk bv b2) ltac:(simpl; lia) ltac:(tauto) ltac:(simpl; tauto) ltac:(simpl; lia) Hj0)
      as (t' & Hj & Rt & Bt & _).
    rewrite Hj. eexists; (split; [reflexivity|]); (split; [reflexivity|]).
    assert (N : ~ invh (T R a1 ak av t')) by bhtac.
    split; [left; exact N|intros _; exact N].
  - destruct (IH (T B a1 ak av a2) b1 ltac:(simpl; lia) ltac:(simpl; tauto) ltac:(tauto) ltac:(simpl; lia) Hj0)
      as (t' & Hj & Rt & Bt & _).
    rewrite Hj. eexists; (split; [reflexivity|]); (split; [reflexivity|]).
    assert (N : ~ invh (T R t' bk bv b2)) by bhtac.
    split; [left; exact N|intros _; exact N].
  - destruct (join_bad a2 b1) eqn:Hb21.
    + destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia) Hb21) as (bc & Hj & Rbc & Bbc & _).
      rewrite Hj. destruct bc as [|[] b' z vz c']; try discriminate.
      eexists; (split; [reflexivity|]); (split; [reflexivity|]).
      assert (N : ~ invh (T R (T R a1 ak av b') z vz (T R c' bk bv b2))) by bhtac.
      split; [left; exact N|intros _; exact N].
    + rewrite orb_false_r in Hj0.
      destruct (sf_join_invh f a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia)) as (bc & Hj & Ibc & Bbc).
      rewrite join_eq, Hj by exact Hb21. pose proof (sf_join_red _ _ _ _ Hj) as Rbc. rewrite Hj0 in Rbc.
      destruct bc as [|[] b' z vz c']; try discriminate.
      eexists; (split; [reflexivity|]); (split; [reflexivity|]). split; [right; simpl in *; lia|].
      intros Ns. exfalso. apply Ns. exists a1, ak, av, a2, b1, bk, bv, b2. auto.
Qed.

(* ---- BUG: the buggy del on a hit below the root ---- *)
Definition bhc (t0 : Tree) : nat := match t0 with E => 0 | T _ a _ _ _ => bh a end.

Lemma del_bad x0 : forall f t0, (2 * Sf.size t0 < f)%nat -> (Sf.size t0 < fuel)%nat -> invh t0 ->
  hits x0 t0 false = true ->
  exists o, Sb.del x0 t0 f = Some o /\ is_red o = true /\ (~ invh o \/ bh o <> bhc t0) /\
    (forall c a y vy b, t0 = T c a y vy b -> y <> x0 -> ~ invh o).
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 Hf Hfu Ht Hh.
  destruct f as [|f']; [lia|].
  destruct t0 as [|c a y vy b]; [discriminate|]. simpl in Hf, Hfu. destruct f' as [|f'']; [lia|].
  pose proof Ht as (Ha & Hb & Hab).
  assert (Hfa : (2 * Sf.size a < f'')%nat) by lia. assert (Hfb : (2 * Sf.size b < f'')%nat) by lia.
  assert (Hua : (Sf.size a < fuel)%nat) by lia. assert (Hub : (Sf.size b < fuel)%nat) by lia.
  simpl in Hh.
  assert (Fin : forall o, Sb.del x0 (T c a y vy b) (S (S f'')) = Some o -> is_red o = true -> ~ invh o ->
            exists o, Sb.del x0 (T c a y vy b) (S (S f'')) = Some o /\ is_red o = true /\
              (~ invh o \/ bh o <> bhc (T c a y vy b)) /\
              (forall c0 a0 y0 vy0 b0, T c a y vy b = T c0 a0 y0 vy0 b0 -> y0 <> x0 -> ~ invh o))
    by (intros o Ho Ro No; exists o; repeat split; auto).
  destruct (Z.ltb_spec x0 y); [|destruct (Z.ltb_spec y x0)].
  - (* left *)
    destruct (IH f'' ltac:(lia) _ Hfa Hua Ha Hh) as (oa & Hd & Ra & Ba & _).
    destruct oa as [|[] r1 rz rv r2]; try discriminate.
    destruct a as [|[] a1 ak av a2]; [discriminate| |].
    + apply (Fin (T R (T R r1 rz rv r2) y vy b)).
      * simpl. zdec. rewrite ?obind_eq. simpl. rewrite Hd. reflexivity.
      * reflexivity.
      * bhtac.
    + apply (Fin (T R (T B r1 rz rv r2) y vy b)).
      * simpl. zdec. rewrite ?obind_eq. simpl. rewrite Hd, ?obind_eq, sb_balLeft. reflexivity.
      * reflexivity.
      * bhtac.
  - (* right *)
    destruct (IH f'' ltac:(lia) _ Hfb Hub Hb Hh) as (ob & Hd & Rb & Bb & _).
    destruct ob as [|[] r1 rz rv r2]; try discriminate.
    destruct b as [|[] b1 bk bv b2]; [discriminate| |].
    + apply (Fin (T R a y vy (T R r1 rz rv r2))).
      * simpl. zdec. rewrite ?obind_eq. simpl. rewrite Hd. destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity.
      * reflexivity.
      * bhtac.
    + apply (Fin (T R a y vy (T B r1 rz rv r2))).
      * simpl. zdec. rewrite ?obind_eq. simpl. rewrite Hd, ?obind_eq, sb_balRight.
        unfold Sf.balRight. destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity.
      * reflexivity.
      * bhtac.
  - (* found *)
    assert (y = x0) by lia. subst y. rewrite ?Z.ltb_irrefl, ?andb_true_r in Hh.
    destruct (join_bad_inv fuel a b ltac:(lia) Ha Hb Hab Hh) as (j & Hj & Rj & Bj & _).
    exists j. split; [simpl; zdec; rewrite ?obind_eq; unfold Sb.join; rewrite Hj; reflexivity|].
    split; [exact Rj|]. split; [exact Bj|].
    intros ? ? ? ? ? E Ne. injection E as _ _ Ey. congruence.
Qed.

Lemma invh_blacken t0 : invh (Sf.blacken t0) <-> invh t0.
Proof. destruct t0; simpl; tauto. Qed.

Lemma fuel_S : (0 < fuel)%nat -> exists g, fuel = S g.
Proof. destruct fuel as [|g]; [lia|eauto]. Qed.

(* delete at the root key: the blackened join of the root's children *)
Lemma root_sf c l y vy r : (0 < fuel)%nat ->
  Sf.delete y (T c l y vy r) = match Sf._join l r fuel with None => None | Some j => Some (Sf.blacken j) end.
Proof.
  intros Hf. destruct (fuel_S Hf) as [g Hg]. unfold Sf.delete. rewrite Hg. simpl Sf.del. zdec.
  unfold Sf.join. rewrite <- Hg. destruct (Sf._join l r fuel); reflexivity.
Qed.

Lemma root_sb c l y vy r : (0 < fuel)%nat ->
  Sb.delete y (T c l y vy r) = match Sb._join l r fuel with None => None | Some j => Some (Sf.blacken j) end.
Proof.
  intros Hf. destruct (fuel_S Hf) as [g Hg]. rewrite sb_delete. rewrite Hg. simpl Sb.del. zdec.
  unfold Sb.join. rewrite <- Hg. destruct (Sb._join l r fuel); reflexivity.
Qed.

(* The top black-black call, with a red correct inner join and no nested hit. *)
Lemma top_bb g a1 ak av a2 b1 bk bv b2 b' z vz c' : join_bad a2 b1 = false ->
  Sf._join a2 b1 g = Some (T R b' z vz c') ->
  Sb._join (T B a1 ak av a2) (T B b1 bk bv b2) (S g) = Some (T R (T R a1 ak av b') z vz (T R c' bk bv b2)) /\
  Sf._join (T B a1 ak av a2) (T B b1 bk bv b2) (S g) = Some (T R (T B a1 ak av b') z vz (T B c' bk bv b2)).
Proof. intros Hb Hj. simpl. rewrite join_eq by exact Hb. rewrite Hj. split; reflexivity. Qed.

(* ---- The root case: the top call is the only miscoloured one ---- *)
Lemma special_root c a1 ak av a2 b1 bk bv b2 y vy t' :
  invh (T c (T B a1 ak av a2) y vy (T B b1 bk bv b2)) -> invc (T c (T B a1 ak av a2) y vy (T B b1 bk bv b2)) ->
  (0 < fuel)%nat -> Sf.delete y (T c (T B a1 ak av a2) y vy (T B b1 bk bv b2)) = Some t' ->
  join_red a2 b1 = true -> join_bad a2 b1 = false ->
  exists b' z vz c',
    Sb.delete y (T c (T B a1 ak av a2) y vy (T B b1 bk bv b2)) = Some (T B (T R a1 ak av b') z vz (T R c' bk bv b2)) /\
    t' = T B (T B a1 ak av b') z vz (T B c' bk bv b2) /\
    hrc (T R b' z vz c') = join_has_red_child a2 b1.
Proof.
  intros Ht Ct Hf Hd Jr Jb. destruct (fuel_S Hf) as [g Hg].
  rewrite root_sf in Hd by exact Hf. rewrite root_sb by exact Hf. rewrite Hg in Hd |- *.
  simpl in Hd. destruct (Sf._join a2 b1 g) as [bc|] eqn:Hj; [|discriminate].
  pose proof (sf_join_red _ _ _ _ Hj) as Rbc. rewrite Jr in Rbc.
  destruct bc as [|[] b' z vz c']; try discriminate.
  destruct (top_bb g a1 ak av a2 b1 bk bv b2 b' z vz c' Jb Hj) as [E1 _]. rewrite E1.
  injection Hd as <-. exists b', z, vz, c'. split; [reflexivity|]. split; [reflexivity|].
  apply (sf_join_hrc g); [simpl in Ct; tauto|simpl in Ct; tauto|exact Hj|reflexivity].
Qed.

Lemma root_case x : member x = false -> hits x.(k) x.(t) false = true ->
  exists c a1 ak av a2 b1 bk bv b2 vy, x.(t) = T c (T B a1 ak av a2) x.(k) vy (T B b1 bk bv b2) /\
    join_red a2 b1 = true /\ join_bad a2 b1 = false /\ is_red a1 = false /\ is_red b2 = false /\
    join_has_red_child a2 b1 = false.
Proof.
  destruct x as [k0 [|c l y vy r]]; unfold member; simpl; [discriminate|].
  intros Hm Hh. destruct (Z.ltb_spec k0 y); [rewrite Hh in Hm; discriminate|].
  destruct (Z.ltb_spec y k0); [rewrite Hh in Hm; discriminate|]. assert (y = k0) by lia. subst y.
  rewrite andb_true_r in Hh. rewrite Hh in Hm. simpl in Hm. apply negb_false_iff in Hm.
  destruct l as [|[] a1 ak av a2]; destruct r as [|[] b1 bk bv b2]; try discriminate.
  simpl in Hm. apply andb_true_iff in Hm as [Hm H5]. apply andb_true_iff in Hm as [Hm H4].
  apply andb_true_iff in Hm as [Hm H3]. apply andb_true_iff in Hm as [H1 H2].
  apply negb_true_iff in H2, H3, H4, H5.
  exists c, a1, ak, av, a2, b1, bk, bv, b2, vy. auto 10.
Qed.

Lemma hits_nonroot k0 c l y vy r : y <> k0 -> hits k0 (T c l y vy r) true = hits k0 (T c l y vy r) false.
Proof. intros H. simpl. destruct (Z.ltb_spec k0 y), (Z.ltb_spec y k0); try reflexivity. lia. Qed.

Lemma special_dec a b : special a b \/ ~ special a b.
Proof.
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2];
    try (right; intros (? & ? & ? & ? & ? & ? & ? & ? & E1 & E2 & _); discriminate).
  destruct (join_red a2 b1) eqn:E1, (join_bad a2 b1) eqn:E2;
    try (right; intros (? & ? & ? & ? & ? & ? & ? & ? & E3 & E4 & H1 & H2);
         injection E3 as <- <- <- <-; injection E4 as <- <- <- <-; congruence).
  left. exists a1, ak, av, a2, b1, bk, bv, b2. auto.
Qed.

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ DeleteValid fails on Sb. ---- *)
Theorem bug_soundness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  SpecSb.prop_DeleteValid x.(t) x.(k) = Some false.
Proof.
  intros Hv Hm Hf. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  assert (Bad : exists o, Sb.delete x.(k) x.(t) = Some o /\ ~ (invh o /\ invc o)).
  { destruct x as [k0 [|c l y vy r]]; simpl in *; [discriminate|].
    destruct (Z.eqb_spec y k0) as [<-|Ne].
    - unfold member in Hm. simpl in Hm. rewrite Z.ltb_irrefl in Hm. simpl in Hm.
      apply andb_true_iff in Hm as [Hjb Htbr]. apply negb_true_iff in Htbr.
      pose proof Ht as (Hl & Hr & Hlr).
      destruct (special_dec l r) as [Sp|Ns'].
      + destruct Sp as (a1 & ak & av & a2 & b1 & bk & bv & b2 & -> & -> & Jr & Jb).
        destruct (delete_correct y (T c (T B a1 ak av a2) y vy (T B b1 bk bv b2)) Bt Ht Ct Hf) as (t' & Hd & _).
        destruct (special_root c a1 ak av a2 b1 bk bv b2 y vy t' Ht Ct ltac:(lia) Hd Jr Jb)
          as (b' & z & vz & c' & Hs & _ & Hh).
        eexists; split; [exact Hs|].
        simpl in Htbr. rewrite Jr, Jb in Htbr. simpl in Htbr, Hh.
        intros [_ Co]. simpl in Co. destruct Co as ((_ & _ & C1) & (_ & _ & C2) & _).
        destruct (C1 eq_refl) as [N1 N2]. destruct (C2 eq_refl) as [N3 N4].
        rewrite (nr_false _ N1), (nr_false _ N4) in Htbr. rewrite (nr_false _ N2), (nr_false _ N3) in Hh.
        rewrite <- Hh in Htbr. discriminate.
      + destruct (join_bad_inv fuel l r ltac:(lia) Hl Hr Hlr Hjb) as (j & Hj & _ & _ & Ns).
        rewrite root_sb by lia. rewrite Hj. exists (Sf.blacken j). split; [reflexivity|].
        intros [Hi _]. apply (proj1 (invh_blacken j)) in Hi. exact (Ns Ns' Hi).
    - assert (Hm' : hits k0 (T c l y vy r) false = true) by (rewrite <- hits_nonroot by exact Ne; exact Hm).
      destruct (del_bad k0 fuel (T c l y vy r) Hf ltac:(simpl; lia) Ht Hm') as (o & Hd & _ & _ & No).
      exists (Sf.blacken o). rewrite sb_delete, Hd. split; [reflexivity|].
      intros [Hi _]. apply (proj1 (invh_blacken o)) in Hi. exact (No _ _ _ _ _ eq_refl Ne Hi). }
  destruct Bad as (o & Hd & No).
  unfold SpecSb.prop_DeleteValid, implies. rewrite impBO. change (SpecSb.isRBT x.(t)) with (SpecSf.isRBT x.(t)).
  rewrite Hv, Hd. f_equal. change SpecSb.isRBT with SpecSf.isRBT. apply isRBT_false. tauto.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> ~ P_sb x.
Proof. intros Hv Hm Hf HP. exact (HP (bug_soundness x Hv Hm Hf)). Qed.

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

(* ---- EXACT FOOTPRINT, sound direction: r = ¬hits(k, t, false) (the Lean r) ⇒ Sb = Sf. ---- *)
Definition r_fp (x : Input) : Prop := hits x.(k) x.(t) false = false.

Theorem footprint_sound x : r_fp x -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof. intros Hr. rewrite sb_delete. unfold Sf.delete. rewrite obind_eq, found_eq by exact Hr. reflexivity. Qed.

(* ---- FIX SOUNDNESS, refined: ¬b ⇒ α(Sb) = α(Sf). ---- *)
Theorem refined_fix_soundness x : valid x -> member x = false -> (2 * Sf.size x.(t) < fuel)%nat ->
  alpha (Sb.delete x.(k) x.(t)) = alpha (Sf.delete x.(k) x.(t)).
Proof.
  intros Hv Hm Hf. destruct (hits x.(k) x.(t) false) eqn:Hh; [|rewrite footprint_sound by exact Hh; reflexivity].
  pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (delete_correct x.(k) x.(t) Bt Ht Ct Hf) as (t' & Hd & B' & H' & C' & _).
  destruct (root_case x Hm Hh) as (c & a1 & ak & av & a2 & b1 & bk & bv & b2 & vy & Et & Jr & Jb & N1 & N4 & Nj).
  rewrite Et in *.
  destruct (special_root c a1 ak av a2 b1 bk bv b2 x.(k) vy t' Ht Ct ltac:(lia) Hd Jr Jb)
    as (b' & z & vz & c' & Hs & -> & Hh').
  rewrite Hs, Hd. simpl. f_equal. f_equal.
  rewrite Nj in Hh'. simpl in Hh'. apply orb_false_iff in Hh' as [N2 N3].
  assert (M1 : ~ RbtLib.is_red a1) by (rewrite <- isr; congruence).
  assert (M2 : ~ RbtLib.is_red b') by (rewrite <- isr; congruence).
  assert (M3 : ~ RbtLib.is_red c') by (rewrite <- isr; congruence).
  assert (M4 : ~ RbtLib.is_red b2) by (rewrite <- isr; congruence).
  transitivity true; [|symmetry; apply isRBT_iff; auto].
  apply isRBT_iff. simpl in B', H', C' |- *. intuition (try lia; try discriminate).
Qed.

Theorem fix_soundness_P x : valid x -> member x = false -> (2 * Sf.size x.(t) < fuel)%nat -> (P_sb x <-> P_sf x).
Proof. intros Hv Hm Hf. unfold P_sb, P_sf. rewrite P_factors by (apply refined_fix_soundness; auto). tauto. Qed.

(* ---- FIX CORRECTNESS ---- *)
Theorem fix_correctness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  SpecSf.prop_DeleteValid x.(t) x.(k) = Some true.
Proof. intros Hv _ Hf. apply sf_DeleteValid; auto. Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> P_sf x.
Proof. intros Hv Hm Hf. unfold P_sf. rewrite fix_correctness by auto. discriminate. Qed.

(* ---- EXACT FOOTPRINT, exact direction: ¬r ⇒ Sb ≠ Sf ---- *)
Lemma prop_congr t0 k0 : Sb.delete k0 t0 = Sf.delete k0 t0 -> SpecSb.prop_DeleteValid t0 k0 = SpecSf.prop_DeleteValid t0 k0.
Proof. intros H. unfold SpecSb.prop_DeleteValid, SpecSf.prop_DeleteValid. rewrite H. reflexivity. Qed.

Theorem footprint_exact x : valid x -> (2 * Sf.size x.(t) < fuel)%nat -> ~ r_fp x ->
  Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t).
Proof.
  intros Hv Hf Hr Heq. unfold r_fp in Hr. apply not_false_is_true in Hr.
  destruct (member x) eqn:Hm.
  - pose proof (bug_soundness x Hv Hm Hf) as Hb.
    rewrite prop_congr in Hb by exact Heq. rewrite fix_correctness in Hb by auto. discriminate.
  - pose proof Hv as (Bt & Ht & Ct)%valid_iff.
    destruct (delete_correct x.(k) x.(t) Bt Ht Ct Hf) as (t' & Hd & _).
    destruct (root_case x Hm Hr) as (c & a1 & ak & av & a2 & b1 & bk & bv & b2 & vy & Et & Jr & Jb & _).
    rewrite Et in *.
    destruct (special_root c a1 ak av a2 b1 bk bv b2 x.(k) vy t' Ht Ct ltac:(lia) Hd Jr Jb)
      as (b' & z & vz & c' & Hs & -> & _).
    rewrite Hs, Hd in Heq. discriminate Heq.
Qed.

Theorem footprint_iff x : valid x -> (2 * Sf.size x.(t) < fuel)%nat ->
  (Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t) <-> r_fp x).
Proof.
  intros Hv Hf. split; [|apply footprint_sound].
  intros Heq. unfold r_fp. destruct (hits x.(k) x.(t) false) eqn:Hh; [|reflexivity].
  exfalso. apply (footprint_exact x Hv Hf); [unfold r_fp; congruence|exact Heq].
Qed.

(* F ∖ b: the top_bad_repaired root case. *)
Theorem collateral x : valid x -> (2 * Sf.size x.(t) < fuel)%nat ->
  (Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t) /\ member x = false) <->
  (member x = false /\ exists c a1 ak av a2 b1 bk bv b2 vy,
     x.(t) = T c (T B a1 ak av a2) x.(k) vy (T B b1 bk bv b2) /\ join_red a2 b1 = true /\
     join_bad a2 b1 = false /\ is_red a1 = false /\ is_red b2 = false /\ join_has_red_child a2 b1 = false).
Proof.
  intros Hv Hf. rewrite footprint_iff by auto. unfold r_fp. split.
  - intros [Hr Hm]. split; [exact Hm|]. apply root_case; [exact Hm|]. apply not_false_is_true, Hr.
  - intros [Hm (c & a1 & ak & av & a2 & b1 & bk & bv & b2 & vy & Et & Jr & Jb & _)]. split; [|exact Hm].
    rewrite Et. simpl. rewrite Z.ltb_irrefl, join_bad_eq. simpl. rewrite Jr. discriminate.
Qed.

(* ---- DeleteDelete (Lean AlphaDeleteDelete.dd_refined): for valid t, if each of the four S inputs
   of the Sb run is outside b, DeleteDelete gives Some true on Sb and on Sf. ---- *)
Lemma size_toList t0 : Sf.size t0 = List.length (toList t0).
Proof. induction t0 as [|c l IHl k0 v r IHr]; simpl; [reflexivity|]. rewrite length_app. simpl. lia. Qed.

Lemma deleteKey_comm a b l : deleteKey a (deleteKey b l) = deleteKey b (deleteKey a l).
Proof.
  unfold deleteKey. induction l as [|p l IH]; [reflexivity|]. simpl.
  destruct (negb (fst p =? b)) eqn:Eb, (negb (fst p =? a)) eqn:Ea; simpl; rewrite ?Ea, ?Eb, ?IH; reflexivity.
Qed.

Definition Good (D : Z -> Tree -> option Tree) (j : Z) (y y' : Tree) : Prop :=
  D j y = Some y' /\ SpecSf.isRBT y' = true /\ toList y' = deleteKey j (toList y) /\ (Sf.size y' <= Sf.size y)%nat.

Lemma good_size y y' j : toList y' = deleteKey j (toList y) -> (Sf.size y' <= Sf.size y)%nat.
Proof. intros H. rewrite !size_toList, H. unfold deleteKey. apply filter_length_le. Qed.

Lemma sf_good j y : SpecSf.isRBT y = true -> (2 * Sf.size y < fuel)%nat -> exists y', Good Sf.delete j y y'.
Proof.
  intros Hv Hf. pose proof Hv as (By & Hy & Cy)%isRBT_iff.
  destruct (delete_correct j y By Hy Cy Hf) as (y' & Hd & B' & H' & C' & L').
  exists y'. repeat split; auto. apply isRBT_iff; auto. eapply good_size; eauto.
Qed.

Lemma sb_good j y : SpecSf.isRBT y = true -> (2 * Sf.size y < fuel)%nat -> member {| k := j; t := y |} = false ->
  exists y', Good Sb.delete j y y'.
Proof.
  intros Hv Hf Hm. destruct (sf_good j y Hv Hf) as (yf & Hd & R' & L' & S').
  pose proof (refined_fix_soundness {| k := j; t := y |} Hv Hm Hf) as Ha. simpl in Ha. rewrite Hd in Ha.
  destruct (Sb.delete j y) as [yb|] eqn:Hb; [|discriminate]. simpl in Ha. injection Ha as La Ra.
  exists yb. unfold Good. rewrite Ra, La. repeat split; auto. eapply good_size. rewrite La. exact L'.
Qed.

Lemma dd_true (D : Z -> Tree -> option Tree) t0 k0 k1 tp tpp t1p t1pp :
  Good D k1 t0 tp -> Good D k0 tp tpp -> Good D k0 t0 t1p -> Good D k1 t1p t1pp ->
  match D k1 t0 with
  | None => false
  | Some t' => match D k0 t' with
    | None => false
    | Some t'' => match D k0 t0 with
      | None => false
      | Some t1' => match D k1 t1' with
        | None => false
        | Some t1'' => (toList t'' = toList t1'')?
        end end end end = true.
Proof.
  intros (E1 & _ & L1 & _) (E2 & _ & L2 & _) (E3 & _ & L3 & _) (E4 & _ & L4 & _).
  rewrite E1, E2, E3, E4. apply dec_true. rewrite L2, L4, L1, L3. apply deleteKey_comm.
Qed.

Theorem dd_refined t0 k0 k1 : SpecSf.isRBT t0 = true -> (2 * Sf.size t0 < fuel)%nat ->
  member {| k := k1; t := t0 |} = false ->
  (forall tp, Sb.delete k1 t0 = Some tp -> member {| k := k0; t := tp |} = false) ->
  member {| k := k0; t := t0 |} = false ->
  (forall t1p, Sb.delete k0 t0 = Some t1p -> member {| k := k1; t := t1p |} = false) ->
  SpecSb.prop_DeleteDelete t0 k0 k1 = Some true /\ SpecSf.prop_DeleteDelete t0 k0 k1 = Some true.
Proof.
  intros Hv Hf H1 H2 H3 H4. split.
  - unfold SpecSb.prop_DeleteDelete, implies. rewrite impBB.
    change SpecSb.isRBT with SpecSf.isRBT. change SpecSb.toList with SpecSf.toList. rewrite Hv. f_equal.
    destruct (sb_good k1 t0 Hv Hf H1) as (tp & G1). pose proof G1 as (E1 & V1 & _ & S1).
    destruct (sb_good k0 tp V1 ltac:(lia) (H2 tp E1)) as (tpp & G2).
    destruct (sb_good k0 t0 Hv Hf H3) as (t1p & G3). pose proof G3 as (E3 & V3 & _ & S3).
    destruct (sb_good k1 t1p V3 ltac:(lia) (H4 t1p E3)) as (t1pp & G4).
    exact (dd_true Sb.delete t0 k0 k1 tp tpp t1p t1pp G1 G2 G3 G4).
  - unfold SpecSf.prop_DeleteDelete, implies. rewrite impBB, Hv. f_equal.
    destruct (sf_good k1 t0 Hv Hf) as (tp & G1). pose proof G1 as (E1 & V1 & _ & S1).
    destruct (sf_good k0 tp V1 ltac:(lia)) as (tpp & G2).
    destruct (sf_good k0 t0 Hv Hf) as (t1p & G3). pose proof G3 as (E3 & V3 & _ & S3).
    destruct (sf_good k1 t1p V3 ltac:(lia)) as (t1pp & G4).
    exact (dd_true Sf.delete t0 k0 k1 tp tpp t1p t1pp G1 G2 G3 G4).
Qed.
