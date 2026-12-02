(* etna-rocq-rbt miscolor_join_1. S = delete(k, t); Sb = RE.rbt.gen.Sb_miscolor_join_1 (_join's red-red
   arm, when the inner join is red, colours the two new children black instead of red), Sf =
   RE.rbt.gen.Sf; valid x = isRBT t; P = DeleteValid (as in the Lean proof); b = Pred.member
   (below_root_hits || root_inner_hits).
   Argument (as in Lean, McJ1): off join_hits the buggy join is the correct one (join_eq), so off
   found_hits Sb = Sf (found_eq). On two consistent trees of equal black height the buggy join is
   consistent and one black level too tall when only its top call takes the mutated arm, and
   inconsistent when a nested call takes it (join_j1); along del's search path the inconsistency
   survives, and a too-tall red result makes balLeft/balRight inconsistent (del_found).
   Plain fix soundness is false: at the root key, with only the top join call hitting, Sb's result
   is a valid tree whose root's children are black where Sf's are red (collateral). So the claim is
   REFINED fix soundness with the Lean α = (in-order list, isRBT) of the Some output, and P factors
   through it (P_factors). The exact footprint is the Lean r = ¬found_hits.
   Fuel: bug soundness, refined fix soundness, fix correctness and the footprint's exact direction
   assume 2 * size t < fuel; footprint_sound needs neither validity nor a fuel bound. *)
From Coq Require Import List ZArith Lia Bool Arith.
Import ListNotations.
From QuickChick Require Import QuickChick.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_miscolor_join_1 SpecSb_miscolor_join_1.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.miscolor_join_1 Require Import Pred.
Module Sb := Sb_miscolor_join_1.
Module SpecSb := SpecSb_miscolor_join_1.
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

Lemma join_hits_E t2 : join_hits E t2 = false.
Proof. unfold join_hits. rewrite inner_hits_eq. reflexivity. Qed.
Lemma join_hits_E_r t1 : join_hits t1 E = false.
Proof. unfold join_hits. rewrite inner_hits_eq. destruct t1 as [|[] ? ? ? ?]; reflexivity. Qed.

(* ---- balLeft / balRight facts that need no colour invariant ---- *)
Lemma balLeft_TB l k0 v0 r1 rk rv r2 : exists o, Sf.balLeft l k0 v0 (T B r1 rk rv r2) = Some o /\
  is_red o = (is_red l || is_red r1 || is_red r2) /\
  (invh l -> invh r1 -> invh r2 -> bh r1 = bh r2 -> bh l = bh r1 -> invh o /\ bh o = S (bh l)) /\
  (is_red r1 = false -> invh r2 -> bh l = bh r2 -> ~ invh r1 \/ bh r1 <> bh r2 -> ~ invh o).
Proof.
  unfold Sf.balLeft, Sf.balance.
  destruct l as [|[] ? ? ? ?]; destruct r1 as [|[] ? ? ? ?]; destruct r2 as [|[] ? ? ? ?];
    eexists; (split; [reflexivity|]); simpl; (split; [reflexivity|]); intuition (try lia; try discriminate).
Qed.

Lemma balLeft_bad_l l k0 v0 r o : ~ invh l -> Sf.balLeft l k0 v0 r = Some o -> ~ invh o.
Proof.
  intros Hl H. unfold Sf.balLeft, Sf.redden, Sf.balance in H.
  des_all; simpl in *; try discriminate; injection H as <-; simpl in *; tauto.
Qed.

Lemma balRight_bad_r l k0 v0 r o : ~ invh r -> Sf.balRight l k0 v0 r = Some o -> ~ invh o.
Proof.
  intros Hr H. unfold Sf.balRight, Sf.redden, Sf.balance in H.
  des_all; simpl in *; try discriminate; injection H as <-; simpl in *; tauto.
Qed.

Lemma balLeft_red_tall l k0 v0 r o : RbtLib.is_red l -> bh l = bh r -> Sf.balLeft l k0 v0 r = Some o -> ~ invh o.
Proof.
  intros Rl Hb H. destruct l as [|[] l1 lk lv l2]; simpl in Rl; try tauto.
  unfold Sf.balLeft in H. injection H as <-. simpl in *. lia.
Qed.

Lemma balRight_red_tall l k0 v0 r o : RbtLib.is_red r -> bh l = bh r -> Sf.balRight l k0 v0 r = Some o -> ~ invh o.
Proof.
  intros Rr Hb H. destruct r as [|[] r1 rk rv r2]; simpl in Rr; try tauto.
  unfold Sf.balRight in H. destruct l as [|[] ? ? ? [|[] ? ? ? ?]]; injection H as <-; simpl in *; lia.
Qed.

Lemma balLeft_some l k0 v0 r : invh r -> invc r -> (1 <= bh r)%nat -> exists o, Sf.balLeft l k0 v0 r = Some o.
Proof.
  intros Hr Cr Hb. unfold Sf.balLeft, Sf.redden.
  destruct l as [|[] ? ? ? ?]; [| eexists; reflexivity |];
  destruct r as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; try lia; try tauto; eexists; reflexivity.
Qed.

Lemma balRight_some l k0 v0 r : invh l -> invc l -> (1 <= bh l)%nat -> exists o, Sf.balRight l k0 v0 r = Some o.
Proof.
  intros Hl Cl Hb. unfold Sf.balRight, Sf.redden.
  destruct r as [|[] ? ? ? ?];
  destruct l as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; try lia; try tauto; eexists; reflexivity.
Qed.

(* ---- The correct join's root colour is join_red (no invariant needed) ---- *)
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

(* ---- FIX: off join_hits the buggy join is the correct one; off found_hits Sb = Sf ---- *)
Lemma join_eq f : forall a b, join_hits a b = false -> Sb._join a b f = Sf._join a b f.
Proof.
  induction f as [|f IH]; intros a b Hh; [reflexivity|].
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2]; try reflexivity.
  all: unfold join_hits in Hh; rewrite inner_hits_eq in Hh; simpl in Hh; simpl.
  - apply orb_false_iff in Hh as [Ht Hi]. rewrite IH by exact Hi.
    destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj; [|reflexivity].
    rewrite <- (sf_join_red _ _ _ _ Hj) in Ht. destruct bc as [|[] ? ? ? ?]; try discriminate; reflexivity.
  - rewrite IH by exact Hh. reflexivity.
  - rewrite IH by exact Hh. reflexivity.
  - rewrite IH by exact Hh. destruct (Sf._join a2 b1 f) as [[|[] ? ? ? ?]|]; try reflexivity; apply sb_balLeft.
Qed.

Lemma found_eq x0 : forall f t0, found_hits x0 t0 = false -> Sb.del x0 t0 f = Sf.del x0 t0 f.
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
  - unfold Sb.join, Sf.join. rewrite join_eq by exact Hh. reflexivity.
Qed.

(* ---- BUG: the buggy join on two consistent trees of equal black height ---- *)
Ltac bhtac := simpl in *; intuition (try lia; try discriminate).

Lemma join_j1 f : forall a b, (Sf.size a + Sf.size b < f)%nat -> invh a -> invh b -> bh a = bh b ->
  exists j, Sb._join a b f = Some j /\ is_red j = join_red a b /\
    (join_hits a b = false -> invh j /\ bh j = bh a) /\
    (top_hits a b = true -> inner_hits a b = false -> invh j /\ bh j = S (bh a)) /\
    (inner_hits a b = true -> ~ invh j).
Proof.
  induction f as [|f IH]; intros a b Hf Ha Hb Hab; [lia|].
  destruct a as [|ca a1 ak av a2].
  { exists b. rewrite inner_hits_eq, join_hits_E. simpl in *. intuition (try discriminate; auto). }
  destruct b as [|cb b1 bk bv b2].
  { exists (T ca a1 ak av a2). rewrite inner_hits_eq, join_hits_E_r.
    destruct ca; simpl in *; intuition (try discriminate; auto). }
  simpl in Hf. unfold join_hits. rewrite inner_hits_eq.
  destruct ca, cb; simpl in Ha, Hb, Hab; cbn [Sb._join]; unfold join_hits; rewrite ?obind_eq.
  - (* R R: the mutated arm *)
    destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia)) as (bc & Hj & Jr & J3 & J4 & J5).
    rewrite Hj. unfold join_hits in J3.
    destruct (top_hits a2 b1), (inner_hits a2 b1); simpl in J3, J4, J5.
    all: specialize (J3 eq_refl) || specialize (J4 eq_refl eq_refl) || specialize (J5 eq_refl).
    all: cbn [top_hits join_red]; destruct bc as [|[] b' z vz c']; simpl in Jr; rewrite <- ?Jr.
    all: eexists; (split; [reflexivity|]); (split; [reflexivity|]); bhtac.
  - (* R B *)
    destruct (IH a2 (T B b1 bk bv b2) ltac:(simpl; lia) ltac:(tauto) ltac:(simpl; tauto) ltac:(simpl; lia))
      as (t' & Hj & Jr & J3 & J4 & J5).
    rewrite Hj. unfold join_hits in J3.
    destruct (top_hits a2 (T B b1 bk bv b2)), (inner_hits a2 (T B b1 bk bv b2)); simpl in J3, J4, J5.
    all: specialize (J3 eq_refl) || specialize (J4 eq_refl eq_refl) || specialize (J5 eq_refl).
    all: cbn [top_hits join_red].
    all: eexists; (split; [reflexivity|]); (split; [reflexivity|]); bhtac.
  - (* B R *)
    destruct (IH (T B a1 ak av a2) b1 ltac:(simpl; lia) ltac:(simpl; tauto) ltac:(tauto) ltac:(simpl; lia))
      as (t' & Hj & Jr & J3 & J4 & J5).
    rewrite Hj. unfold join_hits in J3.
    destruct (top_hits (T B a1 ak av a2) b1), (inner_hits (T B a1 ak av a2) b1); simpl in J3, J4, J5.
    all: specialize (J3 eq_refl) || specialize (J4 eq_refl eq_refl) || specialize (J5 eq_refl).
    all: cbn [top_hits join_red].
    all: eexists; (split; [reflexivity|]); (split; [reflexivity|]); bhtac.
  - (* B B *)
    destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia)) as (bc & Hj & Jr & J3 & J4 & J5).
    rewrite Hj. unfold join_hits in J3. cbn [top_hits join_red]. rewrite <- Jr.
    destruct (top_hits a2 b1), (inner_hits a2 b1); simpl in J3, J4, J5.
    all: specialize (J3 eq_refl) || specialize (J4 eq_refl eq_refl) || specialize (J5 eq_refl).
    all: destruct bc as [|[] b' z vz c'].
    all: try (eexists; (split; [reflexivity|]); (split; [reflexivity|]); bhtac; fail).
    all: match goal with |- context [Sb.balLeft _ _ _ (T B ?r1 _ _ _)] =>
           destruct (balLeft_TB a1 ak av r1 bk bv b2) as (o & Ho & Ro & Og & Ob);
           assert (Nbc : is_red r1 = false) by reflexivity end.
    all: rewrite sb_balLeft, Ho; exists o; split; [reflexivity|]; rewrite Ro, Nbc; split; [destruct (is_red a1), (is_red b2); reflexivity|].
    all: repeat split; intros; try discriminate.
    all: try (apply Ob; [exact Nbc|tauto|lia|]).
    all: try (simpl; destruct (Og ltac:(tauto) ltac:(tauto) ltac:(tauto) ltac:(lia) ltac:(lia)); lia || tauto).
    all: first [left; tauto | right; lia].
Qed.

(* ---- BUG: the buggy del on a hit ---- *)
Lemma del_found x0 : forall f t0, (2 * Sf.size t0 < f)%nat -> (Sf.size t0 < fuel)%nat -> invh t0 -> invc t0 ->
  found_hits x0 t0 = true ->
  exists o, Sb.del x0 t0 f = Some o /\
    ((below_root_hits x0 t0 || root_inner_hits x0 t0) = true -> ~ invh o) /\
    (~ invh o \/ (color_of t0 = B /\ is_red o = true /\ invh o /\ bh o = bh t0)).
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t0 Hf Hfu Ht Ct Hh.
  destruct f as [|f']; [lia|].
  destruct t0 as [|c a y vy b]; [discriminate|]. simpl in Hf, Hfu. destruct f' as [|f'']; [lia|].
  pose proof Ht as (Ha & Hb & Hab). pose proof Ct as (Ca & Cb & Cc).
  assert (Hfa : (2 * Sf.size a < f'')%nat) by lia. assert (Hfb : (2 * Sf.size b < f'')%nat) by lia.
  assert (Hua : (Sf.size a < fuel)%nat) by lia. assert (Hub : (Sf.size b < fuel)%nat) by lia.
  simpl in Hh. unfold below_root_hits, root_inner_hits.
  destruct (Z.ltb_spec x0 y); [|destruct (Z.ltb_spec y x0)].
  - (* left *)
    cut (exists o, Sb.delLeft x0 a y vy b (S f'') = Some o /\ ~ invh o).
    { intros (o & Ho & No). exists o. simpl Sb.del. zdec. rewrite ?obind_eq. simpl in Ho. rewrite Ho.
      split; [reflexivity|]. split; [intros _; exact No|left; exact No]. }
    simpl Sb.delLeft.
    destruct a as [|[] a1 ak av a2]; [discriminate| |]; rewrite ?obind_eq.
    + destruct (IH f'' ltac:(lia) _ Hfa Hua Ha Ca Hh) as (oa & Hd & _ & Ra).
      rewrite Hd. eexists; split; [reflexivity|]. simpl in Ra |- *. destruct Ra as [Ra|[Ra _]]; [tauto|discriminate].
    + destruct (IH f'' ltac:(lia) _ Hfa Hua Ha Ca Hh) as (oa & Hd & _ & Ra).
      rewrite Hd, ?obind_eq. simpl in Hab.
      destruct (balLeft_some oa y vy b Hb Cb ltac:(lia)) as (o & Ho). rewrite sb_balLeft, Ho.
      eexists; split; [reflexivity|]. destruct Ra as [Ra|(_ & Ra & Ia & Ba)].
      * exact (balLeft_bad_l _ _ _ _ _ Ra Ho).
      * apply isr in Ra. exact (balLeft_red_tall oa y vy b o Ra ltac:(simpl in *; lia) Ho).
  - (* right *)
    cut (exists o, Sb.delRight x0 a y vy b (S f'') = Some o /\ ~ invh o).
    { intros (o & Ho & No). exists o. simpl Sb.del. zdec. rewrite ?obind_eq. simpl in Ho. rewrite Ho.
      split; [reflexivity|]. split; [intros _; exact No|left; exact No]. }
    destruct b as [|[] b1 bk bv b2]; [discriminate| |].
    + destruct (IH f'' ltac:(lia) _ Hfb Hub Hb Cb Hh) as (ob & Hd & _ & Rb).
      exists (T R a y vy ob). split; [simpl; rewrite Hd; destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity|].
      simpl in Rb |- *. destruct Rb as [Rb|[Rb _]]; [tauto|discriminate].
    + destruct (IH f'' ltac:(lia) _ Hfb Hub Hb Cb Hh) as (ob & Hd & _ & Rb).
      destruct (balRight_some a y vy ob Ha Ca ltac:(simpl in Hab; lia)) as (o & Ho).
      exists o. split; [simpl; rewrite Hd; simpl; rewrite sb_balRight, Ho; destruct a as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity|].
      destruct Rb as [Rb|(_ & Rb & Ib & Bb)].
      * exact (balRight_bad_r _ _ _ _ _ Rb Ho).
      * apply isr in Rb. exact (balRight_red_tall a y vy ob o Rb ltac:(simpl in *; lia) Ho).
  - (* found *)
    assert (y = x0) by lia. subst y.
    simpl Sb.del. zdec. rewrite ?obind_eq. unfold Sb.join.
    destruct (join_j1 fuel a b ltac:(lia) Ha Hb Hab) as (j & Hj & Jr & _ & J4 & J5).
    rewrite Hj. exists j. split; [reflexivity|]. rewrite ?Z.eqb_refl. simpl.
    unfold join_hits in Hh. destruct (inner_hits a b) eqn:Hi.
    + split; [intros _; apply J5; reflexivity|left; apply J5; reflexivity].
    + rewrite orb_false_r in Hh. split; [discriminate|right].
      destruct (J4 Hh eq_refl) as [Ij Bj].
      destruct a as [|[] ? ? ? ?]; destruct b as [|[] ? ? ? ?]; try discriminate.
      destruct c; [simpl in Cc; destruct (Cc eq_refl) as [N _]; exfalso; apply N; exact I|].
      simpl in *. repeat split; auto.
Qed.

Lemma member_found x : member x = true -> found_hits x.(k) x.(t) = true.
Proof.
  destruct x as [k0 [|c a y vy b]]; unfold member, below_root_hits, root_inner_hits; simpl; [discriminate|].
  destruct (Z.ltb_spec k0 y), (Z.ltb_spec y k0), (Z.eqb_spec k0 y); try lia; simpl; rewrite ?orb_false_r; auto.
  intros Hi. unfold join_hits. rewrite Hi. apply orb_true_r.
Qed.

Lemma invh_blacken t0 : invh (Sf.blacken t0) <-> invh t0.
Proof. destruct t0; simpl; tauto. Qed.

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ DeleteValid fails on Sb. ---- *)
Theorem bug_soundness x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat ->
  SpecSb.prop_DeleteValid x.(t) x.(k) = Some false.
Proof.
  intros Hv Hm Hf. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (del_found x.(k) fuel x.(t) Hf ltac:(lia) Ht Ct (member_found x Hm)) as (o & Hd & Bo & _).
  unfold SpecSb.prop_DeleteValid, implies. rewrite impBO. change (SpecSb.isRBT x.(t)) with (SpecSf.isRBT x.(t)).
  rewrite Hv, sb_delete, Hd. f_equal. change SpecSb.isRBT with SpecSf.isRBT. apply isRBT_false.
  intros (_ & Hh & _). apply (proj1 (invh_blacken o)) in Hh. exact (Bo Hm Hh).
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> (2 * Sf.size x.(t) < fuel)%nat -> ~ P_sb x.
Proof. intros Hv Hm Hf HP. exact (HP (bug_soundness x Hv Hm Hf)). Qed.

(* ---- The root case: k is the root key, both children red, only the top join call hits ---- *)
Lemma root_case x : member x = false -> found_hits x.(k) x.(t) = true ->
  exists c a1 ak av a2 b1 bk bv b2 vy, x.(t) = T c (T R a1 ak av a2) x.(k) vy (T R b1 bk bv b2) /\
    join_red a2 b1 = true /\ join_hits a2 b1 = false.
Proof.
  destruct x as [k0 [|c a y vy b]]; unfold member, below_root_hits, root_inner_hits; simpl; [discriminate|].
  intros Hm Hh. destruct (Z.ltb_spec k0 y); [rewrite Hh in Hm; discriminate|].
  destruct (Z.ltb_spec y k0); [rewrite Hh in Hm; discriminate|]. assert (y = k0) by lia. subst y.
  rewrite Z.eqb_refl in Hm. simpl in Hm. unfold join_hits in Hh. rewrite Hm, orb_false_r in Hh.
  rewrite inner_hits_eq in Hm.
  destruct a as [|[] a1 ak av a2]; destruct b as [|[] b1 bk bv b2]; try discriminate.
  exists c, a1, ak, av, a2, b1, bk, bv, b2, vy. auto.
Qed.

Lemma fuel_S : (0 < fuel)%nat -> exists g, fuel = S g.
Proof. destruct fuel as [|g]; [lia|eauto]. Qed.

Lemma root_sf c a1 ak av a2 b1 bk bv b2 y vy g : fuel = S g ->
  Sf.delete y (T c (T R a1 ak av a2) y vy (T R b1 bk bv b2)) =
  match Sf._join a2 b1 g with
  | None => None
  | Some (T R b' z vz c') => Some (T B (T R a1 ak av b') z vz (T R c' bk bv b2))
  | Some bc => Some (T B a1 ak av (T R bc bk bv b2))
  end.
Proof.
  intros Hg. unfold Sf.delete. rewrite Hg. simpl Sf.del. zdec. unfold Sf.join. rewrite Hg. simpl.
  destruct (Sf._join a2 b1 g) as [[|[] ? ? ? ?]|]; reflexivity.
Qed.

Lemma root_sb c a1 ak av a2 b1 bk bv b2 y vy g : fuel = S g -> join_hits a2 b1 = false ->
  Sb.delete y (T c (T R a1 ak av a2) y vy (T R b1 bk bv b2)) =
  match Sf._join a2 b1 g with
  | None => None
  | Some (T R b' z vz c') => Some (T B (T B a1 ak av b') z vz (T B c' bk bv b2))
  | Some bc => Some (T B a1 ak av (T R bc bk bv b2))
  end.
Proof.
  intros Hg Hj. rewrite sb_delete. rewrite Hg. simpl Sb.del. zdec. unfold Sb.join. rewrite Hg. simpl.
  rewrite join_eq by exact Hj. destruct (Sf._join a2 b1 g) as [[|[] ? ? ? ?]|]; reflexivity.
Qed.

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

(* ---- EXACT FOOTPRINT, sound direction: r = ¬found_hits (the Lean r) ⇒ Sb = Sf. ---- *)
Definition r_fp (x : Input) : Prop := found_hits x.(k) x.(t) = false.

Theorem footprint_sound x : r_fp x -> Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t).
Proof. intros Hr. rewrite sb_delete. unfold Sf.delete. rewrite obind_eq, found_eq by exact Hr. reflexivity. Qed.

(* ---- FIX SOUNDNESS, refined: ¬b ⇒ α(Sb) = α(Sf). ---- *)
Theorem refined_fix_soundness x : valid x -> member x = false -> (2 * Sf.size x.(t) < fuel)%nat ->
  alpha (Sb.delete x.(k) x.(t)) = alpha (Sf.delete x.(k) x.(t)).
Proof.
  intros Hv Hm Hf. destruct (found_hits x.(k) x.(t)) eqn:Hh; [|rewrite footprint_sound by exact Hh; reflexivity].
  pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (delete_correct x.(k) x.(t) Bt Ht Ct Hf) as (t' & Hd & B' & H' & C' & _).
  destruct (root_case x Hm Hh) as (c & a1 & ak & av & a2 & b1 & bk & bv & b2 & vy & Et & _ & Jh).
  destruct (fuel_S ltac:(lia)) as [g Hg]. rewrite Et in *.
  rewrite (root_sb _ _ _ _ _ _ _ _ _ _ _ g Hg Jh). rewrite (root_sf _ _ _ _ _ _ _ _ _ _ _ g Hg) in Hd |- *.
  destruct (Sf._join a2 b1 g) as [[|[] b' z vz c']|]; [reflexivity| |reflexivity|reflexivity].
  injection Hd as <-. simpl. f_equal. f_equal.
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
    destruct (root_case x Hm Hr) as (c & a1 & ak & av & a2 & b1 & bk & bv & b2 & vy & Et & Jr & Jh).
    destruct (fuel_S ltac:(lia)) as [g Hg]. rewrite Et in *.
    rewrite (root_sb _ _ _ _ _ _ _ _ _ _ _ g Hg Jh), (root_sf _ _ _ _ _ _ _ _ _ _ _ g Hg) in Heq.
    rewrite (root_sf _ _ _ _ _ _ _ _ _ _ _ g Hg) in Hd.
    destruct (Sf._join a2 b1 g) as [bc|] eqn:Hj; [|discriminate].
    pose proof (sf_join_red _ _ _ _ Hj) as Rj. rewrite Jr in Rj.
    destruct bc as [|[] ? ? ? ?]; discriminate.
Qed.

Theorem footprint_iff x : valid x -> (2 * Sf.size x.(t) < fuel)%nat ->
  (Sb.delete x.(k) x.(t) = Sf.delete x.(k) x.(t) <-> r_fp x).
Proof.
  intros Hv Hf. split; [|apply footprint_sound].
  intros Heq. unfold r_fp. destruct (found_hits x.(k) x.(t)) eqn:Hh; [|reflexivity].
  exfalso. apply (footprint_exact x Hv Hf); [unfold r_fp; congruence|exact Heq].
Qed.

(* F ∖ b: the root case, where Sb's result differs from Sf's only in the colours of the root's
   two children (both valid, same in-order list). *)
Theorem collateral x : valid x -> (2 * Sf.size x.(t) < fuel)%nat ->
  (Sb.delete x.(k) x.(t) <> Sf.delete x.(k) x.(t) /\ member x = false) <->
  (member x = false /\ exists c a1 ak av a2 b1 bk bv b2 vy,
     x.(t) = T c (T R a1 ak av a2) x.(k) vy (T R b1 bk bv b2) /\ join_red a2 b1 = true /\ join_hits a2 b1 = false).
Proof.
  intros Hv Hf. rewrite footprint_iff by auto. unfold r_fp. split.
  - intros [Hr Hm]. split; [exact Hm|]. apply root_case; [exact Hm|]. apply not_false_is_true, Hr.
  - intros [Hm (c & a1 & ak & av & a2 & b1 & bk & bv & b2 & vy & Et & Jr & _)]. split; [|exact Hm].
    rewrite Et. simpl. rewrite Z.ltb_irrefl. unfold join_hits. simpl. rewrite Jr. discriminate.
Qed.
