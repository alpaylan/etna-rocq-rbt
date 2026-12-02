(* RBT, the correct code Sf: insert and delete preserve the BST model and the red-black
   invariants (Okasaki insert; Kahrs delete, following the invariant structure of Nipkow's
   "Functional Algorithms, Verified!" proof). FIX CORRECTNESS of every RBT mutant reduces to
   these lemmas. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From ExtLib Require Import Monad.
From ExtLib.Data.Monads Require Import OptionMonad.
Import MonadNotation.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf.
From RE.rbt Require Import RbtLib.

Local Open Scope Z_scope.

Lemma obind_eq {A B} (m : option A) (f : A -> option B) :
  (x <- m ;; f x) = match m with None => None | Some x => f x end.
Proof. destruct m; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* Spec.v's validity                                                          *)

Lemma cbh_iff t : SpecSf.consistentBlackHeight t = true <-> invh t.
Proof.
  unfold SpecSf.consistentBlackHeight.
  match goal with |- context [fst (?g t)] => set (go := g) end.
  assert (Hn : forall c l k v r, go (T c l k v r) =
            let (aB, aH) := go l in let (bB, bH) := go r in
            ((aB && bB) && (aH =? bH), aH + match c with B => 1 | R => 0 end)) by reflexivity.
  assert (H : forall t, snd (go t) = Z.of_nat (bh t) + 1 /\ (fst (go t) = true <-> invh t)).
  { induction t0 as [|c l [IHl1 IHl2] k v r [IHr1 IHr2]].
    - simpl. split; [reflexivity|tauto].
    - rewrite Hn. destruct (go l) as [aB aH], (go r) as [bB bH]. simpl in *.
      rewrite !andb_true_iff, IHl2, IHr2, Z.eqb_eq, IHl1, IHr1. split.
      + destruct c; simpl; lia.
      + simpl. split; [intros [[? ?] ?]; repeat split; auto; lia|intros (? & ? & ?); repeat split; auto; lia]. }
  apply H.
Qed.

Lemma isRBT_iff t : SpecSf.isRBT t = true <-> Bst t /\ invh t /\ invc t.
Proof.
  unfold SpecSf.isRBT. rewrite !andb_true_iff, isBST_Bst, cbh_iff, noRedRed_iff. tauto.
Qed.

Lemma isRBT_false t : SpecSf.isRBT t = false <-> ~ (Bst t /\ invh t /\ invc t).
Proof. rewrite <- isRBT_iff. destruct (SpecSf.isRBT t); intuition congruence. Qed.

(* ------------------------------------------------------------------------- *)
(* blacken, balance                                                           *)

Lemma blacken_toList t : toList (Sf.blacken t) = toList t.
Proof. destruct t; reflexivity. Qed.

Lemma blacken_find k t : Sf.find k (Sf.blacken t) = Sf.find k t.
Proof. destruct t; reflexivity. Qed.

Lemma blacken_invh t : invh t -> invh (Sf.blacken t).
Proof. destruct t; simpl; tauto. Qed.

Lemma blacken_invc t : invc2 t -> invc (Sf.blacken t).
Proof. destruct t; simpl; [tauto|]. intros [? ?]. repeat split; auto; discriminate. Qed.

Ltac des_trees :=
  repeat match goal with
  | |- context [match ?t with E => _ | T _ _ _ _ _ => _ end] =>
      let c := fresh "c" in destruct t as [|c ? ? ? ?]; try destruct c
  end.

Ltac des_all :=
  repeat match goal with
  | |- context [match ?t with E => _ | T _ _ _ _ _ => _ end] =>
      let c := fresh "c" in destruct t as [|c ? ? ? ?]; try destruct c
  | H : context [match ?t with E => _ | T _ _ _ _ _ => _ end] |- _ =>
      let c := fresh "c" in destruct t as [|c ? ? ? ?]; try destruct c
  end.

Lemma balance_toList c l k v r : toList (Sf.balance c l k v r) = toList l ++ (k, v) :: toList r.
Proof.
  destruct c; [reflexivity|]. unfold Sf.balance. des_trees; simpl;
    repeat (rewrite <- app_assoc; simpl); reflexivity.
Qed.

Lemma balance_same c l k v r : toList (Sf.balance c l k v r) = toList (T c l k v r).
Proof. rewrite balance_toList. reflexivity. Qed.

Lemma balance_invh c l k v r : invh l -> invh r -> bh l = bh r ->
  invh (Sf.balance c l k v r) /\ bh (Sf.balance c l k v r) = bh (T c l k v r).
Proof.
  destruct c; [simpl; tauto|]. unfold Sf.balance. intros Hl Hr Hb.
  des_trees; simpl in *; intuition lia.
Qed.

Lemma balance_invc_l l k v r : invc2 l -> invc r -> invc (Sf.balance B l k v r).
Proof.
  unfold Sf.balance. intros Hl Hr. des_trees; simpl in *; intuition (try discriminate).
Qed.

Lemma balance_invc_r l k v r : invc l -> invc2 r -> invc (Sf.balance B l k v r).
Proof.
  unfold Sf.balance. intros Hl Hr. des_trees; simpl in *; intuition (try discriminate).
Qed.

(* ------------------------------------------------------------------------- *)
(* insert = blacken ∘ ins                                                      *)

Fixpoint ins (x vx : Z) (s : Tree) : Tree :=
  match s with
  | E => T R E x vx E
  | T rb a y vy b =>
      if x <?? y then Sf.balance rb (ins x vx a) y vy b
      else if y <?? x then Sf.balance rb a y vy (ins x vx b)
      else T rb a y vx b
  end.

Lemma insert_ins k v t : Sf.insert k v t = Sf.blacken (ins k v t).
Proof. destruct k; reflexivity. Qed.

Lemma ins_ForallT P k v t : P k -> ForallT P t -> ForallT P (ins k v t).
Proof.
  induction t as [|c l IHl k' v' r IHr]; simpl; [tauto|]. intros Hk (H1 & H2 & H3).
  destruct (k <?? k'); [|destruct (k' <?? k)]; try (simpl; tauto);
    rewrite (same_toList_ForallT _ _ _ (balance_same _ _ _ _ _)); simpl; tauto.
Qed.

Lemma balance_Bst c l k v r : Bst (T c l k v r) -> Bst (Sf.balance c l k v r).
Proof. intros H. apply (same_toList_Bst (T c l k v r)); [symmetry; apply balance_same|exact H]. Qed.

Lemma balance_find c l k v r k2 : Bst (T c l k v r) -> Sf.find k2 (Sf.balance c l k v r) = Sf.find k2 (T c l k v r).
Proof. intros H. symmetry. apply same_toList_find; [exact H|symmetry; apply balance_same]. Qed.

Lemma ins_Bst k v t : Bst t -> Bst (ins k v t).
Proof.
  induction t as [|c l IHl k' v' r IHr]; simpl; [tauto|]. intros (Hl & Hr & Bl & Br).
  destruct (k <?? k'); [|destruct (k' <?? k)].
  - apply balance_Bst. simpl. repeat split; auto. apply ins_ForallT; auto.
  - apply balance_Bst. simpl. repeat split; auto. apply ins_ForallT; auto.
  - simpl. tauto.
Qed.

Lemma ins_find k v k2 t : Bst t -> Sf.find k2 (ins k v t) = if k =? k2 then Some v else Sf.find k2 t.
Proof.
  induction t as [|c l IHl k' v' r IHr]; intros Bt.
  - simpl. destruct (k2 <?? k), (k <?? k2), (Z.eqb_spec k k2); auto; lia.
  - pose proof Bt as (Hl & Hr & Bl & Br). simpl ins.
    destruct (k <?? k') as [Hlt|Hge]; [|destruct (k' <?? k) as [Hlt'|Hge']].
    + rewrite balance_find by (simpl; repeat split; auto using ins_Bst; apply ins_ForallT; auto).
      simpl. destruct (Z.eqb_spec k k2) as [<-|Hne].
      * rewrite ltdec_l by lia. rewrite IHl by auto. rewrite ?Z.eqb_refl. reflexivity.
      * destruct (k2 <?? k'); [|reflexivity]. rewrite IHl by auto. destruct (Z.eqb_spec k k2); [lia|reflexivity].
    + rewrite balance_find by (simpl; repeat split; auto using ins_Bst; apply ins_ForallT; auto).
      simpl. destruct (Z.eqb_spec k k2) as [<-|Hne].
      * rewrite ltdec_r, ltdec_l by lia. rewrite IHr by auto. rewrite ?Z.eqb_refl. reflexivity.
      * destruct (k2 <?? k'); [reflexivity|]. destruct (k' <?? k2); [|reflexivity].
        rewrite IHr by auto. destruct (Z.eqb_spec k k2); [lia|reflexivity].
    + assert (k = k') by lia. subst. simpl. destruct (Z.eqb_spec k' k2) as [<-|Hn].
      * rewrite ltdec_r, ltdec_r by lia. reflexivity.
      * destruct (k2 <?? k'); [reflexivity|]. destruct (k' <?? k2); [reflexivity|lia].
Qed.

Lemma ins_toList k v t : Bst t -> toList (ins k v t) = L_insert (k, v) (deleteKey k (toList t)).
Proof.
  intros Bt. apply Srt_ext.
  - apply toList_Srt, ins_Bst, Bt.
  - apply L_insert_Srt, deleteKey_Srt, toList_Srt, Bt.
  - intros k0. rewrite L_insert_lk, deleteKey_lk. rewrite <- !find_lookup by (auto using ins_Bst).
    rewrite ins_find by auto. destruct (k =? k0); reflexivity.
Qed.

Lemma ins_invh k v t : invh t -> invh (ins k v t) /\ bh (ins k v t) = bh t.
Proof.
  induction t as [|c l IHl k' v' r IHr]; simpl; [tauto|]. intros (Hl & Hr & Hb).
  destruct (k <?? k'); [|destruct (k' <?? k)].
  - destruct (IHl Hl) as [H1 H2]. destruct (balance_invh c (ins k v l) k' v' r H1 Hr ltac:(lia)) as [H3 H4].
    split; auto. rewrite H4. simpl. lia.
  - destruct (IHr Hr) as [H1 H2]. destruct (balance_invh c l k' v' (ins k v r) Hl H1 ltac:(lia)) as [H3 H4].
    split; auto.
  - simpl. tauto.
Qed.

Lemma ins_invc k v t : invc t -> invc2 (ins k v t) /\ (color_of t = B -> invc (ins k v t)).
Proof.
  induction t as [|c l IHl k' v' r IHr]; simpl.
  - intros _. split; [tauto|]. intros _. repeat split; auto.
  - intros (Hl & Hr & Hc). destruct (IHl Hl) as [L2 L1]. destruct (IHr Hr) as [R2 R1].
    destruct c.
    + destruct (Hc eq_refl) as [Nl Nr].
      assert (Cl : color_of l = B) by (destruct l as [|[] ? ? ? ?]; simpl in *; tauto).
      assert (Cr : color_of r = B) by (destruct r as [|[] ? ? ? ?]; simpl in *; tauto).
      destruct (k <?? k'); [|destruct (k' <?? k)]; simpl.
      * split; [split; auto|discriminate].
      * split; [split; auto|discriminate].
      * split; [split; auto|discriminate].
    + destruct (k <?? k'); [|destruct (k' <?? k)].
      * assert (invc (Sf.balance B (ins k v l) k' v' r)) by (apply balance_invc_l; auto).
        split; [apply invc_invc2; auto|auto].
      * assert (invc (Sf.balance B l k' v' (ins k v r))) by (apply balance_invc_r; auto).
        split; [apply invc_invc2; auto|auto].
      * simpl. split; [tauto|]. intros _. repeat split; auto; discriminate.
Qed.

Theorem insert_valid k v t : Bst t -> invh t -> invc t ->
  Bst (Sf.insert k v t) /\ invh (Sf.insert k v t) /\ invc (Sf.insert k v t).
Proof.
  intros Bt Ht Ct. rewrite insert_ins. repeat split.
  - rewrite (same_toList_Bst _ (ins k v t)); [apply ins_Bst; auto|apply blacken_toList].
  - apply blacken_invh, ins_invh, Ht.
  - apply blacken_invc, ins_invc, Ct.
Qed.

Theorem insert_find k v k2 t : Bst t ->
  Sf.find k2 (Sf.insert k v t) = if k =? k2 then Some v else Sf.find k2 t.
Proof. intros. rewrite insert_ins, blacken_find. apply ins_find; auto. Qed.

Theorem insert_toList k v t : Bst t ->
  toList (Sf.insert k v t) = L_insert (k, v) (deleteKey k (toList t)).
Proof. intros. rewrite insert_ins, blacken_toList. apply ins_toList; auto. Qed.

(* ------------------------------------------------------------------------- *)
(* Delete: the in-order model                                                 *)

Arguments Sf.balance : simpl never.

Lemma app_norm (a b c : list (Z * Z)) : (a ++ b) ++ c = a ++ b ++ c.
Proof. symmetry; apply app_assoc. Qed.

Lemma balLeft_toList l k v r t' : Sf.balLeft l k v r = Some t' -> toList t' = toList l ++ (k, v) :: toList r.
Proof.
  unfold Sf.balLeft, Sf.redden. intros H.
  destruct l as [|[] l1 lk lv l2]; destruct r as [|[] [|[] ? ? ? ?] rk rv [|[] ? ? ? ?]];
    simpl in H; try discriminate; injection H as <-;
    rewrite ?balance_toList; simpl; rewrite ?balance_toList; simpl; repeat (rewrite app_norm; simpl); reflexivity.
Qed.

Lemma balRight_toList l k v r t' : Sf.balRight l k v r = Some t' -> toList t' = toList l ++ (k, v) :: toList r.
Proof.
  unfold Sf.balRight, Sf.redden. intros H.
  destruct r as [|[] r1 rk rv r2]; destruct l as [|[] [|[] ? ? ? ?] lk lv [|[] ? ? ? ?]];
    simpl in H; try discriminate; injection H as <-;
    rewrite ?balance_toList; simpl; rewrite ?balance_toList; simpl; repeat (rewrite app_norm; simpl); reflexivity.
Qed.

Ltac lnorm := simpl; repeat (rewrite app_norm; simpl).

Lemma join_toList f : forall a b t', Sf._join a b f = Some t' -> toList t' = toList a ++ toList b.
Proof.
  induction f as [|f IH]; intros a b t' H; [discriminate|].
  destruct a as [|ca a1 ak av a2]; [simpl in H; injection H as <-; reflexivity|].
  destruct b as [|cb b1 bk bv b2]; [destruct ca; simpl in H; injection H as <-; rewrite app_nil_r; reflexivity|].
  destruct ca, cb; simpl in H.
  - destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj; [|discriminate].
    apply IH in Hj.
    assert (G : toList (T R a1 ak av a2) ++ toList (T R b1 bk bv b2) =
                toList a1 ++ (ak, av) :: toList bc ++ (bk, bv) :: toList b2)
      by (rewrite Hj; lnorm; reflexivity).
    rewrite G. destruct bc as [|[] b' z vz c']; simpl in H; injection H as <-; lnorm; reflexivity.
  - try rewrite obind_eq in H. destruct (Sf._join a2 (T B b1 bk bv b2) f) as [t''|] eqn:Hj; [|discriminate].
    injection H as <-. apply IH in Hj. simpl. rewrite Hj. lnorm. reflexivity.
  - destruct (Sf._join (T B a1 ak av a2) b1 f) as [t''|] eqn:Hj; [|discriminate].
    injection H as <-. apply IH in Hj. simpl. rewrite Hj. lnorm. reflexivity.
  - destruct (Sf._join a2 b1 f) as [bc|] eqn:Hj; [|discriminate].
    apply IH in Hj.
    assert (G : toList (T B a1 ak av a2) ++ toList (T B b1 bk bv b2) =
                toList a1 ++ (ak, av) :: toList bc ++ (bk, bv) :: toList b2)
      by (rewrite Hj; lnorm; reflexivity).
    rewrite G. destruct bc as [|[] b' z vz c']; simpl in H;
      try (apply balLeft_toList in H; rewrite H; lnorm; reflexivity).
    injection H as <-. lnorm. reflexivity.
Qed.

Lemma deleteKey_app k a b : deleteKey k (a ++ b) = deleteKey k a ++ deleteKey k b.
Proof. apply filter_app. Qed.

Lemma deleteKey_node x c a y vy b : Bst (T c a y vy b) ->
  deleteKey x (toList (T c a y vy b)) =
  if x <?? y then deleteKey x (toList a) ++ (y, vy) :: toList b
  else if y <?? x then toList a ++ (y, vy) :: deleteKey x (toList b)
  else toList a ++ toList b.
Proof.
  intros (Ha & Hb & _ & _). simpl. rewrite deleteKey_app. unfold deleteKey at 2. simpl.
  fold (deleteKey x (toList b)).
  assert (Ia : forall p, In p (toList a) -> fst p < y) by (intros p Hp; apply (ForallT_toList _ _ _ Ha Hp)).
  assert (Ib : forall p, In p (toList b) -> y < fst p) by (intros p Hp; apply (ForallT_toList _ _ _ Hb Hp)).
  destruct (x <?? y).
  - destruct (Z.eqb_spec y x); [lia|]. simpl. rewrite (deleteKey_id x (toList b)); [reflexivity|].
    intros p Hp. specialize (Ib p Hp). lia.
  - destruct (y <?? x).
    + destruct (Z.eqb_spec y x); [lia|]. simpl. rewrite (deleteKey_id x (toList a)); [reflexivity|].
      intros p Hp. specialize (Ia p Hp). lia.
    + assert (y = x) by lia. subst. rewrite Z.eqb_refl. simpl.
      rewrite !deleteKey_id; [reflexivity| |]; intros p Hp; [specialize (Ib p Hp)|specialize (Ia p Hp)]; lia.
Qed.

Lemma del_toList x f :
  (forall t t', Bst t -> Sf.del x t f = Some t' -> toList t' = deleteKey x (toList t)) /\
  (forall dl dy dvy dr t', Bst dl -> Sf.delLeft x dl dy dvy dr f = Some t' ->
     toList t' = deleteKey x (toList dl) ++ (dy, dvy) :: toList dr) /\
  (forall dl dy dvy dr t', Bst dr -> Sf.delRight x dl dy dvy dr f = Some t' ->
     toList t' = toList dl ++ (dy, dvy) :: deleteKey x (toList dr)).
Proof.
  induction f as [|f [IHD [IHL IHR]]]; [repeat split; intros; discriminate|].
  repeat split.
  - intros t t' Bt H. destruct t as [|c a y vy b]; [injection H as <-; reflexivity|].
    rewrite (deleteKey_node x c a y vy b Bt). pose proof Bt as (_ & _ & Ba & Bb).
    simpl in H. destruct (x <?? y); [|destruct (y <?? x)]; rewrite ?obind_eq in H.
    + destruct (Sf.delLeft x a y vy b f) eqn:Hd; [|discriminate]. injection H as <-. eapply IHL; eauto.
    + destruct (Sf.delRight x a y vy b f) eqn:Hd; [|discriminate]. injection H as <-. eapply IHR; eauto.
    + destruct (Sf.join a b) eqn:Hj; [|discriminate]. injection H as <-. eapply join_toList; eauto.
  - intros dl dy dvy dr t' Bdl H. simpl in H.
    destruct dl as [|[] al ax avx ar]; rewrite ?obind_eq in H.
    + destruct (Sf.del x E f) eqn:Hd; [|discriminate]. injection H as <-.
      simpl. rewrite (IHD _ _ Bdl Hd). reflexivity.
    + destruct (Sf.del x (T R al ax avx ar) f) eqn:Hd; [|discriminate]. injection H as <-.
      simpl. rewrite (IHD _ _ Bdl Hd). reflexivity.
    + destruct (Sf.del x (T B al ax avx ar) f) eqn:Hd; [|discriminate]. rewrite ?obind_eq in H.
      destruct (Sf.balLeft t dy dvy dr) eqn:Hb; [|discriminate]. injection H as <-.
      rewrite (balLeft_toList _ _ _ _ _ Hb), (IHD _ _ Bdl Hd). reflexivity.
  - intros dl dy dvy dr t' Bdr H. simpl in H.
    destruct dr as [|[] bl bx bvx br]; rewrite ?obind_eq in H.
    + destruct (Sf.del x E f) eqn:Hd; [|discriminate]. injection H as <-.
      simpl. rewrite (IHD _ _ Bdr Hd). reflexivity.
    + destruct (Sf.del x (T R bl bx bvx br) f) eqn:Hd; [|discriminate]. injection H as <-.
      simpl. rewrite (IHD _ _ Bdr Hd). reflexivity.
    + destruct (Sf.del x (T B bl bx bvx br) f) eqn:Hd; [|discriminate]. rewrite ?obind_eq in H.
      destruct (Sf.balRight dl dy dvy t) eqn:Hb; [|discriminate]. injection H as <-.
      rewrite (balRight_toList _ _ _ _ _ Hb), (IHD _ _ Bdr Hd). reflexivity.
Qed.




(* ------------------------------------------------------------------------- *)
(* Delete: colour and black-height invariants, and that the result is Some    *)

Lemma nr_invc t : ~ is_red t -> invc2 t -> invc t.
Proof. destruct t as [|[] ? ? ? ?]; simpl; intuition discriminate. Qed.

Lemma color_B_not_red t : color_of t = B -> ~ is_red t.
Proof. destruct t as [|[] ? ? ? ?]; simpl; congruence. Qed.
Lemma balLeft_inv l k v r : invh l -> invh r -> (bh l + 1 = bh r)%nat -> invc2 l -> invc r ->
  exists t', Sf.balLeft l k v r = Some t' /\ invh t' /\ bh t' = bh r /\ invc2 t' /\
             (color_of r = B -> invc t').
Proof.
  intros Hl Hr Hb Cl Cr.
  assert (Hnr : forall P, (~ is_red l -> P) -> (is_red l -> P) -> P).
  { intros P H1 H2. destruct l as [|[] ? ? ? ?]; simpl in *; auto. }
  destruct l as [|cl l1 lk lv l2] eqn:El; [|destruct cl].
  2: { exists (T R (T B l1 lk lv l2) k v r). split; [reflexivity|].
       simpl in Hl, Hb, Cl. simpl. intuition (try lia; try discriminate).
       apply (color_B_not_red r); auto. }
  all: rewrite <- El in *.
  all: assert (Ll : invc l) by (apply nr_invc; [subst; simpl; auto|auto]).
  all: destruct r as [|cr r1 rk rv r2]; [simpl in Hb; lia|]; destruct cr.
  all: try (destruct (balance_invh B l k v (T R r1 rk rv r2) Hl ltac:(simpl in *; tauto) ltac:(simpl in *; lia)) as [BI BB];
            pose proof (balance_invc_r l k v (T R r1 rk rv r2) Ll ltac:(simpl in *; tauto)) as BC;
            exists (Sf.balance B l k v (T R r1 rk rv r2)); split; [subst; reflexivity|];
            rewrite BB; simpl in *; repeat split; auto using invc_invc2; lia).
  all: destruct r1 as [|c1 a ya va b']; [simpl in Hr, Hb; lia|]; destruct c1; [simpl in Cr; tauto|].
  all: destruct r2 as [|c2 c21 zc vc c22]; [simpl in Hr, Hb; lia|]; destruct c2; [simpl in Cr; tauto|].
  all: simpl in Hr, Cr, Hb.
  all: destruct (balance_invh B b' rk rv (T R c21 zc vc c22)) as [BI BB]; [tauto|simpl; tauto|simpl; lia|].
  all: pose proof (balance_invc_r b' rk rv (T R c21 zc vc c22) ltac:(tauto) ltac:(simpl; tauto)) as BC.
  all: exists (T R (T B l k v a) ya va (Sf.balance B b' rk rv (T R c21 zc vc c22))); split; [subst; reflexivity|].
  all: simpl; rewrite BB; simpl; repeat split; try tauto; try lia; try discriminate.
Qed.

Lemma balRight_inv l k v r : invh l -> invh r -> (bh l = bh r + 1)%nat -> invc l -> invc2 r ->
  exists t', Sf.balRight l k v r = Some t' /\ invh t' /\ bh t' = bh l /\ invc2 t' /\
             (color_of l = B -> invc t').
Proof.
  intros Hl Hr Hb Cl Cr.
  destruct r as [|cr r1 rk rv r2] eqn:Er; [|destruct cr].
  2: { exists (T R l k v (T B r1 rk rv r2)). split; [destruct l as [|[] ? ? ? [|[] ? ? ? ?]]; reflexivity|].
       simpl in Hr, Hb, Cr. simpl. intuition (try lia; try discriminate).
       apply (color_B_not_red l); auto. }
  all: rewrite <- Er in *.
  all: assert (Lr : invc r) by (apply nr_invc; [subst; simpl; auto|auto]).
  all: destruct l as [|cl l1 lk lv l2]; [simpl in Hb; lia|]; destruct cl.
  2, 4: destruct (balance_invh B (T R l1 lk lv l2) k v r ltac:(simpl in *; tauto) Hr ltac:(simpl in *; lia)) as [BI BB];
        pose proof (balance_invc_l (T R l1 lk lv l2) k v r ltac:(simpl in *; tauto) Lr) as BC;
        exists (Sf.balance B (T R l1 lk lv l2) k v r); split; [subst; reflexivity|];
        rewrite BB; simpl in *; repeat split; auto using invc_invc2; lia.
  all: destruct l2 as [|c2 b1 by' bv b2]; [simpl in Hl, Hb; lia|]; destruct c2; [simpl in Cl; tauto|].
  all: destruct l1 as [|c1 a1 ax av a2]; [simpl in Hl, Hb; lia|]; destruct c1; [simpl in Cl; tauto|].
  all: simpl in Hl, Cl, Hb.
  all: destruct (balance_invh B (T R a1 ax av a2) lk lv b1) as [BI BB]; [simpl; tauto|tauto|simpl; lia|].
  all: pose proof (balance_invc_l (T R a1 ax av a2) lk lv b1 ltac:(simpl; tauto) ltac:(tauto)) as BC.
  all: exists (T R (Sf.balance B (T R a1 ax av a2) lk lv b1) by' bv (T B b2 k v r)); split; [subst; reflexivity|].
  all: simpl; rewrite BB; simpl; repeat split; try tauto; try lia; try discriminate.
Qed.

Lemma join_inv f : forall a b, (Sf.size a + Sf.size b < f)%nat -> invh a -> invh b -> bh a = bh b ->
  invc a -> invc b ->
  exists t', Sf._join a b f = Some t' /\ invh t' /\ bh t' = bh a /\ invc2 t' /\
             (color_of a = B -> color_of b = B -> invc t').
Proof.
  induction f as [|f IH]; intros a b Hf Ha Hb Hab Ca Cb; [lia|].
  destruct a as [|ca a1 ak av a2].
  { exists b. split; [reflexivity|]. exact (conj Hb (conj (eq_sym Hab) (conj (invc_invc2 _ Cb) (fun _ _ => Cb)))). }
  destruct b as [|cb b1 bk bv b2].
  { exists (T ca a1 ak av a2). split; [destruct ca; reflexivity|]. exact (conj Ha (conj eq_refl (conj (invc_invc2 _ Ca) (fun _ _ => Ca)))). }
  simpl in Hf.
  destruct ca, cb.
  - (* R R *)
    simpl in Ha, Hb, Hab, Ca, Cb.
    destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia) ltac:(tauto) ltac:(tauto))
      as (bc & Hj & BI & BB & BC2 & BC).
    assert (Ibc : invc bc).
    { apply BC; [destruct a2 as [|[] ? ? ? ?]|destruct b1 as [|[] ? ? ? ?]]; simpl in *; tauto. }
    destruct bc as [|[] b' z vz c'] eqn:Ebc.
    + exists (T R a1 ak av (T R E bk bv b2)). split; [simpl; rewrite Hj; reflexivity|].
      simpl in *. intuition (try lia; try discriminate).
    + exists (T R (T R a1 ak av b') z vz (T R c' bk bv b2)). split; [simpl; rewrite Hj; reflexivity|].
      simpl in *. intuition (try lia; try discriminate).
    + exists (T R a1 ak av (T R (T B b' z vz c') bk bv b2)). split; [simpl; rewrite Hj; reflexivity|].
      simpl in *. intuition (try lia; try discriminate).
  - (* R B *)
    simpl in Ha, Hb, Hab, Ca, Cb.
    destruct (IH a2 (T B b1 bk bv b2) ltac:(simpl; lia) ltac:(tauto) ltac:(simpl; tauto) ltac:(simpl; lia)
                 ltac:(tauto) ltac:(simpl; intuition discriminate)) as (t'' & Hj & BI & BB & BC2 & BC).
    assert (It : invc t'') by (apply BC; [destruct a2 as [|[] ? ? ? ?]; simpl in *; tauto|reflexivity]).
    exists (T R a1 ak av t''). split; [simpl; rewrite Hj; reflexivity|].
    simpl in *. intuition (try lia; try discriminate).
    all: first [destruct a1 as [|[] ? ? ? ?]; simpl in *; tauto | destruct t'' as [|[] ? ? ? ?]; simpl in *; tauto].
  - (* B R *)
    simpl in Ha, Hb, Hab, Ca, Cb.
    destruct (IH (T B a1 ak av a2) b1 ltac:(simpl; lia) ltac:(simpl; tauto) ltac:(tauto) ltac:(simpl; lia)
                 ltac:(simpl; intuition discriminate) ltac:(tauto)) as (t'' & Hj & BI & BB & BC2 & BC).
    assert (It : invc t'') by (apply BC; [reflexivity|destruct b1 as [|[] ? ? ? ?]; simpl in *; tauto]).
    exists (T R t'' bk bv b2). split; [simpl; rewrite Hj; reflexivity|].
    simpl in *. intuition (try lia; try discriminate).
    all: first [destruct t'' as [|[] ? ? ? ?]; simpl in *; tauto | destruct b2 as [|[] ? ? ? ?]; simpl in *; tauto].
  - (* B B *)
    simpl in Ha, Hb, Hab, Ca, Cb.
    destruct (IH a2 b1 ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(lia) ltac:(tauto) ltac:(tauto))
      as (bc & Hj & BI & BB & BC2 & BC).
    destruct bc as [|cbc b' z vz c'] eqn:Ebc; [|destruct cbc].
    2: { exists (T R (T B a1 ak av b') z vz (T B c' bk bv b2)). split; [simpl; rewrite Hj; reflexivity|].
         simpl in *. intuition (try lia; try discriminate). }
    all: rewrite <- Ebc in *.
    all: assert (Ibc : invc bc) by (apply nr_invc; [subst; simpl; auto|exact BC2]).
    all: destruct (balLeft_inv a1 ak av (T B bc bk bv b2)) as (t' & Hb' & TI & TB & TC2 & TC);
         [tauto|simpl; repeat split; tauto || lia|simpl; lia|apply invc_invc2; tauto|simpl; intuition discriminate|].
    all: exists t'; split; [simpl; rewrite Hj; subst; exact Hb'|].
    all: refine (conj TI (conj _ (conj TC2 (fun _ _ => TC eq_refl)))); simpl in TB |- *; lia.
Qed.

Arguments Sf.balLeft : simpl never.
Arguments Sf.balRight : simpl never.
Arguments Sf.join : simpl never.

Lemma del_E x f : (0 < f)%nat -> Sf.del x E f = Some E.
Proof. destruct f; [lia|reflexivity]. Qed.

Lemma del_inv x : forall f t, (2 * Sf.size t < f)%nat -> (Sf.size t < fuel)%nat -> invh t -> invc t ->
  exists t', Sf.del x t f = Some t' /\ invh t' /\
    (color_of t = R -> bh t' = bh t /\ invc t') /\
    (color_of t = B -> bh t' = Nat.pred (bh t) /\ invc2 t').
Proof.
  intros f. induction f as [f IH] using (well_founded_induction lt_wf). intros t Hf Hfu Ht Ct.
  destruct f as [|f']; [lia|].
  destruct t as [|c a y vy b].
  { exists E. split; [reflexivity|]. simpl. intuition discriminate. }
  simpl in Hf, Hfu. destruct f' as [|f'']; [lia|].
  pose proof Ht as (Ha & Hb & Hab). pose proof Ct as (Ca & Cb & Cc).
  assert (Hcr : c = R -> ~ is_red a /\ ~ is_red b) by exact Cc.
  simpl Sf.del.
  destruct (x <?? y) as [Hlt|Hge]; [|destruct (y <?? x) as [Hlt'|Hge']].
  - (* left *)
    destruct a as [|ca a1 ak av a2]; [|destruct ca].
    + rewrite del_E by lia. simpl.
      exists (T R E y vy b). split; [reflexivity|]. simpl in *.
      destruct c; repeat split; intuition (try lia; try discriminate).
      all: try (destruct b as [|[] ? ? ? ?]; simpl in *; tauto).
    + destruct (IH f'' ltac:(lia) (T R a1 ak av a2) ltac:(simpl in *; lia) ltac:(simpl in *; lia) Ha Ca)
        as (a' & Hd & AI & AR & _).
      destruct (AR eq_refl) as [AB AC].
      rewrite Hd. simpl. exists (T R a' y vy b). split; [reflexivity|].
      destruct c; [exfalso; destruct (Hcr eq_refl) as [N _]; apply N; exact I|].
      simpl in *. intuition (try lia; try discriminate).
    + destruct (IH f'' ltac:(lia) (T B a1 ak av a2) ltac:(simpl in *; lia) ltac:(simpl in *; lia) Ha Ca)
        as (a' & Hd & AI & _ & AB).
      destruct (AB eq_refl) as [ABh AC].
      assert (Hpos : (bh (T B a1 ak av a2) >= 1)%nat) by (simpl; lia).
      destruct (balLeft_inv a' y vy b AI Hb ltac:(lia) AC Cb) as (t'' & Hbl & TI & TB & TC2 & TC).
      rewrite Hd. simpl. rewrite Hbl. exists t''. split; [reflexivity|]. split; [exact TI|].
      destruct c; split; intros Hc; try discriminate.
      * destruct (Hcr eq_refl) as [_ Nb]. split; [simpl in *; lia|].
        apply TC. destruct b as [|[] ? ? ? ?]; simpl in *; tauto.
      * split; [simpl in *; lia|exact TC2].
  - (* right *)
    destruct b as [|cb b1 bk bv b2]; [|destruct cb].
    + rewrite del_E by lia. simpl.
      exists (T R a y vy E). split; [destruct a as [|[] ? ? ? ?]; reflexivity|]. simpl in *.
      destruct c; repeat split; intuition (try lia; try discriminate).
      all: try (destruct a as [|[] ? ? ? ?]; simpl in *; tauto).
    + destruct (IH f'' ltac:(lia) (T R b1 bk bv b2) ltac:(simpl in *; lia) ltac:(simpl in *; lia) Hb Cb)
        as (b' & Hd & BI & BR & _).
      destruct (BR eq_refl) as [BB BC].
      exists (T R a y vy b'). split; [destruct a as [|[] ? ? ? ?]; simpl; rewrite Hd; reflexivity|].
      destruct c; [exfalso; destruct (Hcr eq_refl) as [_ N]; apply N; exact I|].
      simpl in *. intuition (try lia; try discriminate).
    + destruct (IH f'' ltac:(lia) (T B b1 bk bv b2) ltac:(simpl in *; lia) ltac:(simpl in *; lia) Hb Cb)
        as (b' & Hd & BI & _ & BB).
      destruct (BB eq_refl) as [BBh BC].
      assert (Hpos : (bh (T B b1 bk bv b2) >= 1)%nat) by (simpl; lia).
      destruct (balRight_inv a y vy b' Ha BI ltac:(lia) Ca BC) as (t'' & Hbr & TI & TB & TC2 & TC).
      exists t''. split; [destruct a as [|[] ? ? ? ?]; simpl; rewrite Hd; simpl; rewrite Hbr; reflexivity|].
      split; [exact TI|].
      destruct c; split; intros Hc; try discriminate.
      * destruct (Hcr eq_refl) as [Na _]. split; [simpl in *; lia|].
        apply TC. destruct a as [|[] ? ? ? ?]; simpl in *; tauto.
      * split; [simpl in *; lia|exact TC2].
  - (* found *)
    destruct (join_inv fuel a b ltac:(lia) Ha Hb Hab Ca Cb) as (t'' & Hj & TI & TB & TC2 & TC).
    unfold Sf.join. rewrite Hj. simpl. exists t''. split; [reflexivity|]. split; [exact TI|].
    destruct c; split; intros Hc; try discriminate.
    + destruct (Hcr eq_refl) as [Na Nb]. split; [simpl in *; lia|].
      apply TC; [destruct a as [|[] ? ? ? ?]|destruct b as [|[] ? ? ? ?]]; simpl in *; tauto.
    + split; [simpl; lia|exact TC2].
Qed.


Theorem delete_correct x t : Bst t -> invh t -> invc t -> (2 * Sf.size t < fuel)%nat ->
  exists t', Sf.delete x t = Some t' /\ Bst t' /\ invh t' /\ invc t' /\ toList t' = deleteKey x (toList t).
Proof.
  intros Bt Ht Ct Hf.
  destruct (del_inv x fuel t Hf ltac:(lia) Ht Ct) as (t0 & Hd & I0 & CR & CB).
  assert (C2 : invc2 t0).
  { destruct (color_of t) eqn:Ec; [apply invc_invc2, (CR eq_refl)|apply (CB eq_refl)]. }
  assert (L0 : toList t0 = deleteKey x (toList t)) by (apply (proj1 (del_toList x fuel)) in Hd; auto).
  exists (Sf.blacken t0). unfold Sf.delete. rewrite Hd. split; [reflexivity|].
  rewrite blacken_toList. repeat split; auto using blacken_invh, blacken_invc.
  apply (same_toList_Bst t0); [symmetry; apply blacken_toList|].
  apply Srt_Bst. rewrite L0. apply deleteKey_Srt, toList_Srt, Bt.
Qed.

Theorem delete_find x t t' k2 : Bst t -> Bst t' -> toList t' = deleteKey x (toList t) ->
  Sf.find k2 t' = if x =? k2 then None else Sf.find k2 t.
Proof.
  intros Bt Bt' L. rewrite !find_lookup by auto. rewrite L, deleteKey_lk. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The Spec.v properties on Sf                                                *)

Lemma impBB b c : impliesBB b c = if b then Some c else None.
Proof. destruct b; reflexivity. Qed.
Lemma impBO b c : impliesBO b c = if b then c else None.
Proof. destruct b; reflexivity. Qed.

Lemma some_eq (a b : bool) : Some a = Some b -> a = b.
Proof. congruence. Qed.

Definition valid_t (t : Tree) : Prop := SpecSf.isRBT t = true.

Lemma valid_iff t : valid_t t <-> Bst t /\ invh t /\ invc t.
Proof. apply isRBT_iff. Qed.

Theorem sf_InsertPost t k k2 v : valid_t t -> SpecSf.prop_InsertPost t k k2 v = Some true.
Proof.
  intros Hv. pose proof Hv as (Bt & _ & _)%valid_iff.
  unfold SpecSf.prop_InsertPost, implies. rewrite impBB, Hv. f_equal. cbv zeta.
  rewrite insert_find by auto.
  destruct (Z.eqb_spec k k2); apply dec_true; reflexivity.
Qed.

Theorem sf_InsertModel t k v : valid_t t -> SpecSf.prop_InsertModel t k v = Some true.
Proof.
  intros Hv. pose proof Hv as (Bt & _ & _)%valid_iff.
  unfold SpecSf.prop_InsertModel, implies. rewrite impBB, Hv. f_equal.
  apply dec_true. apply insert_toList, Bt.
Qed.

Theorem sf_InsertValid t k v : valid_t t -> SpecSf.prop_InsertValid t k v = Some true.
Proof.
  intros Hv. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  unfold SpecSf.prop_InsertValid, implies. rewrite impBB, Hv. f_equal.
  apply isRBT_iff. apply insert_valid; auto.
Qed.

Theorem sf_DeleteValid t k : valid_t t -> (2 * Sf.size t < fuel)%nat -> SpecSf.prop_DeleteValid t k = Some true.
Proof.
  intros Hv Hf. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (delete_correct k t Bt Ht Ct Hf) as (t' & Hd & B' & H' & C' & _).
  unfold SpecSf.prop_DeleteValid, implies. rewrite impBO, Hv, Hd. f_equal.
  apply isRBT_iff. auto.
Qed.

Theorem sf_DeletePost t k k2 : valid_t t -> (2 * Sf.size t < fuel)%nat -> SpecSf.prop_DeletePost t k k2 = Some true.
Proof.
  intros Hv Hf. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (delete_correct k t Bt Ht Ct Hf) as (t' & Hd & B' & H' & C' & L').
  unfold SpecSf.prop_DeletePost, implies. rewrite impBB, Hv, Hd. f_equal.
  apply dec_true. apply (delete_find k t t' k2); auto.
Qed.

Theorem sf_DeleteModel t k : valid_t t -> (2 * Sf.size t < fuel)%nat -> SpecSf.prop_DeleteModel t k = Some true.
Proof.
  intros Hv Hf. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  destruct (delete_correct k t Bt Ht Ct Hf) as (t' & Hd & B' & H' & C' & L').
  unfold SpecSf.prop_DeleteModel, implies. rewrite impBB, Hv, Hd. f_equal.
  apply dec_true. exact L'.
Qed.
