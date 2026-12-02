(* Shared RBT facts, part 1: keys, BST-ness, association lists, find; then the colour /
   black-height invariants as Props, connected to Spec.v's isRBT. Over RE.rbt.gen.{Base,Sf,SpecSf}. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf.

Local Open Scope Z_scope.

Lemma dec_true {P : Prop} {H : Dec P} :
  (match @dec P H with left _ => true | right _ => false end) = true <-> P.
Proof. destruct H as [[h|h]]; simpl; split; intros; try easy. Qed.

Lemma dec_false {P : Prop} {H : Dec P} :
  (match @dec P H with left _ => true | right _ => false end) = false <-> ~ P.
Proof. destruct H as [[h|h]]; simpl; split; intros; try easy; exfalso; auto. Qed.

Lemma ltdec_l (a b : Z) {A} (x y : A) : a < b -> (if a <?? b then x else y) = x.
Proof. intros H. destruct (a <?? b); [reflexivity|lia]. Qed.
Lemma ltdec_r (a b : Z) {A} (x y : A) : b <= a -> (if a <?? b then x else y) = y.
Proof. intros H. destruct (a <?? b); [lia|reflexivity]. Qed.

(* Resolve every `a <?? b` whose outcome lia knows. *)
Ltac zdec := repeat first [rewrite ltdec_l by lia | rewrite ltdec_r by lia].
Ltac zdec_in H := repeat first [rewrite ltdec_l in H by lia | rewrite ltdec_r in H by lia].

(* Keys *)
Fixpoint ForallT (P : Z -> Prop) (t : Tree) : Prop :=
  match t with E => True | T _ l k _ r => P k /\ ForallT P l /\ ForallT P r end.

Fixpoint Bst (t : Tree) : Prop :=
  match t with
  | E => True
  | T _ l k _ r => ForallT (fun x => x < k) l /\ ForallT (fun x => k < x) r /\ Bst l /\ Bst r
  end.

Fixpoint InT (x : Z) (t : Tree) : Prop :=
  match t with E => False | T _ l k _ r => x = k \/ InT x l \/ InT x r end.

Lemma ForallT_In P t : ForallT P t <-> (forall x, InT x t -> P x).
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [tauto|].
  rewrite IHl, IHr; split.
  - intros (?&?&?) x [->|[?|?]]; auto.
  - intros H; repeat split; auto.
Qed.

Lemma ForallT_impl (P Q : Z -> Prop) t : (forall x, P x -> Q x) -> ForallT P t -> ForallT Q t.
Proof. intros H. rewrite !ForallT_In. firstorder. Qed.

Lemma Bst_recolor c c' l k v r : Bst (T c l k v r) <-> Bst (T c' l k v r).
Proof. simpl. tauto. Qed.

(* Spec.v's isBST *)
Lemma every_iff (p : Z -> bool) t :
  (fix every (p : Z -> bool) (t : Tree) : bool :=
     match t with E => true | T _ a x _ b => (p x && every p a) && every p b end) p t = true
  <-> ForallT (fun x => p x = true) t.
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [tauto|]. rewrite !andb_true_iff, IHl, IHr. tauto.
Qed.

Lemma isBST_Bst t : SpecSf.isBST t = true <-> Bst t.
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [tauto|].
  rewrite !andb_true_iff, IHl, IHr, !every_iff.
  assert (A : ForallT (fun x => Z.gtb k x = true) l <-> ForallT (fun x => x < k) l).
  { split; apply ForallT_impl; intros x; rewrite Z.gtb_lt; auto. }
  assert (B' : ForallT (fun x => Z.ltb k x = true) r <-> ForallT (fun x => k < x) r).
  { split; apply ForallT_impl; intros x; rewrite Z.ltb_lt; auto. }
  rewrite A, B'. tauto.
Qed.

(* Association lists *)
Notation toList := SpecSf.toList.
Notation deleteKey := SpecSf.deleteKey.
Notation L_insert := SpecSf.L_insert.

Fixpoint lk (k : Z) (l : list (Z * Z)) : option Z :=
  match l with [] => None | (k0, v0) :: l => if k0 =? k then Some v0 else lk k l end.

Fixpoint Srt (l : list (Z * Z)) : Prop :=
  match l with [] => True | p :: l => Srt l /\ forall q, In q l -> fst p < fst q end.

Lemma lk_app k a b : lk k (a ++ b) = match lk k a with Some v => Some v | None => lk k b end.
Proof. induction a as [|[k0 v0] a IH]; simpl; [reflexivity|]. destruct (k0 =? k); auto. Qed.

Lemma lk_none k l : (forall p, In p l -> fst p <> k) -> lk k l = None.
Proof.
  induction l as [|[k0 v0] l IH]; intros H; [reflexivity|]. simpl.
  destruct (Z.eqb_spec k0 k).
  - exfalso. apply (H (k0, v0)); simpl; auto.
  - apply IH. intros p Hp. apply H. simpl; auto.
Qed.

Lemma lk_some_In k v l : lk k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [discriminate|].
  destruct (Z.eqb_spec k0 k) as [->|]; intros H.
  - injection H as ->. now left.
  - right. auto.
Qed.

Lemma lk_In k w l : In (k, w) l -> exists w', lk k l = Some w'.
Proof.
  induction l as [|[k0 v0] l IH]; [intros []|]. simpl.
  intros [H|H].
  - injection H as -> ->. rewrite Z.eqb_refl. eauto.
  - destruct (k0 =? k); eauto.
Qed.

Lemma L_insert_lk k k0 v0 l :
  lk k (L_insert (k0, v0) l) = if k0 =? k then Some v0 else lk k l.
Proof.
  induction l as [|[k1 v1] xs IH]; simpl.
  - reflexivity.
  - destruct (Z.eqb_spec k0 k1) as [->|Hne]; simpl.
    + destruct (k1 =? k); reflexivity.
    + destruct (k0 <? k1); simpl.
      * reflexivity.
      * rewrite IH. destruct (Z.eqb_spec k0 k), (Z.eqb_spec k1 k); subst; auto; congruence.
Qed.

Lemma deleteKey_lk k k0 l : lk k (deleteKey k0 l) = if k0 =? k then None else lk k l.
Proof.
  unfold deleteKey. induction l as [|[k1 v1] xs IH]; simpl.
  - destruct (k0 =? k); reflexivity.
  - destruct (Z.eqb_spec k1 k0) as [->|]; simpl.
    + rewrite IH. destruct (k0 =? k); reflexivity.
    + rewrite IH. destruct (Z.eqb_spec k0 k), (Z.eqb_spec k1 k); subst; auto; congruence.
Qed.

Lemma deleteKey_In k p l : In p (deleteKey k l) <-> In p l /\ fst p <> k.
Proof. unfold deleteKey. rewrite filter_In, negb_true_iff, Z.eqb_neq. tauto. Qed.

Lemma deleteKey_id k l : (forall p, In p l -> fst p <> k) -> deleteKey k l = l.
Proof.
  unfold deleteKey. induction l as [|[k1 v1] xs IH]; intros H; simpl; [reflexivity|].
  destruct (Z.eqb_spec k1 k).
  - exfalso. apply (H (k1, v1)); simpl; auto.
  - simpl. f_equal. apply IH. intros; apply H; simpl; auto.
Qed.

Lemma Srt_app a b : Srt a -> Srt b -> (forall p q, In p a -> In q b -> fst p < fst q) -> Srt (a ++ b).
Proof.
  induction a as [|p a IH]; intros Ha Hb H; simpl; auto.
  destruct Ha as [Ha Hp]. split.
  - apply IH; auto. intros; apply H; simpl; auto.
  - intros q Hq. apply in_app_or in Hq as [Hq|Hq]; auto. apply H; simpl; auto.
Qed.

Lemma L_insert_In p kv l : In p (L_insert kv l) -> p = kv \/ In p l.
Proof.
  destruct kv as [k0 v0].
  induction l as [|[k1 v1] xs IH]; simpl.
  - intuition.
  - destruct (k0 =? k1); [simpl; intuition|].
    destruct (k0 <? k1); simpl; intuition.
Qed.

Lemma L_insert_Srt kv l : Srt l -> Srt (L_insert kv l).
Proof.
  destruct kv as [k0 v0].
  induction l as [|[k1 v1] xs IH]; intros Hs; simpl; [split; [exact I|intros _ []]|].
  destruct Hs as [Hxs Hq].
  destruct (Z.eqb_spec k0 k1) as [->|Hne]; [simpl; auto|].
  destruct (Z.ltb_spec k0 k1); simpl.
  - split; [split; auto|]. intros q [<-|Hq']; simpl; auto. specialize (Hq q Hq'). simpl in *; lia.
  - split; auto. intros q Hq'. apply L_insert_In in Hq' as [->|Hq']; simpl; [lia|auto].
Qed.

Lemma deleteKey_Srt k l : Srt l -> Srt (deleteKey k l).
Proof.
  unfold deleteKey. induction l as [|p l IH]; intros Hs; [exact I|]. destruct Hs as [Hl Hp].
  simpl. destruct (negb (fst p =? k)); simpl; auto.
  split; auto. intros q Hq. apply filter_In in Hq as [Hq _]. auto.
Qed.

Lemma Srt_ext l1 l2 : Srt l1 -> Srt l2 -> (forall k, lk k l1 = lk k l2) -> l1 = l2.
Proof.
  revert l2. induction l1 as [|[k1 v1] l1 IH]; intros [|[k2 v2] l2] H1 H2 H.
  - reflexivity.
  - specialize (H k2). simpl in H. rewrite Z.eqb_refl in H. discriminate.
  - specialize (H k1). simpl in H. rewrite Z.eqb_refl in H. discriminate.
  - destruct H1 as [H1 Hq1]. destruct H2 as [H2 Hq2].
    assert (N1 : forall k, k <= k1 -> lk k l1 = None).
    { intros k Hk. apply lk_none. intros q Hq. specialize (Hq1 q Hq). simpl in *; lia. }
    assert (N2 : forall k, k <= k2 -> lk k l2 = None).
    { intros k Hk. apply lk_none. intros q Hq. specialize (Hq2 q Hq). simpl in *; lia. }
    destruct (Z.lt_total k1 k2) as [Hlt|[<-|Hlt]].
    + specialize (H k1). simpl in H. rewrite Z.eqb_refl in H.
      destruct (Z.eqb_spec k2 k1); [lia|]. rewrite N2 in H by lia. discriminate.
    + pose proof (H k1) as Hk. simpl in Hk. rewrite Z.eqb_refl in Hk. injection Hk as ->.
      f_equal. apply IH; auto. intros k. destruct (Z.eqb_spec k1 k) as [<-|Hne].
      * rewrite N1, N2; auto; lia.
      * specialize (H k). simpl in H. destruct (Z.eqb_spec k1 k); [lia|auto].
    + specialize (H k2). simpl in H. rewrite Z.eqb_refl in H.
      destruct (Z.eqb_spec k1 k2); [lia|]. rewrite N1 in H by lia. discriminate.
Qed.

(* toList, find *)
Lemma toList_In p t : In p (toList t) -> InT (fst p) t.
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [tauto|].
  intros H. apply in_app_or in H as [H|[<-|H]]; simpl; auto.
Qed.

Lemma InT_toList x t : InT x t -> exists v, In (x, v) (toList t).
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [tauto|].
  intros [->|[H|H]].
  - exists v. apply in_or_app. simpl; auto.
  - destruct (IHl H) as [w Hw]. exists w. apply in_or_app. auto.
  - destruct (IHr H) as [w Hw]. exists w. apply in_or_app. simpl; auto.
Qed.

Lemma ForallT_toList P t p : ForallT P t -> In p (toList t) -> P (fst p).
Proof. rewrite ForallT_In. intros H Hp. apply H, toList_In, Hp. Qed.

Lemma ForallT_toList_iff P t : ForallT P t <-> (forall p, In p (toList t) -> P (fst p)).
Proof.
  split; [intros; eapply ForallT_toList; eauto|].
  intros H. apply ForallT_In. intros x Hx. destruct (InT_toList _ _ Hx) as [w Hw].
  apply (H _ Hw).
Qed.

Lemma toList_Srt t : Bst t -> Srt (toList t).
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [intros; exact I|].
  intros (Hl & Hr & Bl & Br).
  apply Srt_app; auto.
  - split; auto. intros q Hq. apply (ForallT_toList _ _ _ Hr Hq).
  - intros p q Hp [<-|Hq]; simpl.
    + apply (ForallT_toList _ _ _ Hl Hp).
    + pose proof (ForallT_toList _ _ _ Hl Hp). pose proof (ForallT_toList _ _ _ Hr Hq).
      simpl in *; lia.
Qed.

(* A tree is a BST iff its in-order list is strictly sorted. *)
Lemma Srt_app_inv a b : Srt (a ++ b) -> Srt a /\ Srt b /\ (forall p q, In p a -> In q b -> fst p < fst q).
Proof.
  induction a as [|p a IH]; simpl; [intros; repeat split; auto; contradiction|].
  intros [H Hp]. destruct (IH H) as (Ha & Hb & Hab). repeat split; auto.
  - intros q Hq. apply Hp, in_or_app; auto.
  - intros p' q [<-|Hp'] Hq; auto. apply Hp, in_or_app; auto.
Qed.

Lemma Srt_Bst t : Srt (toList t) -> Bst t.
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [auto|].
  intros H. apply Srt_app_inv in H as (Hl & [Hr Hk] & Hlr).
  repeat split; auto.
  - apply ForallT_toList_iff. intros p Hp. apply (Hlr p (k, v) Hp). now left.
  - apply ForallT_toList_iff. intros p Hp. apply (Hk p Hp).
Qed.

Lemma Bst_Srt t : Bst t <-> Srt (toList t).
Proof. split; [apply toList_Srt|apply Srt_Bst]. Qed.

Lemma find_lookup k t : Bst t -> Sf.find k t = lk k (toList t).
Proof.
  induction t as [|c l IHl k' v r IHr]; simpl; [reflexivity|].
  intros (Hl & Hr & Bl & Br).
  rewrite lk_app. simpl.
  assert (Nl : k' <= k -> lk k (toList l) = None).
  { intros. apply lk_none. intros p Hp. pose proof (ForallT_toList _ _ _ Hl Hp). simpl in *; lia. }
  assert (Nr : k <= k' -> lk k (toList r) = None).
  { intros. apply lk_none. intros p Hp. pose proof (ForallT_toList _ _ _ Hr Hp). simpl in *; lia. }
  destruct (k <?? k').
  - rewrite IHl by auto. destruct (Z.eqb_spec k' k); [lia|]. rewrite Nr by lia.
    destruct (lk k (toList l)); reflexivity.
  - rewrite Nl by lia. destruct (k' <?? k).
    + destruct (Z.eqb_spec k' k); [lia|]. auto.
    + destruct (Z.eqb_spec k' k); [reflexivity|lia].
Qed.

Lemma find_notin k t : ~ InT k t -> Sf.find k t = None.
Proof.
  induction t as [|c l IHl k' v r IHr]; simpl; intros H; [reflexivity|].
  destruct (k <?? k'); [apply IHl; tauto|].
  destruct (k' <?? k); [apply IHr; tauto|].
  exfalso. apply H. left. lia.
Qed.

Lemma find_InT_some k t : Bst t -> InT k t -> exists w, Sf.find k t = Some w.
Proof.
  intros B H. destruct (InT_toList _ _ H) as [w Hw]. rewrite find_lookup by exact B.
  eapply lk_In; eauto.
Qed.

(* Trees with the same in-order list *)
Lemma same_toList_Bst t u : toList t = toList u -> (Bst t <-> Bst u).
Proof. intros H. rewrite !Bst_Srt, H. tauto. Qed.

Lemma same_toList_find t u k : Bst t -> toList t = toList u -> Sf.find k t = Sf.find k u.
Proof.
  intros B H. rewrite !find_lookup; [now rewrite H| |exact B].
  apply (same_toList_Bst t u H), B.
Qed.

Lemma same_toList_ForallT P t u : toList t = toList u -> (ForallT P t <-> ForallT P u).
Proof. intros H. rewrite !ForallT_toList_iff, H. tauto. Qed.

(* ------------------------------------------------------------------------- *)
(* Colour and black-height invariants                                         *)

Definition color_of (t : Tree) : Color := match t with E => B | T c _ _ _ _ => c end.
Definition is_red (t : Tree) : Prop := match t with T R _ _ _ _ => True | _ => False end.

Lemma is_red_dec t : {is_red t} + {~ is_red t}.
Proof. destruct t as [|[] ? ? ? ?]; simpl; auto. Qed.

Fixpoint bh (t : Tree) : nat :=
  match t with E => 0 | T c l _ _ _ => (match c with B => 1 | R => 0 end + bh l)%nat end.

(* invh: every path has the same number of black nodes *)
Fixpoint invh (t : Tree) : Prop :=
  match t with E => True | T _ l _ _ r => invh l /\ invh r /\ bh l = bh r end.

(* invc: no red node has a red child *)
Fixpoint invc (t : Tree) : Prop :=
  match t with
  | E => True
  | T c l _ _ r => invc l /\ invc r /\ (c = R -> ~ is_red l /\ ~ is_red r)
  end.

(* invc2: both children satisfy invc (the root may be red with a red child) *)
Definition invc2 (t : Tree) : Prop := match t with E => True | T _ l _ _ r => invc l /\ invc r end.

Lemma invc_invc2 t : invc t -> invc2 t.
Proof. destruct t; simpl; tauto. Qed.

(* Spec.v's validity *)
Lemma noRedRed_iff t : SpecSf.noRedRed t = true <-> invc t.
Proof.
  induction t as [|c l IHl k v r IHr]; simpl; [tauto|].
  destruct c; rewrite ?andb_true_iff, IHl, IHr.
  - destruct l as [|[] ? ? ? ?]; destruct r as [|[] ? ? ? ?]; simpl; intuition (try discriminate; auto).
  - intuition discriminate.
Qed.

