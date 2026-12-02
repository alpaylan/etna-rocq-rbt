(* etna-rocq-rbt swap_cd (Rocq-only mutant). S = insert(k, v, t); Sb = RE.rbt.gen.Sb_swap_cd (balance's
   first case rebuilds the right half as T B d z c instead of T B c z d), Sf = RE.rbt.gen.Sf;
   valid x = isRBT t; P = InsertValid ∧ InsertPost (every k2) ∧ InsertModel; b = Pred.member
   (= hit k t), the blind structural predicate of etna-rocq-rbt/swap_cd/Pred.v.
   Argument: redRootAfter / redRedAfter compute the root colour / red-red root of the correct ins
   (red_ok). Off hit, the mutated case either does not fire or swaps two empty trees, so Sb = Sf
   (fix_gen). At a firing point the swap builds a black node T B d z c whose children are on the
   wrong sides of z; balance never takes a black node apart (bal_inv_l / bal_inv_r), so Sb's
   result is not a BST: InsertValid and InsertModel fail.
   No fuel is involved; fix soundness needs validity (no red-red). *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_swap_cd SpecSb_swap_cd.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.swap_cd Require Import Pred.
Module Sb := Sb_swap_cd.
Module SpecSb := SpecSb_swap_cd.
Local Open Scope Z_scope.

Record Input := { k : Z; v : Z; t : Tree }.
Definition mem (x : Input) : bool := member x.(k) x.(v) x.(t).

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  SpecSb.prop_InsertValid x.(t) x.(k) x.(v) <> Some false /\
  (forall k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSb.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.
Definition P_sf (x : Input) : Prop :=
  SpecSf.prop_InsertValid x.(t) x.(k) x.(v) <> Some false /\
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.

Definition redb (t0 : Tree) : bool := match t0 with T R _ _ _ _ => true | _ => false end.
Definition rrb (t0 : Tree) : bool := match t0 with T R l _ _ r => redb l || redb r | _ => false end.

Lemma redb_nr t0 : ~ RbtLib.is_red t0 -> redb t0 = false.
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; tauto. Qed.

Lemma invc_rrb t0 : invc t0 -> rrb t0 = false.
Proof. destruct t0 as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl; intuition. Qed.

(* ---- the correct balance / ins ---- *)
Lemma sf_bal_red l k0 v0 r : redb (Sf.balance B l k0 v0 r) = rrb l || rrb r.
Proof. unfold Sf.balance. des_trees; reflexivity. Qed.

Lemma sf_bal_rrb l k0 v0 r : rrb (Sf.balance B l k0 v0 r) = false.
Proof. unfold Sf.balance. des_trees; reflexivity. Qed.

Lemma sf_bal_R l k0 v0 r : Sf.balance R l k0 v0 r = T R l k0 v0 r.
Proof. reflexivity. Qed.

Lemma red_ok k0 v0 : forall s, invc s ->
  redRootAfter k0 s = redb (ins k0 v0 s) /\ redRedAfter k0 s = rrb (ins k0 v0 s).
Proof.
  induction s as [|c a IHa y vy b IHb]; intros Cs; [split; reflexivity|].
  pose proof Cs as (Ca & Cb & Cc). destruct (IHa Ca) as [A1 A2]. destruct (IHb Cb) as [B1 B2].
  simpl ins. destruct c.
  - destruct (Cc eq_refl) as [Na Nb]. simpl.
    destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)]; zdec; rewrite ?sf_bal_R; simpl.
    + rewrite A1, (redb_nr b Nb), orb_false_r. split; reflexivity.
    + rewrite B1, (redb_nr a Na). split; reflexivity.
    + rewrite (redb_nr a Na), (redb_nr b Nb). split; reflexivity.
  - simpl. destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)]; zdec.
    + rewrite sf_bal_red, sf_bal_rrb, A2, (invc_rrb b Cb), orb_false_r. split; reflexivity.
    + rewrite sf_bal_red, sf_bal_rrb, B2, (invc_rrb a Ca). split; reflexivity.
    + split; reflexivity.
Qed.

(* A red result of the correct black balance has two black children. *)
Lemma sf_bal_red_shape l k0 v0 r : redb (Sf.balance B l k0 v0 r) = true ->
  exists a1 x1 v1 b1 y1 w1 c1 z1 u1 d1,
    Sf.balance B l k0 v0 r = T R (T B a1 x1 v1 b1) y1 w1 (T B c1 z1 u1 d1).
Proof. unfold Sf.balance. des_trees; simpl; try discriminate; intros _; do 10 eexists; reflexivity. Qed.

(* Sb's local `ins`, as a named Fixpoint (same body). *)
Fixpoint insb (x vx : Z) (s : Tree) : Tree :=
  match s with
  | E => T R E x vx E
  | T rb a y vy b =>
      if x <?? y then Sb.balance rb (insb x vx a) y vy b
      else if y <?? x then Sb.balance rb a y vy (insb x vx b)
      else T rb a y vx b
  end.

Lemma sb_insert k0 v0 t0 : Sb.insert k0 v0 t0 = Sf.blacken (insb k0 v0 t0).
Proof. destruct k0; reflexivity. Qed.

(* ---- FIX: Sb.balance differs from Sf.balance only when the mutated case swaps two different trees ---- *)
Lemma bal_eq c l k0 v0 r :
  (c = B -> forall a x vx b y vy c', l = T R (T R a x vx b) y vy c' -> c' = r) ->
  Sb.balance c l k0 v0 r = Sf.balance c l k0 v0 r.
Proof.
  intros H. destruct c; [reflexivity|]. specialize (H eq_refl). unfold Sb.balance, Sf.balance.
  des_trees; try reflexivity.
  all: erewrite (H _ _ _ _ _ _ _ eq_refl); reflexivity.
Qed.

Lemma hit_lt k0 c l z vz r : k0 < z -> hit k0 (T c l z vz r) = firesHere k0 (T c l z vz r) || hit k0 l.
Proof. intros H. simpl. rewrite (proj2 (Z.ltb_lt k0 z)) by exact H. reflexivity. Qed.
Lemma hit_gt k0 c l z vz r : z < k0 -> hit k0 (T c l z vz r) = hit k0 r.
Proof. intros H. simpl. rewrite (proj2 (Z.ltb_ge k0 z)), (proj2 (Z.ltb_lt z k0)) by lia. reflexivity. Qed.

Lemma fix_gen k0 v0 : forall s, invc s -> hit k0 s = false -> insb k0 v0 s = ins k0 v0 s.
Proof.
  induction s as [|c a IHa y vy b IHb]; intros Cs Hh; [reflexivity|].
  pose proof Cs as (Ca & Cb & Cc). simpl.
  destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)]; zdec.
  - rewrite hit_lt in Hh by lia. apply orb_false_iff in Hh as [Hf Hh]. rewrite IHa by auto. apply bal_eq.
    intros -> a' x vx b' y' vy' c' E.
    destruct a as [|ca l0 y0 vy0 r0]; [discriminate|].
    destruct ca.
    2: { exfalso. simpl ins in E. destruct (k0 <?? y0); [|destruct (y0 <?? k0)]; try discriminate;
         match type of E with Sf.balance B ?l ?kk ?vv ?rr = _ =>
           pose proof (sf_bal_rrb l kk vv rr) as Hr; rewrite E in Hr; discriminate end. }
    pose proof Ca as (Cl0 & Cr0 & Cac). destruct (Cac eq_refl) as [Nl0 Nr0].
    simpl ins in E.
    destruct (Z.ltb_spec k0 y0); [|destruct (Z.ltb_spec y0 k0)]; zdec_in E; rewrite ?sf_bal_R in E.
    + injection E as E1 _ _ E2. subst c'.
      unfold firesHere in Hf. rewrite (proj2 (Z.ltb_lt k0 y0)) in Hf by lia.
      rewrite (proj1 (red_ok k0 v0 _ Cl0)), E1 in Hf. simpl in Hf.
      apply negb_false_iff, andb_true_iff in Hf as [H1 H2].
      destruct r0; [|discriminate]. destruct b; [reflexivity|discriminate].
    + injection E as E1 _ _ _. subst l0. simpl in Nl0. tauto.
    + injection E as E1 _ _ _. subst l0. simpl in Nl0. tauto.
  - rewrite hit_gt in Hh by lia. rewrite IHb by auto. apply bal_eq. intros -> a' x vx b' y' vy' c' E.
    exfalso. subst a. simpl in Ca. intuition.
  - reflexivity.
Qed.

(* ---- BUG: a black node with its children on the wrong sides; balance never takes one apart ---- *)
Fixpoint Inv (t0 : Tree) : Prop :=
  match t0 with
  | E => False
  | T c l y _ r => (match c with B => True | R => False end /\ ~ (ForallT (fun q => q < y) l /\ ForallT (fun q => y < q) r)) \/ Inv l \/ Inv r
  end.

Lemma Inv_notBst t0 : Inv t0 -> ~ Bst t0.
Proof. induction t0 as [|c l IHl y vy r IHr]; simpl; [tauto|]. tauto. Qed.

Lemma Inv_blacken t0 : Inv t0 -> Inv (Sf.blacken t0).
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; tauto. Qed.

Lemma sb_bal_R l k0 v0 r : Sb.balance R l k0 v0 r = T R l k0 v0 r. Proof. reflexivity. Qed.

Lemma bal_inv_l c L y vy R0 : Inv L -> Inv (Sb.balance c L y vy R0).
Proof. destruct c; [simpl; tauto|]. unfold Sb.balance. intros H. des_trees; simpl in *; tauto. Qed.

Lemma bal_inv_r c L y vy R0 : Inv R0 -> Inv (Sb.balance c L y vy R0).
Proof. destruct c; [simpl; tauto|]. unfold Sb.balance. intros H. des_trees; simpl in *; tauto. Qed.

Lemma insb_R_lt k0 v0 l z vz r : k0 < z -> insb k0 v0 (T R l z vz r) = T R (insb k0 v0 l) z vz r.
Proof. intros H. simpl. zdec. reflexivity. Qed.


Lemma insb_bad k0 v0 : forall s, Bst s -> invc s -> hit k0 s = true -> Inv (insb k0 v0 s).
Proof.
  induction s as [|c a IHa y vy b IHb]; intros Bs Cs Hh; [discriminate|].
  pose proof Bs as (Ha & Hb & Ba & Bb). pose proof Cs as (Ca & Cb & Cc).
  destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)].
  - rewrite hit_lt in Hh by lia. simpl insb. zdec.
    destruct (hit k0 a) eqn:Ha'.
    + apply bal_inv_l, IHa; auto.
    + rewrite orb_false_r in Hh.
      destruct c; [simpl in Hh; discriminate|].
      destruct a as [|[] l0 y0 vy0 r0]; try (simpl in Hh; discriminate).
      unfold firesHere in Hh. apply andb_true_iff in Hh as [Hh Hn]. apply andb_true_iff in Hh as [Hy Hr].
      apply Z.ltb_lt in Hy. apply negb_true_iff in Hn.
      pose proof Ca as (Cl0 & _ & _).
      rewrite hit_lt, orb_false_iff in Ha' by exact Hy. destruct Ha' as [_ Hl0].
      rewrite insb_R_lt by exact Hy. rewrite fix_gen by auto.
      rewrite (proj1 (red_ok k0 v0 _ Cl0)) in Hr.
      destruct (ins k0 v0 l0) as [|[] a1 x1 w1 b1]; try discriminate.
      simpl. right. right. left. split; [exact I|].
      simpl in Ha. destruct Ha as (_ & _ & Hr0).
      destruct r0 as [|cr r1 qr vr r2]; destruct b as [|cb b1' qb vb b2']; try discriminate; simpl in *; intuition lia.
  - simpl in Hh. rewrite (proj2 (Z.ltb_ge k0 y)), (proj2 (Z.ltb_lt y k0)) in Hh by lia.
    simpl insb. zdec. apply bal_inv_r, IHb; auto.
  - simpl in Hh. rewrite (proj2 (Z.ltb_ge k0 y)), (proj2 (Z.ltb_ge y k0)) in Hh by lia. discriminate.
Qed.

Lemma valid_false t0 k0 v0 : SpecSf.isRBT t0 = true -> ~ Bst (Sb.insert k0 v0 t0) ->
  SpecSb.prop_InsertValid t0 k0 v0 = Some false /\ SpecSb.prop_InsertModel t0 k0 v0 = Some false.
Proof.
  intros Hv Hn. pose proof Hv as (Bt & _ & _)%valid_iff. split.
  - unfold SpecSb.prop_InsertValid, implies. rewrite impBB.
    change SpecSb.isRBT with SpecSf.isRBT. rewrite Hv. f_equal. apply isRBT_false. tauto.
  - unfold SpecSb.prop_InsertModel, implies. rewrite impBB.
    change SpecSb.isRBT with SpecSf.isRBT. rewrite Hv. f_equal.
    change SpecSb.toList with SpecSf.toList. change SpecSb.L_insert with SpecSf.L_insert.
    change SpecSb.deleteKey with SpecSf.deleteKey. apply dec_false. intros Heq. apply Hn.
    apply Srt_Bst. rewrite Heq. apply L_insert_Srt, deleteKey_Srt, toList_Srt, Bt.
Qed.

(* ---- BUG SOUNDNESS: valid ∧ b ⇒ InsertValid and InsertModel fail on Sb. ---- *)
Theorem bug_soundness x : valid x -> mem x = true ->
  SpecSb.prop_InsertValid x.(t) x.(k) x.(v) = Some false /\ SpecSb.prop_InsertModel x.(t) x.(k) x.(v) = Some false.
Proof.
  intros Hv Hm. pose proof Hv as (Bt & Ht & Ct)%valid_iff. apply valid_false; [exact Hv|].
  rewrite sb_insert. apply Inv_notBst, Inv_blacken, insb_bad; auto.
Qed.

Theorem bug_soundness_P x : valid x -> mem x = true -> ~ P_sb x.
Proof. intros Hv Hm (_ & _ & HP). exact (HP (proj2 (bug_soundness x Hv Hm))). Qed.

(* ---- FIX SOUNDNESS: valid ∧ ¬b ⇒ Sb = Sf (validity used: no red-red). ---- *)
Theorem fix_soundness x : valid x -> mem x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm. pose proof Hv as (_ & _ & Ct)%valid_iff.
  rewrite sb_insert, insert_ins. f_equal. apply fix_gen; auto.
Qed.

(* ---- FIX CORRECTNESS ---- *)
Theorem fix_correctness x : valid x -> mem x = true ->
  SpecSf.prop_InsertValid x.(t) x.(k) x.(v) = Some true /\
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some true) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) = Some true.
Proof. intros Hv _. split; [|split; [intros k2; apply sf_InsertPost|apply sf_InsertModel]]; auto. apply sf_InsertValid; auto. Qed.

Theorem fix_correctness_P x : valid x -> mem x = true -> P_sf x.
Proof.
  intros Hv Hm. destruct (fix_correctness x Hv Hm) as (H1 & H2 & H3).
  split; [rewrite H1|split; [intros k2; rewrite H2|rewrite H3]]; discriminate.
Qed.

(* ---- EXACT FOOTPRINT, r = ¬b ---- *)
Lemma prop_congr t0 k0 v0 : Sb.insert k0 v0 t0 = Sf.insert k0 v0 t0 ->
  SpecSb.prop_InsertModel t0 k0 v0 = SpecSf.prop_InsertModel t0 k0 v0.
Proof. intros H. unfold SpecSb.prop_InsertModel, SpecSf.prop_InsertModel. rewrite H. reflexivity. Qed.

Theorem footprint_sound x : valid x -> mem x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof. apply fix_soundness. Qed.

Theorem footprint_exact x : valid x -> mem x = true -> Sb.insert x.(k) x.(v) x.(t) <> Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm Heq. pose proof (proj2 (bug_soundness x Hv Hm)) as Hb.
  rewrite prop_congr in Hb by exact Heq. rewrite (proj2 (proj2 (fix_correctness x Hv Hm))) in Hb. discriminate.
Qed.
