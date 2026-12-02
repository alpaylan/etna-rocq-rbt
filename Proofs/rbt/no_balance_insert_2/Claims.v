(* etna-rocq-rbt no_balance_insert_2. S = insert(k, v, t); Sb = RE.rbt.gen.Sb_no_balance_insert_2,
   Sf = RE.rbt.gen.Sf; valid x = isRBT t; P = InsertValid (as in the Lean proof); b = Pred.member. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_no_balance_insert_2 SpecSb_no_balance_insert_2.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.no_balance_insert_2 Require Import Pred.
Module Sb := Sb_no_balance_insert_2.
Module SpecSb := SpecSb_no_balance_insert_2.
Local Open Scope Z_scope.

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.

Definition P_sb (x : Input) : Prop := SpecSb.prop_InsertValid x.(t) x.(k) x.(v) <> Some false.
Definition P_sf (x : Input) : Prop := SpecSf.prop_InsertValid x.(t) x.(k) x.(v) <> Some false.

Lemma valid_false t0 k0 v0 : SpecSf.isRBT t0 = true -> ~ invh (Sb.insert k0 v0 t0) \/ ~ invc (Sb.insert k0 v0 t0) ->
  SpecSb.prop_InsertValid t0 k0 v0 = Some false.
Proof.
  intros Hv H. unfold SpecSb.prop_InsertValid, implies. rewrite impBB.
  change (SpecSb.isRBT t0) with (SpecSf.isRBT t0). rewrite Hv. f_equal.
  change SpecSb.isRBT with SpecSf.isRBT. apply isRBT_false. tauto.
Qed.

(* Red-red at the root, the shape Sf.balance repairs. *)
Definition rr (t0 : Tree) : Prop :=
  match t0 with T R (T R _ _ _ _) _ _ _ => True | T R _ _ _ (T R _ _ _ _) => True | _ => False end.

Lemma balance_norr c l k0 v0 r : ~ rr l -> ~ rr r -> Sf.balance c l k0 v0 r = T c l k0 v0 r.
Proof.
  destruct c; [reflexivity|]. unfold Sf.balance. intros Hl Hr. des_trees; simpl in *; tauto.
Qed.

Lemma invc_norr t0 : invc t0 -> ~ rr t0.
Proof. destruct t0 as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl; tauto. Qed.

Lemma blacken_invh_iff t0 : invh (Sf.blacken t0) <-> invh t0.
Proof. destruct t0; simpl; tauto. Qed.

(* Sb's local `ins`, as a named Fixpoint (same body). *)
Fixpoint insb (x vx : Z) (s : Tree) : Tree :=
  match s with
  | E => T R E x vx E
  | T rb a y vy b =>
      if x <?? y then Sf.balance rb (insb x vx a) y vy b
      else if y <?? x then T rb a y vy (insb x vx b)
      else T rb a y vx b
  end.

Lemma sb_insert k0 v0 t0 : Sb.insert k0 v0 t0 = Sf.blacken (insb k0 v0 t0).
Proof. destruct k0; reflexivity. Qed.

(* A black node whose right child is red with a red child: Sb never repairs it. *)
Fixpoint Bad (t0 : Tree) : Prop :=
  match t0 with E => False | T c a _ _ b => (c = B /\ rr b) \/ Bad a \/ Bad b end.

Lemma Bad_invc t0 : Bad t0 -> ~ invc t0.
Proof.
  induction t0 as [|c a IHa y vy b IHb]; simpl; [tauto|].
  intros [[-> Hr]|[Ha|Hb]] (Ca & Cb & _); [|tauto|tauto].
  apply (invc_norr b Cb Hr).
Qed.

Lemma Bad_balance_l c l k0 v0 r : Bad l -> Bad (Sf.balance c l k0 v0 r).
Proof. intros H. destruct c; unfold Sf.balance; des_trees; simpl in *; intuition discriminate. Qed.

Lemma Bad_blacken t0 : Bad t0 -> Bad (Sf.blacken t0).
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; tauto. Qed.

Lemma balance_B_norr l k0 v0 r : ~ rr (Sf.balance B l k0 v0 r).
Proof. unfold Sf.balance. des_trees; simpl; tauto. Qed.

Lemma insb_nonred_norr k0 v0 t0 : ~ RbtLib.is_red t0 -> ~ rr (insb k0 v0 t0).
Proof.
  destruct t0 as [|[] a y vy b]; simpl; [tauto|tauto|]. intros _.
  destruct (k0 <?? y); [apply balance_B_norr|]. destruct (k0 <?? y), (y <?? k0); simpl; tauto.
Qed.

Lemma color_nonred t0 : ~ RbtLib.is_red t0 -> color_of t0 = B.
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; tauto. Qed.

(* ins_red_root / ins_red_red are exactly "Sb's ins makes a red root" / "... a red-red root". *)
Lemma char k0 v0 t0 : invc t0 ->
  (~ RbtLib.is_red t0 -> (ins_red_root k0 t0 = true <-> RbtLib.is_red (insb k0 v0 t0))) /\
  (RbtLib.is_red t0 -> (ins_red_red k0 t0 = true <-> rr (insb k0 v0 t0))).
Proof.
  induction t0 as [|c a IHa y vy b IHb]; intros Ct.
  - simpl. split; [tauto|intros []].
  - pose proof Ct as (Ca & Cb & Cc). destruct (IHa Ca) as [IA1 IA2]. destruct (IHb Cb) as [IB1 IB2].
    destruct c.
    + destruct (Cc eq_refl) as [Na Nb]. split; [simpl; tauto|intros _].
      simpl ins_red_red. simpl insb.
      destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)]; zdec.
      * rewrite (IA1 Na). simpl. destruct (insb k0 v0 a) as [|[] ? ? ? ?]; simpl;
          destruct b as [|[] ? ? ? ?]; simpl in *; tauto.
      * rewrite (IB1 Nb). simpl. destruct (insb k0 v0 b) as [|[] ? ? ? ?]; simpl;
          destruct a as [|[] ? ? ? ?]; simpl in *; tauto.
      * simpl. split; [discriminate|]. destruct a as [|[] ? ? ? ?]; destruct b as [|[] ? ? ? ?]; simpl in *; tauto.
    + split; [intros _|simpl; tauto].
      rewrite ins_red_root_eq. simpl insb.
      destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)]; zdec; cbn [andb].
      * (* balance B (insb a) y b: red root iff it rotates iff insb a is rr *)
        assert (Hb : ~ rr b) by (apply invc_norr; auto).
        destruct (is_red_dec a) as [Ra|Na].
        -- rewrite (IA2 Ra). unfold Sf.balance.
           destruct (insb k0 v0 a) as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl; try tauto;
             destruct b as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; tauto.
        -- assert (Hn : ins_red_red k0 a = false) by (destruct a as [|[] ? ? ? ?]; simpl in *; tauto).
           rewrite Hn. pose proof (insb_nonred_norr k0 v0 a Na) as Hna. unfold Sf.balance.
           split; [discriminate|].
           destruct (insb k0 v0 a) as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; try tauto;
             destruct b as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; tauto.
      * split; [discriminate|simpl; tauto].
      * split; [discriminate|simpl; tauto].
Qed.

Lemma bug_gen k0 v0 t0 : invc t0 -> missed_right_balance k0 t0 = true -> Bad (insb k0 v0 t0).
Proof.
  induction t0 as [|c a IHa y vy b IHb]; simpl; [discriminate|]. intros (Ca & Cb & Cc).
  destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)]; zdec; [| |discriminate].
  - intros Hx. apply Bad_balance_l, IHa; auto.
  - rewrite orb_true_iff. intros [Hh|Hm]; simpl; [|right; right; apply IHb; auto].
    left. destruct c; [discriminate|]. split; [reflexivity|].
    apply andb_true_iff in Hh as [Hr Hrr].
    assert (Rb : RbtLib.is_red b) by (destruct b as [|[] ? ? ? ?]; simpl in *; try discriminate; exact I).
    apply (proj2 (char k0 v0 b Cb) Rb), Hrr.
Qed.

Lemma fix_gen k0 v0 t0 : invc t0 -> missed_right_balance k0 t0 = false -> insb k0 v0 t0 = ins k0 v0 t0.
Proof.
  induction t0 as [|c a IHa y vy b IHb]; simpl; [reflexivity|]. intros (Ca & Cb & Cc).
  destruct (Z.ltb_spec k0 y); [|destruct (Z.ltb_spec y k0)]; zdec.
  - intros Hx. rewrite IHa; auto.
  - rewrite orb_false_iff. intros [Hh Hm]. rewrite IHb by auto.
    destruct c; [reflexivity|]. symmetry. apply balance_norr; [apply invc_norr; auto|].
    destruct (is_red_dec b) as [Rb|Nb].
    + rewrite <- IHb by auto. intros Hr. apply (proj2 (char k0 v0 b Cb) Rb) in Hr.
      cbn beta iota in Hh. rewrite Hr, andb_true_r in Hh.
      destruct b as [|[] ? ? ? ?]; simpl in Hh, Rb; try contradiction; discriminate.
    + apply invc_norr. apply (proj2 (ins_invc k0 v0 b Cb)). apply color_nonred; auto.
  - intros _. reflexivity.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ InsertValid fails on Sb (an unrepaired red-red). *)
Theorem bug_soundness x : valid x -> member x = true -> SpecSb.prop_InsertValid x.(t) x.(k) x.(v) = Some false.
Proof.
  intros Hv Hm. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  apply valid_false; [exact Hv|]. right. rewrite sb_insert.
  apply Bad_invc, Bad_blacken, bug_gen; auto.
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm HP. exact (HP (bug_soundness x Hv Hm)). Qed.

(* FIX SOUNDNESS: valid ∧ ¬b ⇒ Sb = Sf (validity used: no red-red in the input). *)
Theorem fix_soundness x : valid x -> member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  rewrite sb_insert, insert_ins. f_equal. apply fix_gen; auto.
Qed.

(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input). *)
Theorem fix_correctness x : valid x -> member x = true -> SpecSf.prop_InsertValid x.(t) x.(k) x.(v) = Some true.
Proof. intros Hv _. apply sf_InsertValid; auto. Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> P_sf x.
Proof. intros Hv Hm. unfold P_sf. rewrite fix_correctness by auto. discriminate. Qed.

(* EXACT FOOTPRINT, r = ¬b. *)
Lemma prop_congr t0 k0 v0 :
  Sb.insert k0 v0 t0 = Sf.insert k0 v0 t0 -> SpecSb.prop_InsertValid t0 k0 v0 = SpecSf.prop_InsertValid t0 k0 v0.
Proof. intros H. unfold SpecSb.prop_InsertValid, SpecSf.prop_InsertValid. rewrite H. reflexivity. Qed.

Theorem footprint_sound x : valid x -> member x = false ->
  Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof. intros Hv Hm. apply fix_soundness; auto. Qed.

Theorem footprint_exact x : valid x -> member x = true ->
  Sb.insert x.(k) x.(v) x.(t) <> Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm Heq. pose proof (bug_soundness x Hv Hm) as Hb.
  rewrite prop_congr in Hb by exact Heq. rewrite fix_correctness in Hb by auto. discriminate.
Qed.
