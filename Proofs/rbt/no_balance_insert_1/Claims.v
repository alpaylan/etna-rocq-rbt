(* etna-rocq-rbt no_balance_insert_1. S = insert(k, v, t); Sb = RE.rbt.gen.Sb_no_balance_insert_1,
   Sf = RE.rbt.gen.Sf; valid x = isRBT t; P = InsertValid (as in the Lean proof); b = Pred.member. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_no_balance_insert_1 SpecSb_no_balance_insert_1.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.no_balance_insert_1 Require Import Pred.
Module Sb := Sb_no_balance_insert_1.
Module SpecSb := SpecSb_no_balance_insert_1.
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
      if x <?? y then T rb (insb x vx a) y vy b
      else if y <?? x then Sf.balance rb a y vy (insb x vx b)
      else T rb a y vx b
  end.

Lemma sb_insert k0 v0 t0 : Sb.insert k0 v0 t0 = Sf.blacken (insb k0 v0 t0).
Proof. destruct k0; reflexivity. Qed.

(* A black node whose left child is red with a red child: Sb never repairs it. *)
Fixpoint Bad (t0 : Tree) : Prop :=
  match t0 with E => False | T c a _ _ b => (c = B /\ rr a) \/ Bad a \/ Bad b end.

Lemma Bad_invc t0 : Bad t0 -> ~ invc t0.
Proof.
  induction t0 as [|c a IHa y vy b IHb]; simpl; [tauto|].
  intros [[-> Hr]|[Ha|Hb]] (Ca & Cb & _); [|tauto|tauto].
  apply (invc_norr a Ca Hr).
Qed.

Lemma Bad_balance_r c l k0 v0 r : Bad r -> Bad (Sf.balance c l k0 v0 r).
Proof. intros H. destruct c; unfold Sf.balance; des_trees; simpl in *; intuition discriminate. Qed.

Lemma Bad_blacken t0 : Bad t0 -> Bad (Sf.blacken t0).
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; tauto. Qed.

Lemma balance_B_norr l k0 v0 r : ~ rr (Sf.balance B l k0 v0 r).
Proof. unfold Sf.balance. des_trees; simpl; tauto. Qed.

Lemma balance_B_red l k0 v0 r : ~ rr l -> rr r -> is_red (Sf.balance B l k0 v0 r).
Proof. unfold Sf.balance. intros Hl Hr. des_all; simpl in *; tauto. Qed.

Lemma color_nonred t0 : ~ is_red t0 -> color_of t0 = B.
Proof. destruct t0 as [|[] ? ? ? ?]; simpl; tauto. Qed.

Lemma insb_nonred_norr k0 v0 t0 : ~ is_red t0 -> ~ rr (insb k0 v0 t0).
Proof.
  destruct t0 as [|[] a y vy b]; simpl; [tauto|tauto|]. intros _.
  destruct (k0 <?? y); [simpl; tauto|]. destruct (y <?? k0); [apply balance_B_norr|simpl; tauto].
Qed.

Lemma insb_red k0 v0 a y vy b : invc (T R a y vy b) ->
  rr (insb k0 v0 (T R a y vy b)) <->
  (k0 < y /\ is_red (insb k0 v0 a)) \/ (y < k0 /\ is_red (insb k0 v0 b)).
Proof.
  intros (Ca & Cb & Cc). destruct (Cc eq_refl) as [Na Nb]. simpl.
  destruct (k0 <?? y) as [Hlt|Hge]; [|destruct (y <?? k0) as [Hlt'|Hge']].
  - simpl. destruct (insb k0 v0 a) as [|[] ? ? ? ?]; destruct b as [|[] ? ? ? ?]; simpl in *; intuition lia.
  - change (Sf.balance R a y vy (insb k0 v0 b)) with (T R a y vy (insb k0 v0 b)).
    simpl. destruct (insb k0 v0 b) as [|[] ? ? ? ?]; destruct a as [|[] ? ? ? ?]; simpl in *; intuition lia.
  - simpl. destruct a as [|[] ? ? ? ?]; destruct b as [|[] ? ? ? ?]; simpl in *; intuition lia.
Qed.

Lemma balance_B_red_inv l k0 v0 r : ~ rr l -> is_red (Sf.balance B l k0 v0 r) -> rr r.
Proof. unfold Sf.balance. intros Hl Hr. des_all; simpl in *; tauto. Qed.

Lemma Bad_T_l c a y vy b : Bad a -> Bad (T c a y vy b). Proof. simpl; tauto. Qed.
Lemma Bad_T_r c a y vy b : Bad b -> Bad (T c a y vy b). Proof. simpl; tauto. Qed.

(* The red child's Sb result, by direction. *)
Lemma insb_redchild k0 v0 ca cy cv cb : insb k0 v0 (T R ca cy cv cb) =
  if k0 <?? cy then T R (insb k0 v0 ca) cy cv cb
  else if cy <?? k0 then T R ca cy cv (insb k0 v0 cb) else T R ca cy v0 cb.
Proof. reflexivity. Qed.

Lemma rr_l X k0 v0 Y : is_red X -> rr (T R X k0 v0 Y).
Proof. destruct X as [|[] ? ? ? ?]; simpl; tauto. Qed.
Lemma rr_r X k0 v0 Y : is_red Y -> rr (T R X k0 v0 Y).
Proof. destruct X as [|[] ? ? ? ?]; destruct Y as [|[] ? ? ? ?]; simpl; tauto. Qed.

(* grows_red k t, on a non-red t without red-red: Sb's ins gives a red root, or leaves an
   unrepaired red-red (the case where grows_red also counts a left descent). *)
Lemma grows k0 v0 : forall n t0, (Sf.size t0 < n)%nat -> invc t0 -> ~ is_red t0 ->
  (is_red (insb k0 v0 t0) -> grows_red k0 t0 = true) /\
  (grows_red k0 t0 = true -> is_red (insb k0 v0 t0) \/ Bad (insb k0 v0 t0)).
Proof.
  induction n as [|n IH]; intros t0 Hn Ct Nt; [lia|].
  destruct t0 as [|c a y vy b]; [simpl; split; [reflexivity|tauto]|].
  destruct c; [simpl in Nt; tauto|]. pose proof Ct as (Ca & Cb & _). simpl in Hn.
  simpl insb. simpl grows_red.
  destruct (Z.eqb_spec k0 y) as [->|Hne].
  { zdec. simpl. split; [tauto|discriminate]. }
  destruct (Z.ltb_spec k0 y); zdec.
  - split; [simpl; tauto|]. intros Hg. right. simpl.
    destruct a as [|[] ca cy cv cb]; try discriminate.
    pose proof Ca as (Cca & Ccb & Cac). destruct (Cac eq_refl) as [Nca Ncb].
    rewrite insb_redchild.
    destruct (Z.eqb_spec k0 cy); [discriminate|]. destruct (Z.ltb_spec k0 cy); zdec.
    + destruct (proj2 (IH ca ltac:(simpl in Hn; lia) Cca Nca) Hg) as [Hr|Hb].
      * left. split; [reflexivity|]. apply rr_l, Hr.
      * right; left. simpl. tauto.
    + destruct (proj2 (IH cb ltac:(simpl in Hn; lia) Ccb Ncb) Hg) as [Hr|Hb].
      * left. split; [reflexivity|]. apply rr_r, Hr.
      * right; left. simpl. tauto.
  - assert (Na : ~ rr a) by (apply invc_norr; auto). split.
    + intros Hr. apply balance_B_red_inv in Hr; [|exact Na].
      destruct (is_red_dec b) as [Rb|Nb]; [|exfalso; exact (insb_nonred_norr k0 v0 b Nb Hr)].
      destruct b as [|[] bl by' bv br]; simpl in Rb; try tauto.
      pose proof Cb as (Cbl & Cbr & Cbc). destruct (Cbc eq_refl) as [Nbl Nbr].
      apply insb_red in Hr; [|exact Cb].
      destruct (Z.eqb_spec k0 by'); [destruct Hr as [[? _]|[? _]]; lia|].
      destruct (Z.ltb_spec k0 by').
      * destruct Hr as [[_ Hr]|[? _]]; [|lia]. apply (proj1 (IH bl ltac:(simpl in Hn; lia) Cbl Nbl)), Hr.
      * destruct Hr as [[? _]|[_ Hr]]; [lia|]. apply (proj1 (IH br ltac:(simpl in Hn; lia) Cbr Nbr)), Hr.
    + intros Hg. destruct b as [|[] ca cy cv cb]; try discriminate.
      pose proof Cb as (Cca & Ccb & Cbc). destruct (Cbc eq_refl) as [Nca Ncb].
      destruct (Z.eqb_spec k0 cy); [discriminate|].
      assert (Hrr : forall X, is_red X \/ Bad X ->
                (rr (T R X cy cv cb) \/ Bad (T R X cy cv cb)) /\ (rr (T R ca cy cv X) \/ Bad (T R ca cy cv X))).
      { intros X [Hx|Hx]; split; [left; apply rr_l, Hx|left; apply rr_r, Hx|right; simpl; tauto|right; simpl; tauto]. }
      assert (Fin : forall X, rr X \/ Bad X -> is_red (Sf.balance B a y vy X) \/ Bad (Sf.balance B a y vy X)).
      { intros X [Hx|Hx]; [left; apply balance_B_red; auto|right; apply Bad_balance_r, Hx]. }
      rewrite insb_redchild. apply Fin.
      destruct (Z.ltb_spec k0 cy); zdec.
      * apply (Hrr _ (proj2 (IH ca ltac:(simpl in Hn; lia) Cca Nca) Hg)).
      * apply (Hrr _ (proj2 (IH cb ltac:(simpl in Hn; lia) Ccb Ncb) Hg)).
Qed.

Lemma bug_gen k0 v0 t0 : invc t0 -> left_red_red k0 t0 = true -> Bad (insb k0 v0 t0).
Proof.
  induction t0 as [|c a IHa y vy b IHb]; simpl; [discriminate|]. intros (Ca & Cb & Cc).
  destruct (Z.eqb_spec k0 y) as [->|Hne]; [discriminate|].
  destruct (Z.ltb_spec y k0); [zdec; intros Hx; apply Bad_balance_r, IHb; auto|].
  zdec. rewrite orb_true_iff. intros [Hh|Hl]; [|right; left; apply IHa; auto].
  destruct c; [discriminate|]. destruct a as [|[] aa ay av ab]; try discriminate.
  pose proof Ca as (Caa & Cab & Cac). destruct (Cac eq_refl) as [Naa Nab].
  rewrite insb_redchild. destruct (Z.eqb_spec k0 ay); [discriminate|].
  destruct (Z.ltb_spec k0 ay); zdec.
  - destruct (proj2 (grows k0 v0 (S (Sf.size aa)) aa ltac:(lia) Caa Naa) Hh) as [Hr|Hb].
    + left. split; [reflexivity|]. apply rr_l, Hr.
    + right; left. simpl. tauto.
  - destruct (proj2 (grows k0 v0 (S (Sf.size ab)) ab ltac:(lia) Cab Nab) Hh) as [Hr|Hb].
    + left. split; [reflexivity|]. apply rr_r, Hr.
    + right; left. simpl. tauto.
Qed.

Lemma fix_gen k0 v0 t0 : invc t0 -> left_red_red k0 t0 = false -> insb k0 v0 t0 = ins k0 v0 t0.
Proof.
  induction t0 as [|c a IHa y vy b IHb]; simpl; [reflexivity|]. intros (Ca & Cb & Cc).
  destruct (Z.eqb_spec k0 y) as [->|Hne]; [zdec; reflexivity|].
  destruct (Z.ltb_spec y k0); [zdec; intros Hx; rewrite IHb; auto|].
  zdec. rewrite orb_false_iff. intros [Hh Hl]. rewrite <- IHa by auto.
  destruct c; [reflexivity|]. symmetry. apply balance_norr; [|apply invc_norr; auto].
  destruct (is_red_dec a) as [Ra|Na]; [|apply insb_nonred_norr; auto].
  destruct a as [|[] aa ay av ab]; simpl in Ra; try tauto.
  pose proof Ca as (Caa & Cab & Cac). destruct (Cac eq_refl) as [Naa Nab].
  intros Hr. apply insb_red in Hr; [|exact Ca].
  destruct (Z.eqb_spec k0 ay); [destruct Hr as [[? _]|[? _]]; lia|].
  destruct (Z.ltb_spec k0 ay).
  - destruct Hr as [[_ Hr]|[? _]]; [|lia].
    rewrite (proj1 (grows k0 v0 (S (Sf.size aa)) aa ltac:(lia) Caa Naa) Hr) in Hh.
    zdec_in Hh. discriminate.
  - destruct Hr as [[? _]|[_ Hr]]; [lia|].
    rewrite (proj1 (grows k0 v0 (S (Sf.size ab)) ab ltac:(lia) Cab Nab) Hr) in Hh.
    zdec_in Hh. discriminate.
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
