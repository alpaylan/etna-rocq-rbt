(* etna-rocq-rbt miscolor_insert. S = insert(k, v, t); Sb = RE.rbt.gen.Sb_miscolor_insert,
   Sf = RE.rbt.gen.Sf; valid x = isRBT t; P = InsertValid (as in the Lean proof); b = Pred.member. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_miscolor_insert SpecSb_miscolor_insert.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.miscolor_insert Require Import Pred.
Module Sb := Sb_miscolor_insert.
Module SpecSb := SpecSb_miscolor_insert.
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
  | E => T B E x vx E
  | T rb a y vy b =>
      if x <?? y then Sf.balance rb (insb x vx a) y vy b
      else if y <?? x then Sf.balance rb a y vy (insb x vx b)
      else T rb a y vx b
  end.

Lemma sb_insert k0 v0 t0 : Sb.insert k0 v0 t0 = Sf.blacken (insb k0 v0 t0).
Proof. destruct k0; reflexivity. Qed.

Lemma contains_InT k0 t0 : Bst t0 -> (contains k0 t0 = true <-> InT k0 t0).
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [split; [discriminate|tauto]|]. intros (Hl & Hr & Bl & Br).
  rewrite ForallT_In in Hl, Hr.
  destruct (Z.ltb_spec k0 k'); [|destruct (Z.ltb_spec k' k0)].
  - rewrite IHl by auto. split; [tauto|]. intros [->|[Hx|Hx]]; [lia|auto|specialize (Hr _ Hx); lia].
  - rewrite IHr by auto. split; [tauto|]. intros [->|[Hx|Hx]]; [lia|specialize (Hl _ Hx); lia|auto].
  - split; [intros _; left; lia|reflexivity].
Qed.

(* On a tree without red-red, inserting an absent key with a black leaf never rebalances. *)
Lemma insb_shape k0 v0 t0 : invc t0 -> ~ InT k0 t0 ->
  ~ rr (insb k0 v0 t0) /\ (t0 <> E -> color_of (insb k0 v0 t0) = color_of t0) /\
  (invh t0 -> t0 <> E -> ~ invh (insb k0 v0 t0)).
Proof.
  induction t0 as [|c a IHa y vy b IHb]; intros Ct Hn.
  - simpl. split; [tauto|]. split; congruence.
  - simpl in Hn. pose proof Ct as (Ca & Cb & Cc). simpl.
    destruct (k0 <?? y) as [Hlt|Hge]; [|destruct (y <?? k0) as [Hlt'|Hge']; [|exfalso; apply Hn; left; lia]].
    + destruct (IHa Ca ltac:(tauto)) as (NA & CA & HA).
      rewrite balance_norr by (auto using invc_norr).
      split; [|split; [reflexivity|]].
      * destruct c; [|simpl; tauto]. destruct (Cc eq_refl) as [Na _].
        assert (~ is_red (insb k0 v0 a)).
        { destruct a as [|ca x1 xk xv x2]; [simpl; tauto|]. specialize (CA ltac:(discriminate)).
          destruct ca; [exfalso; apply Na; exact I|].
          destruct (insb k0 v0 (T B x1 xk xv x2)) as [|[] ? ? ? ?]; simpl in *; try discriminate; tauto. }
        destruct (insb k0 v0 a) as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; try tauto;
          destruct b as [|[] ? ? ? ?]; simpl in *; tauto.
      * intros (Ha & Hb & Hab) _ (Hia & _ & Hbh).
        destruct a as [|ca a1 ak av a2]; [simpl in Hbh, Hab; lia|]. apply HA; auto; discriminate.
    + destruct (IHb Cb ltac:(tauto)) as (NB & CB & HB).
      rewrite balance_norr by (auto using invc_norr).
      split; [|split; [reflexivity|]].
      * destruct c; [|simpl; tauto]. destruct (Cc eq_refl) as [_ Nb].
        assert (~ is_red (insb k0 v0 b)).
        { destruct b as [|cb x1 xk xv x2]; [simpl; tauto|]. specialize (CB ltac:(discriminate)).
          destruct cb; [exfalso; apply Nb; exact I|].
          destruct (insb k0 v0 (T B x1 xk xv x2)) as [|[] ? ? ? ?]; simpl in *; try discriminate; tauto. }
        destruct (insb k0 v0 b) as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; try tauto;
          destruct a as [|[] [|[] ? ? ? ?] ? ? [|[] ? ? ? ?]]; simpl in *; tauto.
      * intros (Ha & Hb & Hab) _ (_ & Hib & Hbh).
        destruct b as [|cb b1 bk bv b2]; [simpl in Hbh, Hab; lia|]. apply HB; auto; discriminate.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ InsertValid fails on Sb (the black height becomes inconsistent). *)
Theorem bug_soundness x : valid x -> member x = true -> SpecSb.prop_InsertValid x.(t) x.(k) x.(v) = Some false.
Proof.
  intros Hv Hm. pose proof Hv as (Bt & Ht & Ct)%valid_iff.
  unfold member in Hm. apply andb_true_iff in Hm as [Hne Hc]. rewrite negb_true_iff in Hc.
  assert (Hn : ~ InT x.(k) x.(t)) by (rewrite <- contains_InT by auto; congruence).
  apply valid_false; [exact Hv|]. left. rewrite sb_insert, blacken_invh_iff.
  apply (insb_shape x.(k) x.(v) x.(t) Ct Hn); auto.
  destruct x.(t); [discriminate|congruence].
Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm HP. exact (HP (bug_soundness x Hv Hm)). Qed.

(* FIX SOUNDNESS: ¬b ⇒ Sb = Sf (validity not needed). *)
Theorem fix_soundness x : member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hm. rewrite sb_insert, insert_ins. destruct x as [k0 v0 t0]. unfold member in Hm; simpl in *.
  destruct t0 as [|c l k' v' r]; [reflexivity|]. simpl in Hm. rewrite negb_false_iff in Hm. f_equal.
  revert c l k' v' r Hm.
  assert (G : forall t0, contains k0 t0 = true -> insb k0 v0 t0 = ins k0 v0 t0).
  { induction t0 as [|c l IHl k' v' r IHr]; simpl; [discriminate|].
    destruct (Z.ltb_spec k0 k'); [|destruct (Z.ltb_spec k' k0)]; zdec; intros Hx.
    - rewrite IHl; auto.
    - rewrite IHr; auto.
    - reflexivity. }
  intros c l k' v' r Hm. apply G. exact Hm.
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
