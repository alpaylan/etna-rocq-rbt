(* etna-rocq-rbt insert_2. S = insert(k, v, t); Sb = RE.rbt.gen.Sb_insert_2, Sf = RE.rbt.gen.Sf;
   valid x = isRBT t; P = InsertPost (every k2) ∧ InsertModel; b = Pred.member. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
From QuickChick Require Import QuickChick.
From RE.rbt.gen Require Import Base.
From RE.rbt.gen Require Sf SpecSf Sb_insert_2 SpecSb_insert_2.
From RE.rbt Require Import RbtLib RbtSf.
From RE.rbt.insert_2 Require Import Pred.
Module Sb := Sb_insert_2.
Module SpecSb := SpecSb_insert_2.
Local Open Scope Z_scope.

Definition valid (x : Input) : Prop := SpecSf.isRBT x.(t) = true.

Definition P_sb (x : Input) : Prop :=
  (forall k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSb.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.
Definition P_sf (x : Input) : Prop :=
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) <> Some false) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) <> Some false.

Lemma post_false t0 k0 k2 v0 : SpecSf.isRBT t0 = true ->
  Sf.find k2 (Sb.insert k0 v0 t0) <> (if k0 =? k2 then Some v0 else Sf.find k2 t0) ->
  SpecSb.prop_InsertPost t0 k0 k2 v0 = Some false.
Proof.
  intros Hv Hne. unfold SpecSb.prop_InsertPost, implies. rewrite impBB.
  change (SpecSb.isRBT t0) with (SpecSf.isRBT t0). rewrite Hv. f_equal. cbv zeta.
  change Sb.find with Sf.find.
  destruct (Z.eqb_spec k0 k2); apply dec_false; auto.
Qed.


(* Sb's local `ins`, as a named Fixpoint (same body). *)
Fixpoint insb (x vx : Z) (s : Tree) : Tree :=
  match s with
  | E => T R E x vx E
  | T rb a y vy b => if x <?? y then Sf.balance rb (insb x vx a) y vy b else T rb a y vx b
  end.

Lemma sb_insert k0 v0 t0 : Sb.insert k0 v0 t0 = Sf.blacken (insb k0 v0 t0).
Proof. destruct k0; reflexivity. Qed.

Lemma lookup_find k0 t0 : lookup k0 t0 = Sf.find k0 t0.
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [reflexivity|].
  destruct (Z.ltb_spec k0 k'); [zdec; auto|]. destruct (Z.ltb_spec k' k0); zdec; auto.
Qed.

Definition upd (y v0 : Z) (l : list (Z * Z)) : list (Z * Z) :=
  map (fun p => if fst p =? y then (y, v0) else p) l.

Lemma upd_app y v0 a b : upd y v0 (a ++ b) = upd y v0 a ++ upd y v0 b.
Proof. apply map_app. Qed.

Lemma upd_id y v0 l : (forall p, In p l -> fst p <> y) -> upd y v0 l = l.
Proof.
  induction l as [|p l IH]; intros H; [reflexivity|]. simpl.
  destruct (Z.eqb_spec (fst p) y); [exfalso; apply (H p); simpl; auto|]. f_equal. apply IH. intros; apply H; simpl; auto.
Qed.

Lemma upd_Srt y v0 l : Srt l -> Srt (upd y v0 l).
Proof.
  induction l as [|[k1 w1] l IH]; simpl; [auto|]. intros [Hl Hq]. split; [auto|].
  intros q Hin. unfold upd in Hin. apply in_map_iff in Hin as ([k2 w2] & <- & Hin).
  specialize (Hq _ Hin). simpl in *. destruct (Z.eqb_spec k1 y), (Z.eqb_spec k2 y); simpl in *; subst; lia.
Qed.

Lemma lk_upd k0 y v0 l : lk k0 (upd y v0 l) = match lk k0 l with Some w => Some (if y =? k0 then v0 else w) | None => None end.
Proof.
  induction l as [|[k1 w1] l IH]; simpl; [reflexivity|].
  destruct (Z.eqb_spec k1 y) as [->|]; simpl.
  - destruct (Z.eqb_spec y k0); [reflexivity|]. exact IH.
  - destruct (Z.eqb_spec k1 k0); [subst; destruct (Z.eqb_spec y k0); [lia|reflexivity]|exact IH].
Qed.

(* Where Sb's buggy arm fires: descending left while k < y, it stops at (y, vy). *)
Lemma stop_toList k0 v0 t0 y vy : Bst t0 -> spine_stop k0 t0 = Some (y, vy) ->
  toList (insb k0 v0 t0) = upd y v0 (toList t0) /\ Sf.find y t0 = Some vy /\ InT y t0 /\ y <= k0.
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [discriminate|]. intros (Hl & Hr & Bl & Br).
  destruct (Z.ltb_spec k0 k').
  - intros Hs. zdec. destruct (IHl Bl Hs) as (Ht & Hf & Hin & Hy).
    assert (y < k') by (rewrite ForallT_In in Hl; auto).
    rewrite balance_toList, Ht. simpl. rewrite upd_app. simpl. destruct (Z.eqb_spec k' y); [lia|].
    rewrite (upd_id y v0 (toList r)).
    + zdec. split; [reflexivity|]. split; [exact Hf|]. split; [auto|lia].
    + intros p Hp. pose proof (ForallT_toList _ _ _ Hr Hp). simpl in *. lia.
  - intros Hs. injection Hs as <- <-. zdec. simpl. rewrite upd_app. simpl. rewrite Z.eqb_refl.
    rewrite !upd_id.
    + split; [reflexivity|]. split; [zdec; reflexivity|]. split; auto.
    + intros p Hp. pose proof (ForallT_toList _ _ _ Hr Hp). simpl in *. lia.
    + intros p Hp. pose proof (ForallT_toList _ _ _ Hl Hp). simpl in *. lia.
Qed.

Lemma stop_None k0 v0 t0 : spine_stop k0 t0 = None -> insb k0 v0 t0 = ins k0 v0 t0.
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [reflexivity|].
  destruct (Z.ltb_spec k0 k'); [|discriminate]. intros Hs. zdec. rewrite IHl; auto.
Qed.

Lemma balance_id c l k0 v0 r : invc l -> invc r -> Sf.balance c l k0 v0 r = T c l k0 v0 r.
Proof.
  destruct c; [reflexivity|]. unfold Sf.balance. intros Hl Hr. des_trees; simpl in *; intuition.
Qed.

Lemma ins_found k0 v0 t0 : invc t0 -> Sf.find k0 t0 = Some v0 -> ins k0 v0 t0 = t0.
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [discriminate|]. intros (Cl & Cr & _).
  destruct (k0 <?? k'); [intros H; rewrite IHl, balance_id; auto|].
  destruct (k' <?? k0); [intros H; rewrite IHr, balance_id; auto|].
  intros H. injection H as ->. reflexivity.
Qed.

(* BUG SOUNDNESS: valid ∧ b ⇒ an InsertPost instance fails on Sb, at k or a key of t. *)
Theorem bug_soundness x : valid x -> member x = true ->
  exists k2, (k2 = x.(k) \/ InT k2 x.(t)) /\ SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some false.
Proof.
  intros Hv Hm. pose proof Hv as (Bt & _ & _)%valid_iff.
  unfold member in Hm. destruct (spine_stop x.(k) x.(t)) as [[y vy]|] eqn:Hs; [|discriminate].
  destruct (stop_toList x.(k) x.(v) x.(t) y vy Bt Hs) as (Ht & Hfy & Hin & Hyk).
  destruct (Z.eqb_spec y x.(k)) as [|Hne]; [discriminate|].
  assert (BU : Bst (insb x.(k) x.(v) x.(t))) by (apply Srt_Bst; rewrite Ht; apply upd_Srt, toList_Srt, Bt).
  assert (FU : forall k2, Sf.find k2 (Sb.insert x.(k) x.(v) x.(t)) =
     match Sf.find k2 x.(t) with Some w => Some (if y =? k2 then x.(v) else w) | None => None end).
  { intros k2. rewrite sb_insert, blacken_find, !find_lookup by auto. rewrite Ht, lk_upd. reflexivity. }
  rewrite lookup_find in Hm.
  destruct (Z.eqb_spec vy x.(v)) as [Hvy|Hvy].
  - exists x.(k). split; [auto|]. apply post_false; [exact Hv|]. rewrite Z.eqb_refl, FU.
    destruct (Z.eqb_spec y x.(k)); [lia|].
    destruct (Sf.find x.(k) x.(t)) as [vk|]; [|discriminate].
    simpl in Hm. rewrite ?Hvy, ?Z.eqb_refl in Hm. simpl in Hm. rewrite negb_true_iff, Z.eqb_neq in Hm. congruence.
  - exists y. split; [auto|]. apply post_false; [exact Hv|]. rewrite FU, Hfy, Z.eqb_refl.
    destruct (Z.eqb_spec x.(k) y); [lia|]. congruence.
Qed.

Lemma bug_soundness_k x : valid x -> member x = true -> exists k2, SpecSb.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some false.
Proof. intros Hv Hm. destruct (bug_soundness x Hv Hm) as (k2 & _ & H). eauto. Qed.

Theorem bug_soundness_P x : valid x -> member x = true -> ~ P_sb x.
Proof. intros Hv Hm [HP _]. destruct (bug_soundness x Hv Hm) as [k2 [_ H]]. exact (HP k2 H). Qed.

(* FIX SOUNDNESS: valid ∧ ¬b ⇒ Sb = Sf (validity used: Sf's re-insertion of an existing binding
   is the identity only on a tree without red-red). *)
Lemma fix_gen k0 v0 t0 : Bst t0 -> invc t0 ->
  match spine_stop k0 t0 with
  | None => True
  | Some (y, vy) => y = k0 \/ (vy = v0 /\ Sf.find k0 t0 = Some v0)
  end -> insb k0 v0 t0 = ins k0 v0 t0.
Proof.
  induction t0 as [|c l IHl k' v' r IHr]; simpl; [reflexivity|]. intros (Hl & Hr & Bl & Br) (Cl & Cr & Cc).
  destruct (Z.ltb_spec k0 k').
  - zdec. intros Hx. simpl in Hx. rewrite IHl; [reflexivity|auto|auto|].
    destruct (spine_stop k0 l) as [[y vy]|]; [|exact I].
    destruct Hx as [Hx|[Hvy Hf]]; [left; exact Hx|right; split; [exact Hvy|]]. zdec_in Hf. exact Hf.
  - intros Hx. simpl in Hx. destruct Hx as [->|[-> Hf]]; zdec; [reflexivity|].
    destruct (Z.ltb_spec k' k0); zdec; [|f_equal; lia].
    simpl in Hf. zdec_in Hf. rewrite ins_found by auto. rewrite balance_id; auto.
Qed.

Theorem fix_soundness x : valid x -> member x = false -> Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm. pose proof Hv as (Bt & _ & Ct)%valid_iff.
  rewrite sb_insert, insert_ins. f_equal. apply fix_gen; auto.
  unfold member in Hm. destruct (spine_stop x.(k) x.(t)) as [[y vy]|]; auto.
  destruct (Z.eqb_spec y x.(k)); [auto|right].
  rewrite lookup_find in Hm. destruct (Sf.find x.(k) x.(t)) as [vk|]; [|discriminate].
  rewrite orb_false_iff, !negb_false_iff, !Z.eqb_eq in Hm. destruct Hm; subst. auto.
Qed.
(* FIX CORRECTNESS: valid ∧ b ⇒ P on Sf (in fact on every valid input). *)
Theorem fix_correctness x : valid x -> member x = true ->
  (forall k2, SpecSf.prop_InsertPost x.(t) x.(k) k2 x.(v) = Some true) /\
  SpecSf.prop_InsertModel x.(t) x.(k) x.(v) = Some true.
Proof. intros Hv _. split; [intros k2; apply sf_InsertPost|apply sf_InsertModel]; auto. Qed.

Theorem fix_correctness_P x : valid x -> member x = true -> P_sf x.
Proof.
  intros Hv Hm. destruct (fix_correctness x Hv Hm) as [H1 H2].
  split; [intros k2; rewrite H1|rewrite H2]; discriminate.
Qed.

(* EXACT FOOTPRINT, r = ¬b. *)
Lemma prop_congr t0 k0 k2 v0 :
  Sb.insert k0 v0 t0 = Sf.insert k0 v0 t0 ->
  SpecSb.prop_InsertPost t0 k0 k2 v0 = SpecSf.prop_InsertPost t0 k0 k2 v0.
Proof. intros H. unfold SpecSb.prop_InsertPost, SpecSf.prop_InsertPost. rewrite H. reflexivity. Qed.

Theorem footprint_sound x : valid x -> member x = false ->
  Sb.insert x.(k) x.(v) x.(t) = Sf.insert x.(k) x.(v) x.(t).
Proof. intros Hv Hm. apply fix_soundness; auto. Qed.

Theorem footprint_exact x : valid x -> member x = true ->
  Sb.insert x.(k) x.(v) x.(t) <> Sf.insert x.(k) x.(v) x.(t).
Proof.
  intros Hv Hm Heq. destruct (bug_soundness_k x Hv Hm) as [k2 Hb].
  rewrite prop_congr in Hb by exact Heq.
  rewrite (proj1 (fix_correctness x Hv Hm) k2) in Hb. discriminate.
Qed.
