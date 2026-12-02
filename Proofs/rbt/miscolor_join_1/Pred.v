(* Translation of etna-rbt/miscolor_join_1/check/src/pred.rs (blind predicate; i32 -> Z).
   NON-LITERAL (syntax only): Rust's mutual join_hits / inner_hits (inner_hits's arm
   (a, T(R, b, ..)) recurses on (t1, b)) become one Fixpoint inner_hits on t1 with a nested fix
   on t2 and join_hits = top_hits || inner_hits inlined; inner_hits_eq states Rust's equation. *)
From Coq Require Import ZArith Bool Arith.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; t : Tree }.

Definition is_red (t : Tree) : bool := match t with T R _ _ _ _ => true | _ => false end.

Fixpoint join_red (t1 t2 : Tree) : bool :=
  match t1, t2 with
  | E, a => is_red a
  | a, E => is_red a
  | T R _ _ _ _, T R _ _ _ _ => true
  | T B a _ _ b, T B c _ _ d => join_red b c || is_red a || is_red d
  | _, T R _ _ _ _ => true
  | T R _ _ _ _, _ => true
  end.

Definition top_hits (t1 t2 : Tree) : bool :=
  match t1, t2 with T R _ _ _ b, T R c _ _ _ => join_red b c | _, _ => false end.

Fixpoint inner_hits (t1 t2 : Tree) {struct t1} : bool :=
  let fix inner (t2 : Tree) : bool :=
    match t1, t2 with
    | E, _ => false
    | _, E => false
    | T R _ _ _ b, T R c _ _ _ => top_hits b c || inner_hits b c
    | T B _ _ _ b, T B c _ _ _ => top_hits b c || inner_hits b c
    | _, T R b _ _ _ => top_hits t1 b || inner b
    | T R _ _ _ b, c => top_hits b c || inner_hits b c
    end in
  inner t2.

Definition join_hits (t1 t2 : Tree) : bool := top_hits t1 t2 || inner_hits t1 t2.

Lemma inner_hits_eq t1 t2 :
  inner_hits t1 t2 =
  match t1, t2 with
  | E, _ => false
  | _, E => false
  | T R _ _ _ b, T R c _ _ _ => join_hits b c
  | T B _ _ _ b, T B c _ _ _ => join_hits b c
  | a, T R b _ _ _ => join_hits a b
  | T R _ _ _ b, c => join_hits b c
  end.
Proof. destruct t1 as [|[] ? ? ? ?]; destruct t2 as [|[] ? ? ? ?]; reflexivity. Qed.

Fixpoint found_hits (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T _ a y _ b => if k <? y then found_hits k a else if y <? k then found_hits k b else join_hits a b
  end.

Definition below_root_hits (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T _ a y _ b => if k <? y then found_hits k a else if y <? k then found_hits k b else false
  end.

Definition root_inner_hits (k : Z) (t : Tree) : bool :=
  match t with E => false | T _ a y _ b => (k =? y) && inner_hits a b end.

Definition member (x : Input) : bool := below_root_hits x.(k) x.(t) || root_inner_hits x.(k) x.(t).
