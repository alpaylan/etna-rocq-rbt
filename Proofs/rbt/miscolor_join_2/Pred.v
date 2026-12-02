(* Translation of etna-rbt/miscolor_join_2/check/src/pred.rs (blind predicate; i32 -> Z).
   NON-LITERAL (syntax only): join_bad's arm (_, T(R, b, ..)) recurses on (t1, b), so join_bad
   is a Fixpoint on t1 with a nested fix on t2; join_bad_eq states Rust's equation. *)
From Coq Require Import ZArith Bool Arith.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; t : Tree }.

Definition is_red (t : Tree) : bool := match t with T R _ _ _ _ => true | _ => false end.

Fixpoint join_red (t1 t2 : Tree) : bool :=
  match t1, t2 with
  | E, _ => is_red t2
  | _, E => is_red t1
  | T B a _ _ b, T B c _ _ d => join_red b c || is_red a || is_red d
  | _, _ => true
  end.

Fixpoint join_bad (t1 t2 : Tree) {struct t1} : bool :=
  let fix inner (t2 : Tree) : bool :=
    match t1, t2 with
    | E, _ => false
    | _, E => false
    | T R _ _ _ b, T R c _ _ _ => join_bad b c
    | T B _ _ _ b, T B c _ _ _ => join_red b c || join_bad b c
    | _, T R b _ _ _ => inner b
    | T R _ _ _ b, _ => join_bad b t2
    end in
  inner t2.

Lemma join_bad_eq t1 t2 :
  join_bad t1 t2 =
  match t1, t2 with
  | E, _ => false
  | _, E => false
  | T R _ _ _ b, T R c _ _ _ => join_bad b c
  | T B _ _ _ b, T B c _ _ _ => join_red b c || join_bad b c
  | _, T R b _ _ _ => join_bad t1 b
  | T R _ _ _ b, _ => join_bad b t2
  end.
Proof. destruct t1 as [|[] ? ? ? ?]; destruct t2 as [|[] ? ? ? ?]; reflexivity. Qed.

Definition join_has_red_child (t1 t2 : Tree) : bool :=
  match t1, t2 with
  | E, T _ l _ _ r => is_red l || is_red r
  | E, E => false
  | T _ l _ _ r, E => is_red l || is_red r
  | T R _ _ _ _, T R _ _ _ _ => true
  | T B _ _ _ _, T B _ _ _ _ => false
  | _, T R b _ _ _ => join_red t1 b
  | T R _ _ _ b, _ => join_red b t2
  end.

Definition top_bad_repaired (l r : Tree) : bool :=
  match l, r with
  | T B a _ _ b, T B c _ _ d =>
      join_red b c && negb (join_bad b c) && negb (is_red a) && negb (is_red d) && negb (join_has_red_child b c)
  | _, _ => false
  end.

Fixpoint hits (k : Z) (t : Tree) (at_root : bool) : bool :=
  match t with
  | E => false
  | T _ l y _ r =>
      if k <? y then hits k l false
      else if y <? k then hits k r false
      else join_bad l r && negb (at_root && top_bad_repaired l r)
  end.

Definition member (x : Input) : bool := hits x.(k) x.(t) true.
