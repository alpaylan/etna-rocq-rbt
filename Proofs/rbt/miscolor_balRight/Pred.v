(* Translation of etna-rbt/miscolor_balRight/check/src/pred.rs (blind predicate; i32 -> Z). Literal. *)
From Coq Require Import ZArith Bool Arith.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; t : Tree }.

Definition is_red (t : Tree) : bool := match t with T R _ _ _ _ => true | _ => false end.
Definition is_black (t : Tree) : bool := match t with T B _ _ _ _ => true | _ => false end.
Definition has_red_child (t : Tree) : bool := match t with E => false | T _ a _ _ b => is_red a || is_red b end.

Fixpoint join_red (t1 t2 : Tree) : bool :=
  match t1, t2 with
  | E, a => is_red a
  | a, E => is_red a
  | T R _ _ _ _, T R _ _ _ _ => true
  | T B a _ _ b, T B c _ _ d => join_red b c || is_red a || is_red d
  | _, T R _ _ _ _ => true
  | T R _ _ _ _, _ => true
  end.

Fixpoint del_red (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T _ a y _ b =>
      if k <? y then (if is_black a then del_red k a || negb (is_black b) || has_red_child b else true)
      else if y <? k then (if is_black b then del_red k b || negb (is_black a) || has_red_child a else true)
      else join_red a b
  end.

Fixpoint hits_bal_right_case3 (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T _ a y _ b =>
      if k <? y then hits_bal_right_case3 k a
      else if y <? k then
        if is_black b && is_red a && negb (del_red k b) then true else hits_bal_right_case3 k b
      else false
  end.

Definition member (x : Input) : bool := hits_bal_right_case3 x.(k) x.(t).
