(* Translation of etna-rbt/no_balance_insert_1/check/src/pred.rs (blind predicate; i32 -> Z).
   Literal (Rust's early `return false` becomes the first `if` arm). *)
From Coq Require Import ZArith Bool.
From RE.rbt.gen Require Import Base.
Local Open Scope Z_scope.

Record Input := { k : Z; v : Z; t : Tree }.

Fixpoint grows_red (k : Z) (t : Tree) : bool :=
  match t with
  | E => true
  | T R _ _ _ _ => false
  | T B a y _ b =>
      if k =? y then false
      else
        let c := if k <? y then a else b in
        match c with
        | T R ca cy _ cb => if k =? cy then false else if k <? cy then grows_red k ca else grows_red k cb
        | _ => false
        end
  end.

Fixpoint left_red_red (k : Z) (t : Tree) : bool :=
  match t with
  | E => false
  | T col a y _ b =>
      if k =? y then false
      else if y <? k then left_red_red k b
      else
        let here := match col, a with
                    | B, T R aa ay _ ab => if k =? ay then false else if k <? ay then grows_red k aa else grows_red k ab
                    | _, _ => false
                    end in
        here || left_red_red k a
  end.

Definition member (x : Input) : bool := left_red_red x.(k) x.(t).
