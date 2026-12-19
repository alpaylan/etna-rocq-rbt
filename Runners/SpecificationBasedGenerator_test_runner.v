From QuickChick Require Import QuickChick.

Set Warnings "-extraction-opaque-accessed,-extraction".

From RBT Require Import SpecificationBasedGenerator.

Axiom num_tests : nat. 
Extract Constant num_tests => "max_int".

Definition qctest_test_prop_InsertValid := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_InsertValid))) ++ "}")).
Definition qctest_test_prop_DeleteValid := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_DeleteValid))) ++ "}")).
Definition qctest_test_prop_InsertPost := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_InsertPost))) ++ "}")).
Definition qctest_test_prop_DeletePost := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_DeletePost))) ++ "}")).
Definition qctest_test_prop_InsertModel := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_InsertModel))) ++ "}")).
Definition qctest_test_prop_DeleteModel := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_DeleteModel))) ++ "}")).
Definition qctest_test_prop_InsertInsert := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_InsertInsert))) ++ "}")).
Definition qctest_test_prop_InsertDelete := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_InsertDelete))) ++ "}")).
Definition qctest_test_prop_DeleteInsert := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_DeleteInsert))) ++ "}")).
Definition qctest_test_prop_DeleteDelete := (fun _ : unit => print_extracted_coq_string ("{" ++ show (withTime(fun tt => (quickCheckWith (updMaxDiscard (updMaxSuccess (updAnalysis stdArgs true) num_tests) num_tests) test_prop_DeleteDelete))) ++ "}")).

Parameter OCamlString : Type.
Extract Constant OCamlString => "string".

Axiom qctest_map : OCamlString -> unit.
Extract Constant qctest_map => "
fun test_name ->
  let test_map = [
    (""InsertValid"", qctest_test_prop_InsertValid);
    (""DeleteValid"", qctest_test_prop_DeleteValid);
    (""InsertPost"", qctest_test_prop_InsertPost);
    (""DeletePost"", qctest_test_prop_DeletePost);
    (""InsertModel"", qctest_test_prop_InsertModel);
    (""DeleteModel"", qctest_test_prop_DeleteModel);
    (""InsertInsert"", qctest_test_prop_InsertInsert);
    (""InsertDelete"", qctest_test_prop_InsertDelete);
    (""DeleteInsert"", qctest_test_prop_DeleteInsert);
    (""DeleteDelete"", qctest_test_prop_DeleteDelete)
  ] in
  let test = List.assoc test_name test_map in
  test ()



(* The arguments of each property, in order. A failing case is printed by
   QuickChick as one line per argument; they are joined into one case below. *)
let arities = [
  (""InsertValid"", 3); (""DeleteValid"", 2);
  (""InsertPost"", 4); (""DeletePost"", 3);
  (""InsertModel"", 3); (""DeleteModel"", 2);
  (""InsertInsert"", 5); (""InsertDelete"", 4);
  (""DeleteInsert"", 4); (""DeleteDelete"", 3)
]

(* Run the test with stdout going to an unlinked temporary file, and return
   what it printed, line by line. *)
let capture_stdout run =
  flush stdout;
  let tmp = Filename.temp_file ""etna"" "".out"" in
  let fd = Unix.openfile tmp [Unix.O_RDWR; Unix.O_TRUNC] 0o600 in
  Sys.remove tmp;
  let saved = Unix.dup Unix.stdout in
  Unix.dup2 fd Unix.stdout;
  run (); flush stdout;
  Unix.dup2 saved Unix.stdout; Unix.close saved;
  ignore (Unix.lseek fd 0 Unix.SEEK_SET);
  let ic = Unix.in_channel_of_descr fd in
  let rec lines acc = match input_line ic with
    | l -> lines (l :: acc)
    | exception End_of_file -> List.rev acc in
  let ls = lines [] in
  close_in ic; ls

let starts_with prefix s =
  String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

let contains sub s =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* Report the result line with the failing case, the way `Replay` reads it,
   as its `counterexample`. *)
let () =
  let property = Sys.argv.(1) in
  let lines = capture_stdout (fun () -> property |> qctest_map) in
  let results, args = List.partition (starts_with ""{"") lines in
  let case = match List.assoc_opt property arities with
    | Some 1 -> List.filteri (fun i _ -> i < 1) args
    | Some n when List.length args >= n -> [ ""("" ^ String.concat "" "" (List.filteri (fun i _ -> i < n) args) ^ "")"" ]
    | _ -> [] in
  List.iter (fun r ->
    match case with
    | [c] when contains {|""status"": ""found_bug""|} r ->
      print_endline (String.sub r 0 (String.length r - 1) ^ {|, ""counterexample"": ""|} ^ c ^ {|""}|})
    | _ -> print_endline r) results
".


(* `--seed N` seeds QuickChick's random state, so that the same seed reproduces
   the same trial (the same number of tests and the same counterexample).
   Without it the state is seeded from the system, as before. *)
Extract Constant newRandomSeed => "
  (let rec seed_arg i =
     if i + 1 >= Array.length Sys.argv then None
     else if Sys.argv.(i) = ""--seed"" then Some (int_of_string Sys.argv.(i + 1))
     else seed_arg (i + 1) in
   match seed_arg 1 with
   | Some seed -> Random.State.make [| seed |]
   | None -> Random.State.make_self_init ())".



Extraction "SpecificationBasedGenerator_test_runner.ml" qctest_test_prop_InsertValid qctest_test_prop_DeleteValid qctest_test_prop_InsertPost qctest_test_prop_DeletePost qctest_test_prop_InsertModel qctest_test_prop_DeleteModel qctest_test_prop_InsertInsert qctest_test_prop_InsertDelete qctest_test_prop_DeleteInsert qctest_test_prop_DeleteDelete  qctest_map.
