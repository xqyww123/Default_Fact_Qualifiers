(* Checks of default fact qualifiers for type names.  The numbers are those of section 5 of
   ai-artifacts/TYPE_NAMES_PLAN.md.  Any failing check fails the build. *)

theory Type_Name_Test
  imports Main
begin

section \<open>The types under test\<close>

ML_file \<open>default_fact_qualifiers_test.ML\<close>

ML \<open>
val T = "Type_Name_Test";
(*only the name: a type without arity, as reading and printing need no more*)
fun add_type (quals, base) thy =
  Sign.add_type (Proof_Context.init_global thy) (qualified_binding quals base, 0, NoSyn) thy;
\<close>

setup \<open>
  fold add_type
   [([(true, "Q1")], "x"),
    ([(true, "Q1")], "z"),
    ([(true, "Q1")], "tr"),
    ([(true, "Q2")], "x"),
    ([(true, "Q2")], "y"),
    ([(true, "Q3"), (false, "R"), (true, "A"), (false, "G")], "x"),
    ([(false, "R"), (true, "A"), (false, "G")], "x"),
    ([(true, "Q")], "list"),
    ([(true, "Q")], "o")]
\<close>

ML \<open>
val plain = \<^context>;
fun name ctxt x = dest_Type_name (Syntax.read_typ ctxt x);
fun type_name ctxt x =
  dest_Type_name (Proof_Context.read_type_name {proper = true, strict = false} ctxt x);
(*the name the type is read as, the same by both readers*)
fun reads ctxt x = let val c = name ctxt x in check ("both readers: " ^ x) (type_name ctxt x = c); c end;
(*the error of reading a type, raised as Par_Exn by the parallel parse*)
fun error_of ctxt x =
  (case Exn.result (Syntax.read_typ ctxt) x of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Runtime.exn_message exn));
(*the type printed by three entry points, the same text by each*)
fun printed ctxt c =
  let
    val texts =
     [Proof_Context.extern_type ctxt c,
      Pretty.pure_string_of (Syntax.pretty_typ ctxt (Type (c, []))),
      Pretty.pure_string_of (Proof_Context.pretty_type ctxt c)];
  in check ("one text for " ^ c) (forall (fn s => s = hd texts) texts); hd texts end;
(*7: printed as the expected text, which the inner syntax parses back (no arity check: List.list)*)
fun prints ctxt c text =
  let val s = printed ctxt c in
    check ("prints " ^ c ^ " as " ^ quote s)
      (s = text andalso dest_Type_name (Syntax.parse_typ ctxt s) = c)
  end;
\<close>


section \<open>Reading and printing a name\<close>

ML \<open>
val q1 = qualified ["Q1"] plain;
val q12 = qualified ["Q1", "Q2"] plain;
val q2 = qualified ["Q2"] plain;

(*1: a hit*)
val _ = check "1" (reads q1 "x" = T ^ ".Q1.x");

(*2: the first qualifier wins; a name under the second only*)
val _ = check "2" (reads q12 "x" = T ^ ".Q1.x" andalso reads q12 "y" = T ^ ".Q2.y");

(*3: T.Q3.A.G.x is no name of T.Q3.R.A.G.x (R and G optional), but Q3.A.G.x is; without the
  shorter suffix, A.G.x would read T.R.A.G.x*)
val q3 = qualified ["Q3"] plain;
val _ = check "3" (reads q3 "A.G.x" = T ^ ".Q3.R.A.G.x");

(*4: the qualifier hides a type of the theory; that type prints by a name that reads back*)
val q = qualified ["Q"] plain;
val _ = check "4" (reads q "list" = T ^ ".Q.list" andalso type_name q "List.list" = \<^type_name>\<open>list\<close>);
val _ = prints q \<^type_name>\<open>list\<close> "List.list";
val _ = prints q (T ^ ".Q.list") "list";

(*6: an unknown name: the error of stock Isabelle*)
val _ = check "6" (is_some (error_of q12 "nosuch") andalso error_of q12 "nosuch" = error_of plain "nosuch");

(*7: printed names read back; without qualifiers stock printing*)
val _ = prints q1 (T ^ ".Q1.x") "x";
val _ = prints q12 (T ^ ".Q2.x") "Q2.x";
val _ = prints q12 (T ^ ".Q2.y") "y";
val _ = check "7 suffix" (name q3 (printed q3 (T ^ ".Q3.R.A.G.x")) = T ^ ".Q3.R.A.G.x");
val _ = check "7 stock"
  (forall (fn c => printed plain c = Name_Space.extern plain (Proof_Context.type_space plain) c)
    [T ^ ".Q1.x", T ^ ".Q.list", \<^type_name>\<open>list\<close>]);

(*8: a name that is a delimiter of the grammar does not read as a type name*)
val _ = check "8 keyword" (Syntax.is_keyword (Proof_Context.syntax_of q) "o");
val _ = prints q (T ^ ".Q.o") "Q.o";

(*9: type variables, and names_long*)
val _ = check "9" (Syntax.read_typ q1 "'a" = TFree ("'a", \<^sort>\<open>type\<close>));
val _ = check "9 names_long"
  (printed (Config.put Name_Space.names_long true q1) (T ^ ".Q1.x") = T ^ ".Q1.x");
\<close>


section \<open>In Isar text\<close>

text \<open>5: the context's own types come first: a type declared in the block, and the recursive
  occurrence of a datatype\<close>

context
begin

local_setup \<open>Local_Theory.map_contexts (K (qualified ["Q1"]))\<close>

typedecl x
datatype tr = L | N tr

ML \<open>
  val ctxt = \<^context>;
  val _ = check "5 typedecl" (name ctxt "x" = T ^ ".x");
  val _ = check "5 datatype"
    (Sign.the_const_type \<^theory> \<^const_name>\<open>N\<close> = Type (T ^ ".tr", []) --> Type (T ^ ".tr", []));
  val _ = check "5 antiquotation" (\<^type_name>\<open>z\<close> = T ^ ".Q1.z");
\<close>

end

end
