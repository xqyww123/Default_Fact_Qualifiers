(* Checks of default fact qualifiers for the names of bundles, attributes and methods.  The
   numbers are those of section 5 of ai-artifacts/BUNDLE_ATTRIBUTE_METHOD_NAMES_PLAN.md.  Any
   failing check fails the build. *)

theory Bundle_Attribute_Method_Test
  imports Main "HOL-Eisbach.Eisbach"
begin

section \<open>The names under test\<close>

definition z0 :: nat where "z0 = 0"

ML_file \<open>default_fact_qualifiers_test.ML\<close>

ML \<open>
val T = "Bundle_Attribute_Method_Test";

(*an attribute that turns an equation around, a method that always fails, a bundle that makes the
  definition of z0 a simp rule*)
fun add_bundle (quals, base) =
  Named_Target.theory_map
    (Bundle.bundle {open_bundle = false}
      (qualified_binding quals base, [(@{thms z0_def}, @{attributes [simp]})]) []);
fun add_names (quals, base) =
  let val b = qualified_binding quals base in
    Attrib.setup b (Scan.succeed (Thm.rule_attribute [] (K (fn th => th RS sym)))) "" #>
    Method.setup b (Scan.succeed (K Method.fail)) "" #>
    add_bundle (quals, base)
  end;

(*the internal name that a name is read as, by every function that reads one*)
val readers =
 [("bundle", fn ctxt => fn x => Bundle.check ctxt (x, Position.none)),
  ("attribute", fn ctxt => fn x => Attrib.check_name ctxt (x, Position.none)),
  ("attribute source", fn ctxt => fn x =>
    #1 (Token.name_of_src (Attrib.check_src ctxt (Token.make_src (x, Position.none) [])))),
  ("method", fn ctxt => fn x => Method.check_name ctxt (x, Position.none)),
  ("method source", fn ctxt => fn x =>
    #1 (Token.name_of_src (Method.check_src ctxt (Token.make_src (x, Position.none) []))))];

fun check_reads which name ctxt x y =
  readers |> List.app (fn (what, read) =>
    if which what then
      let val y' = read ctxt x in
        check (name ^ ": " ^ what ^ " " ^ quote x ^ " is read as " ^ quote y')
          (y' = T ^ "." ^ y)
      end
    else ());
val check_all = check_reads (K true);
val check_bundle = check_reads (fn what => what = "bundle");
val check_others = check_reads (fn what => what <> "bundle");

fun errors ctxt x =
  readers |> map (fn (_, read) => (read ctxt x; NONE) handle ERROR msg => SOME msg);
\<close>

setup \<open>
  fold add_names
   [([(true, "Q1")], "foo"),
    ([(true, "Q2")], "foo"),
    ([(true, "Q2")], "bar"),
    ([], "baz"),
    ([(true, "Q1")], "baz"),
    ([(true, "Q1")], "turn"),
    ([(true, "Q1")], "own1"),
    ([(true, "Q1")], "own2"),
    ([(true, "Q1")], "again")] #>
  Method.setup (qualified_binding [(true, "Q1")] "triv")
    (Scan.succeed (fn ctxt => SIMPLE_METHOD' (resolve_tac ctxt @{thms TrueI}))) "" #>
  add_bundle ([(true, "Q1")], "b") #>
  add_bundle ([(false, "P"), (true, "Q1")], "late2") #>
  (Global_Theory.note_thms ""
    ((qualified_binding [(true, "Q1")] "fact1", []), [(@{thms refl}, [])]) #> #2)
\<close>

ML \<open>
val cfg = Attrib.setup_config_bool (qualified_binding [(true, "Q1")] "cfg") (K false);
val early = \<^context>;  (*for check 7: a context older than the bundles Q1.late and Q1.late2*)
\<close>


section \<open>Reading a name\<close>

ML \<open>
val plain = \<^context>;
val q1 = qualified ["Q1"] plain;
val q12 = qualified ["Q1", "Q2"] plain;
val q21 = qualified ["Q2", "Q1"] plain;

(*1: a qualifier is tried*)
val _ = check_all "1" q1 "foo" "Q1.foo";

(*2: the first qualifier with such a name wins, one without it is passed over*)
val _ = check_all "2a" q12 "foo" "Q1.foo";
val _ = check_all "2b" q21 "foo" "Q2.foo";
val _ = check_all "2c" q12 "bar" "Q2.bar";

(*3: a qualifier hides a global name*)
val _ = check_all "3a" q1 "baz" "Q1.baz";
val _ = check_all "3b" q1 (T ^ ".baz") "baz";
val _ = check_all "3c" plain "baz" "baz";

(*4: a name that already carries a qualifier*)
val _ = check_all "4a" q1 "Q2.foo" "Q2.foo";
val _ = check_all "4b" q12 "Q1.foo" "Q1.foo";

(*5 and 6: an unknown name gives the error of a context without qualifiers*)
val _ = check "5" (errors q12 "nosuch" = errors plain "nosuch" andalso
  forall is_some (errors plain "nosuch"));
val _ = check "6" (forall is_some (errors plain "foo"));
\<close>


section \<open>Bundles that the theory gains after the context was made\<close>

setup \<open>add_bundle ([(true, "Q1")], "late") #> add_bundle ([(true, "Q1")], "late2")\<close>

ML \<open>
(*7*)
val early' = Proof_Context.transfer \<^theory> early;
val early_q1 = qualified ["Q1"] early';
val _ = check_bundle "7a" early_q1 "late" "Q1.late";
val _ = check_bundle "7b" early_q1 "Q1.late" "Q1.late";
val _ = check "7c" (length (Bundle.get early_q1 (T ^ ".Q1.late")) = 1);
val _ = check "7d" (is_some (hd (errors early' "Q1.late")));
val _ = check_bundle "7e" early_q1 "Q1.late2" "Q1.late2";
val _ = check_bundle "7f" (qualified ["Q1"] \<^context>) "Q1.late2" "Q1.late2";
\<close>


section \<open>In Isar text\<close>

text \<open>Without the bundle simp does not prove this.\<close>

ML \<open>
val _ = check "9 no simp rule"
  (is_none (try (fn () =>
    Goal.prove \<^context> [] [] \<^prop>\<open>z0 = 0\<close> (fn {context = ctxt, ...} =>
      full_simp_tac ctxt 1)) ()));
\<close>

context
begin

local_setup \<open>Local_Theory.map_contexts (K (qualified ["Q1", "Q2"]))\<close>

(*9: the places that take such a name*)
lemma includes b shows "z0 = 0" by simp

lemma "z0 = 0"
proof -
  include b
  show ?thesis by simp
qed

lemma "z0 = 0"
proof -
  show ?thesis including b by simp
qed

(*after the confined forms: the effect of unbundle and of declare stays*)
unbundle b
lemma "z0 = 0" by simp

lemma turned [turn]: "z0 = 0" by (rule z0_def)
lemma "0 = z0" by (rule turned)
lemmas turned' = z0_def [turn]
lemma "0 = z0" by (rule turned')
lemma "0 = z0" by (rule z0_def [turn])

ML \<open>val _ = check "9 no cfg" (not (Config.get \<^context> cfg))\<close>
declare [[cfg]]
ML \<open>val _ = check "9 cfg" (Config.get \<^context> cfg)\<close>

lemma True by triv
lemma True apply triv done
lemma True apply (rule TrueI | triv) done
ML \<open>val _ = check "9 antiquotations"
  (\<^method>\<open>triv\<close> = T ^ ".Q1.triv" andalso \<^bundle>\<open>b\<close> = T ^ ".Q1.b")\<close>

(*8: a bundle of the context itself comes first; its long name, which only the table of the theory
  has, is read as well*)
bundle foo = z0_def [simp]
ML \<open>
val _ = check "8" (Bundle.check \<^context> ("foo", Position.none) = "local.foo");
val _ = check_bundle "8 long name" \<^context> (T ^ ".foo") "foo";
\<close>

(*10a: so does an attribute or a method that the context has declared*)
attribute_setup own1 = \<open>Scan.succeed (Thm.rule_attribute [] (K I))\<close>
method_setup own1 = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD' (resolve_tac ctxt @{thms TrueI}))\<close>
private attribute_setup own2 = \<open>Scan.succeed (Thm.rule_attribute [] (K I))\<close>
private method_setup own2 =
  \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD' (resolve_tac ctxt @{thms TrueI}))\<close>
ML \<open>
val _ = check_others "10a" \<^context> "own1" "own1";
val _ = check_others "10a private" \<^context> "own2" "own2";
\<close>
lemma True by own1
lemma True by own2

(*10b: a method parameter*)
method use_it methods foo = foo
lemma True by (use_it \<open>rule TrueI\<close>)

(*10c: a recursive method.  The proof calls it by its long name, so that only the call in its body
  depends on the alias*)
method again = (rule TrueI | (rule conjI; again))
lemma "True \<and> (True \<and> True)" by Bundle_Attribute_Method_Test.again

(*10d: the facts of a method; Q1.fact1 is a fact*)
method with_facts uses fact1 = (rule fact1)
lemma True by (with_facts fact1: TrueI)

end

end
