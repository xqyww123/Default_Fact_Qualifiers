(* Checks of default fact qualifiers.  The numbers are those of section 4 of
   ai-artifacts/DEFAULT_FACT_QUALIFIERS_PLAN.md.  Any failing check fails the build. *)

theory Default_Fact_Qualifiers_Test
  imports Main
begin

section \<open>The facts under test\<close>

text \<open>Fact number \<open>n\<close> states \<open>n = n\<close> on \<open>nat\<close>, so a fact is recognised by its statement.\<close>

ML_file \<open>default_fact_qualifiers_test.ML\<close>

ML \<open>
val T = "Default_Fact_Qualifiers_Test";

fun fact_no thy n =
  Thm.instantiate' [SOME \<^ctyp>\<open>nat\<close>]
    [SOME (Thm.global_cterm_of thy (HOLogic.mk_number \<^typ>\<open>nat\<close> n))] @{thm refl};

fun no_of th =
  snd (HOLogic.dest_number (fst (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of th)))));

fun note_fact (quals, base, n) thy =
  thy
  |> Global_Theory.note_thms "" ((qualified_binding quals base, []), [([fact_no thy n], [])])
  |> snd;
\<close>

setup \<open>
  fold note_fact
   [([(true, "Q1")], "foo", 1),
    ([(true, "Q2")], "foo", 2),
    ([(true, "Q2")], "bar", 3),
    ([], "baz", 4),
    ([(true, "Q1")], "baz", 5),
    ([(true, "Q1"), (true, "sub")], "x", 6),
    ([(true, "Q1")], "this", 7),
    ([(true, "Q1")], "assms", 8),
    ([(true, "Q1")], "that", 9),
    ([(true, "Q1")], "one", 10),
    ([(true, "Q2")], "one", 11),
    ([(true, "Q1")], "nothing", 12),
    ([(true, "Q1"), (false, "opt")], "y", 13),
    ([], "Q1", 14),
    ([], "nothing", 17),
    ([(true, "Q1"), (true, "P")], "y", 18),
    ([(true, "Q3"), (false, "R"), (true, "A"), (false, "G")], "foo", 19),
    ([(false, "R"), (true, "A"), (false, "G")], "foo", 20),
    ([(false, "O"), (true, "Q3"), (false, "G")], "bar", 21)] #>
  (fn thy =>
    Global_Theory.add_thms_dynamic
      (qualified_binding [(true, "Q1")] "dyn", fn _ => [fact_no thy 15]) thy)
\<close>

ML \<open>
fun get ctxt xname = no_of (the_single (Proof_Context.get_thms ctxt xname));
val resolve = Proof_Context.resolve_default_fact_qualifiers;

(*the name both printers give, as plain text: Pretty.string_of carries markup in a batch build*)
fun printed ctxt name =
  (case distinct (op =)
      [#2 (Proof_Context.markup_extern_fact ctxt name),
       Pretty.pure_string_of (Proof_Context.pretty_thm_name ctxt (name, 0))] of
    [xname] => xname
  | xnames => error ("The two printers disagree: " ^ commas_quote xnames));

(*fact T.name is printed as xname, and xname is read back as fact number n*)
fun check_printed ctxt name xname n =
  let val xname' = printed ctxt (T ^ "." ^ name) in
    check (name ^ " is printed as " ^ quote xname' ^ ", expected " ^ quote xname)
      (xname' = xname);
    check (quote xname ^ " is read back as fact " ^ string_of_int n) (get ctxt xname = n)
  end;
\<close>

ML \<open>val early = \<^context>\<close>  (*for check 11: a context older than fact Q1.late*)


section \<open>Reading a name\<close>

ML \<open>
val plain = \<^context>;
val q1 = qualified ["Q1"] plain;
val q12 = qualified ["Q1", "Q2"] plain;
val q21 = qualified ["Q2", "Q1"] plain;

(*1: a qualifier is tried*)
val _ = check "1" (get q1 "foo" = 1 andalso resolve q1 "foo" = T ^ ".Q1.foo");

(*2: the first qualifier with such a fact wins*)
val _ = check "2a" (get q12 "foo" = 1 andalso resolve q12 "foo" = T ^ ".Q1.foo");
val _ = check "2b" (get q21 "foo" = 2 andalso resolve q21 "foo" = T ^ ".Q2.foo");

(*3: a qualifier without such a fact is passed over*)
val _ = check "3" (get q12 "bar" = 3 andalso resolve q12 "bar" = T ^ ".Q2.bar");

(*4: no qualifier has such a fact*)
val _ = check "4"
  (Thm.eq_thm_prop (the_single (Proof_Context.get_thms q12 "refl"), @{thm HOL.refl}) andalso
    resolve q12 "refl" = "refl");

(*5: a qualifier hides a global fact of the same name*)
val _ = check "5" (get q1 "baz" = 5 andalso get q1 (T ^ ".baz") = 4 andalso get plain "baz" = 4);

(*6: a fact of the proof context itself comes first*)
val q1_local =
  q1 |> Proof_Context.note_thms "" ((Binding.name "foo", []), [([fact_no \<^theory> 100], [])]) |> snd;
val _ = check "6" (get q1_local "foo" = 100 andalso resolve q1_local "foo" = "foo");

(*6b: also under a name for which local.P.y is no name (10e of the plan of the other names)*)
val q1_local' =
  q1 |> Proof_Context.note_thms ""
    ((qualified_binding [(false, "a"), (false, "P")] "y", []),
      [([fact_no \<^theory> 101], [])]) |> snd;
val _ = check "6b" (get q1 "P.y" = 18 andalso get q1_local' "P.y" = 101);

(*7: a name with a qualifier of its own*)
val _ = check "7" (get q1 "sub.x" = 6);

(*8: a name that already carries the qualifier*)
val _ = check "8" (get q1 "Q2.foo" = 2 andalso get q12 "Q1.foo" = 1);

(*12: an unknown name gives the error of a context without qualifiers*)
fun error_of ctxt xname =
  (Proof_Context.get_thms ctxt xname; NONE) handle ERROR msg => SOME msg;
val _ = check "12"
  (is_some (error_of plain "foo") andalso is_some (error_of plain "nosuch") andalso
    error_of q12 "nosuch" = error_of plain "nosuch");

(*13: a dynamic fact*)
val _ = check "13" (get q1 "dyn" = 15);

(*15: T.Q3.A.G.foo is no name of T.Q3.R.A.G.foo (R and G optional), but Q3.A.G.foo is; without
  the shorter suffix, A.G.foo would read T.R.A.G.foo*)
val q3 = qualified ["Q3"] plain;
val _ = check "15" (get q3 "A.G.foo" = 19 andalso resolve q3 "A.G.foo" = "Q3.A.G.foo");

(*15b: Q3.G.bar reads T.O.Q3.G.bar (O and G optional), and T.Q3.G.bar is no name of it; without
  the check that the fact lies under T.Q3, G.bar would resolve to Q3.G.bar*)
val _ = check "15b" (get plain "Q3.G.bar" = 21 andalso resolve q3 "G.bar" = "G.bar");
\<close>


section \<open>Printing a name\<close>

ML \<open>
(*14: the printed name is read back as the same fact*)
val _ = check_printed plain "baz" "baz" 4;
val _ = check_printed plain "Q1.foo" "Q1.foo" 1;

val _ = check_printed q1 "baz" (T ^ ".baz") 4;  (*hidden by Q1.baz*)
val _ = check_printed q1 "Q1.baz" "baz" 5;
val _ = check_printed q1 "Q1.foo" "foo" 1;

val _ = check_printed q12 "Q1.one" "one" 10;
val _ = check_printed q12 "Q2.one" "Q2.one" 11;  (*"one" is read as Q1.one*)
val _ = check_printed q12 "Q1.sub.x" "sub.x" 6;
val _ = check_printed q12 "Q2.bar" "bar" 3;

val _ = check_printed q1_local "Q1.foo" "Q1.foo" 1;  (*"foo" is read as the local fact*)

val _ = check_printed (Config.put Name_Space.names_long true q1) "Q1.foo" (T ^ ".Q1.foo") 1;

(*14b: a fact whose name is a qualifier*)
val _ = check_printed q1 "Q1" "Q1" 14;

(*14c: "nothing" is not a name of a fact*)
val _ = check_printed q1 "Q1.nothing" "Q1.nothing" 12;
val _ = check_printed q1 "nothing" (T ^ ".nothing") 17;
val _ = check "14c" (resolve q1 "nothing" = "nothing" andalso null (Proof_Context.get_thms q1 "nothing"));

(*14d: a shortened name must be strictly shorter*)
val _ = check_printed plain "Q1.opt.y" "Q1.y" 13;
val _ = check_printed q1 "Q1.opt.y" "Q1.y" 13;

(*14e: the unnamed fact*)
val _ = check "14e"
  (Proof_Context.markup_extern_fact q1 "" = Proof_Context.markup_extern_fact plain "" andalso
    Pretty.pure_string_of (Proof_Context.pretty_thm_name q1 ("", 0)) =
    Pretty.pure_string_of (Proof_Context.pretty_thm_name plain ("", 0)));
\<close>


section \<open>A fact that the theory gains after the context was made\<close>

setup \<open>note_fact ([(true, "Q1")], "late", 16)\<close>

ML \<open>
(*11 and 14a*)
val early' = Proof_Context.transfer \<^theory> early;
val early_q1 = qualified ["Q1"] early';
val _ = check "11" (get early_q1 "late" = 16 andalso resolve early_q1 "late" = T ^ ".Q1.late");
val _ = check_printed early_q1 "Q1.late" "late" 16;
val _ = check_printed early' "Q1.late" "Q1.late" 16;
\<close>


section \<open>In Isar text\<close>

text \<open>
  A theory target stands in for a target that sets the qualifiers.  It parses the attributes of a
  lemma statement again in the background theory, which has no qualifiers, so no name below that
  needs a qualifier stands there.
\<close>

context
begin

local_setup \<open>Local_Theory.map_contexts (K (qualified ["Q1", "Q2"]))\<close>

(*9: selections, attributes and the places that take a fact.  The facts have no variables and no
  premises, so foo[symmetric] and sym[OF foo] stand for foo[of a] and foo[OF bar]; "unfolding" and
  "declare" read names as "using" and "lemmas" do.*)
lemma "(1::nat) = 1" by (rule foo)
lemma "(1::nat) = 1" by (rule foo(1))
lemma "(1::nat) = 1" by (rule foo[symmetric])
lemma "(1::nat) = 1" by (rule sym[OF foo])
lemma "(1::nat) = 1" using foo .
lemma "(1::nat) = 1" by (fact foo)
thm foo bar sub.x
ML \<open>val _ = check "9 thm" (no_of @{thm foo} = 1 andalso no_of @{thm bar} = 3)\<close>
lemmas foo' = foo
ML \<open>val _ = check "9 lemmas" (no_of @{thm foo'} = 1)\<close>

(*10: the qualifiers stay across commands, inside nested contexts and after them*)
definition "some_constant = (0::nat)"

lemma "(3::nat) = 3"
proof -
  have "(3::nat) = 3" by (rule bar)
  then show ?thesis .
qed

context
begin

lemma "(6::nat) = 6" by (rule sub.x)

end

lemma "(1::nat) = 1" by (rule foo)

(*6: facts of the proof context itself come first*)
lemma "(2::nat) = 2"
proof -
  have foo: "(2::nat) = 2" by simp
  show ?thesis by (rule foo)
qed

lemma "(20::nat) = 20"
proof -
  have "(20::nat) = 20" by simp
  from this show ?thesis .
qed

lemma assumes "P" shows "P" by (rule assms)

lemma "True"
proof -
  obtain n :: nat where "n = 5" by (rule that[of 5]) simp
  show ?thesis ..
qed

end

ML \<open>
(*10: no qualifiers after the block*)
val _ = check "10" (is_none (try (Proof_Context.get_thms \<^context>) "foo"));
\<close>

end
