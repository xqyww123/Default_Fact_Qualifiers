(*  Title:      tests/default_fact_qualifiers_test.ML

The helpers shared by the tests of default_fact_qualifiers.
*)

(*qualifiers outermost first, each mandatory or not*)
fun qualified_binding quals base =
  fold_rev (fn (mandatory, q) => Binding.qualify mandatory q) quals (Binding.name base);

(*the context with these default qualifiers, each a name in its theory*)
fun qualified qs ctxt =
  Proof_Context.put_default_fact_qualifiers
    (map (Sign.full_bname (Proof_Context.theory_of ctxt)) qs) ctxt;

fun check name b = if b then () else error ("Failed check: " ^ name);
