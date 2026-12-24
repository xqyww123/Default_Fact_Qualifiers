# default_fact_qualifiers

A proof context can carry a list of *default fact qualifiers*. In such a context a fact may be
named without its qualifier: with the qualifiers `Group.group` and `Group.monoid`, the name `assoc`
is read as `Group.group.assoc` if that fact exists, otherwise as `Group.monoid.assoc`. The same
holds for the names of bundles, attributes, methods and types.

You need it when you implement a local theory target whose facts are stored as global facts under
a qualifier, and want its users to write the short names inside the target, including the facts of
its ancestors. Nothing is copied and no name is added to a name space: the qualifiers are tried
when a name is read.

This package changes Isabelle2026 only. It has no Isar syntax.

## The interface

```ML
Proof_Context.default_fact_qualifiers : Proof.context -> string list
Proof_Context.put_default_fact_qualifiers : string list -> Proof.context -> Proof.context
Proof_Context.resolve_default_fact_qualifiers : Proof.context -> xstring -> xstring

Proof_Context.check_entity :
  Context.generic -> 'a Name_Space.table -> xstring * Position.T -> string * 'a
Token.check_src_with :
  (Context.generic -> 'a Name_Space.table -> xstring * Position.T -> string * 'a) ->
  Proof.context -> (Proof.context -> 'a Name_Space.table) -> Token.src -> Token.src * 'a
```

`put_default_fact_qualifiers` replaces the whole list of the context it returns. Contexts made
from that context inherit the list; theories have none. Each element is one complete qualifier,
normally the full internal name prefix such as `Group.group`.

## How a name is read

With the qualifiers `q1`, ..., `qn`, the name `x` is read by the first of these that applies:

1. If `x` is a name of the proof context itself, it is what the context means by it: a fact of a
   proof (`assume`, `have`, `note`, `obtain`, `this`, `assms`, `that`, ...), or something that the
   context has declared (`named_theorems` in a block, the facts in the `uses` of a method).
2. For the first `qi` under which `x` names a fact, it is exactly what that name is in this
   context: `qi.x` if that names a fact; otherwise `s.x` for the longest shorter suffix `s` of
   `qi` such that `s.x` names a fact whose full name lies under `qi`.
3. Otherwise `x` is read as without this package, with the same error message if it is unknown.

The names of bundles, attributes and methods are read by the same rule. Names of the context itself
are here what its block has declared, and the parameters and the recursive name of a method that is
being defined with Eisbach. In a context with qualifiers, bundles of the theory can be named that
the theory got after the context was made, as facts can.

So an earlier qualifier hides a later one, and both hide a global fact of the same name; there is
no error or warning for that. Write `monoid.one_closed` or `HOL.refl` to get the hidden fact.

The shorter suffixes are needed because a qualifier is a full prefix with the theory name, and no
name that keeps the theory name drops an optional name component and keeps a later optional one.
In theory `T`, with the qualifier `T.Q`, the fact `T.Q.R.A.G.foo`, whose components `R` and `G`
are optional, has the name `Q.A.G.foo` but not `T.Q.A.G.foo`; so `A.G.foo` is read as
`Q.A.G.foo`.

`resolve_default_fact_qualifiers ctxt x` returns the name that these rules choose: `x` itself,
some `qi.x`, or some `s.x` as in rule 2. Code that interns fact names by itself (`Facts.intern`
on `Proof_Context.facts_of`) must pass each name through it first.

Type names are read by the same rule too. Names of the context itself are here the aliases that
its block has made, by type declarations and by `type_alias`, so a type declared in a block comes
before a type of the same name under a qualifier, and so does the recursive occurrence of a
datatype. Code that reads type names by itself must use `Proof_Context.check_type_name` or
`Proof_Context.read_type_name`, as inner syntax does; `Proof_Context.intern_type` and
`Sign.intern_type` do not know the qualifiers.

`check_entity` is `Name_Space.check` with these rules; code that looks up names of bundles,
attributes or methods by itself must use it. `check_src_with check` is `Token.check_src` with
`check` in the place of `Name_Space.check`.

## How a name is printed

`Proof_Context.markup_extern_fact` and `Proof_Context.pretty_thm_name`, and what prints through
them (`print_theorems`, the display of results, ...), print a name that is read back as the same
fact in this context:

| fact | printed as | because |
|---|---|---|
| `Group.group.inv_closed` | `inv_closed` | the qualifier is dropped |
| `Group.monoid.assoc` | `assoc` | no `Group.group.assoc` exists |
| `Group.monoid.one_closed` | `monoid.one_closed` | `one_closed` is `Group.group.one_closed` |
| `HOL.refl`, when `Group.group.refl` exists | `HOL.refl` | `refl` is `Group.group.refl` |

This holds in the default printing mode; `names_long` and `names_short` keep their meaning.
Code that prints through `Facts.extern`, `Name_Space.extern` or `Global_Theory.print_thm_name`
does not know the qualifiers and may still print a name that is read as another fact. Completion
does not know them either.
The names of bundles, attributes and methods are printed as without this package.

Type names are printed by the same rule: in the default printing mode, `Proof_Context.extern_type`,
`markup_type` and `pretty_type`, and the printing of types and terms, print a name that is read
back as the same type in this context.
Printing through `Name_Space.extern` on the type name space does not know the qualifiers.

## What a target that sets the qualifiers must do

- Put the qualifiers on the target context (in the target's `init`, or with
  `Local_Theory.map_contexts`). `Local_Theory.reset` goes back to the target context, so qualifiers
  put on the context of one command only are lost.
- Before storing a global copy of a fact with `Attrib.global_notes`, evaluate the attributes of the
  fact once in the context that carries the qualifiers (`Attrib.partial_evaluation`). The
  background theory has no qualifiers: a plain theory target parses the attributes of a lemma
  statement there again, and `lemma bar [OF foo]` fails if `foo` needs a qualifier. Names in the
  proof text are not affected.

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is
built on, are a tag of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/default_fact_qualifiers/<m>`, where `<m>` is the last number of the package's
version: version `2026.0.1` was made from `Isabelle2026/default_fact_qualifiers/1`.
