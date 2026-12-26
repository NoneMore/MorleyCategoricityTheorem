# Explicit Parameters and the Constants-Language View

## Motivation

Model-theoretic arguments in this project cross two presentations of formulas with parameters:

- explicit parameters, `L.Formula (ι ⊕ α)` with an assignment `val : ι → M`;
- a constants-language presentation, `L[[ι]].Formula α`, where the parameter index `ι` is opaque.

The first presentation supports the operations used in model-theoretic arguments: combining
formulas, counting realizations, taking fibers, relabelling variables, and applying minimality
arguments.  The second is the natural presentation for compactness, elementary diagrams, complete
type spaces, and language maps between parameter expansions.

Mixing these presentations at call sites creates repeated syntactic and semantic conversions.  The
purpose of this plan is to fix one convention so that conversions are concentrated in a small,
reusable interface instead of being rederived in each blueprint node.

## Convention

Explicit parameters are the canonical semantic representation.  A formula with parameters from an
index type `ι` is written as `L.Formula (ι ⊕ α)`, with parameters on the left and free variables on
the right.  Its constants-language presentation is a view, not a second primary object:

```lean
Formula.constantsView : L.Formula (ι ⊕ α) → L[[ι]].Formula α
```

`constantsView` is Mathlib's `BoundedFormula.constantsVarsEquiv.symm`, so the two presentations are
inverse syntactically and need not be treated as separate formula languages.

When the actual parameter values do not matter, the constants-language view is the preferred
internal presentation:

- compactness and finite satisfiability;
- elementary diagrams and models of expanded theories;
- complete types and type spaces;
- transporting parameter sets along maps via `LHom.lhomWithConstantsMap`.

When parameters are used semantically, the explicit presentation is required:

- realization sets, definable families, fibers, and counting formulas;
- minimality and strong minimality;
- algebraic closure and pregeometry;
- any statement exported to downstream theory arguments.

## Interface Contract

The shared bridge lives in
[`ParameterFormula.lean`](../../MorleyCategoricityTheorem/ModelTheory/ParameterFormula.lean) and the
complete-type bridge in [`Types.lean`](../../MorleyCategoricityTheorem/ModelTheory/Types.lean).  It
consists of the following pieces.

- **Syntax:** `Formula.constantsView` is the canonical explicit-to-constants map.  `Formula.bindParam`
  remains the parameter-renaming variant; `unbindParam` is reserved for shrinking to the finite set
  of parameters that actually occur.
- **Realization:** `Formula.realize_constantsView` and
  `Formula.realizationSet_eq_ofPred_constantsView` identify realization of an explicit-parameter
  formula with realization of its constants-language view under the corresponding constants
  structure.
- **Parameter maps:** `Formula.realize_lhomWithConstantsMap_constantsView` states compatibility with
  language maps induced by renaming parameter indices.
- **Complete types:** `Theory.CompleteType.equivSentence_constantsView_mem_typeOf` identifies
  membership of the constants-language sentence in a complete type with realization of the
  underlying explicit-parameter formula.
- **Finite support:** `Formula.exists_fin_params` and `Formula.paramFinset` are tools for reducing a
  formula to the finitely many parameters it mentions; they do not replace the canonical
  presentation.

The interface should be extended near these declarations when another caller needs a new transport
lemma, rather than adding a one-off wrapper around a single theorem.

## Migration Rules

- New public statements about parameters should use `L.Formula (ι ⊕ α)` and explicit assignments.
- Constants-language formulas may appear in proofs and in compactness/type-space interfaces, but
  should be converted back before exposing a realization statement.
- When a theorem returns an elementary extension, prefer stating realization of explicit-parameter
  formulas at the induced parameter assignment.  The constants-language partial type used to
  construct the extension remains an implementation detail.
- Existing constants-language type-space APIs stay in place; explicit formulas enter them through
  the bridge lemmas above.
- `Formula.bindParam` and `Formula.unbindParam` are not dual canonical forms: `unbindParam` loses the
  parameter type to a finite support subtype.  Use `constantsView` and
  `BoundedFormula.constantsVarsEquiv` when a genuine bidirectional presentation change is needed.

## Scope

This plan governs formula-level parameter presentations and their realization/type membership
bridges.  It does not require rewriting the complete-type space library to explicit parameters, and
it does not introduce new bundled definable-set or pregeometry objects.  Those interfaces can
consume the explicit presentation when they are developed.
