/-
Copyright (c) 2026 NoneMore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NoneMore
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Semantics
public import MorleyCategoricityTheorem.ModelTheory.Syntax

/-!
# Additional First-Order Semantics

This file extends `Mathlib.ModelTheory.Semantics` with realization theorems for the constructors in
`MorleyCategoricityTheorem.ModelTheory.Syntax`. Its model-theoretic declarations are intended to
migrate directly to `Mathlib/ModelTheory/Semantics.lean`, near `Formula.realize_iExsUnique`.

For `φ : L.Formula (α ⊕ β)` and parameters `v : α → M`, the relevant fiber is the set
`φ.realizationSet v` of assignments `x : β → M` for which `φ.Realize (Sum.elim v x)` holds.

Variable layout matches the local syntax layer and Mathlib's `Formula.iExs` / `Formula.iExsUnique`:
free parameters are indexed by `α`, and the quantified tuple is indexed by a finite type `β`.

## Main results

- `FirstOrder.Language.Formula.realizationSet` and `FirstOrder.Language.Formula.realizationSet₁`:
  name the set of tuples realizing a formula once its parameter variables have been assigned, the
  unbundled companion of `Set.Definable`; `FirstOrder.Language.Formula.realizationSetIn` is the
  parameter-free variant with an explicit model variable. Membership, Boolean, relabelling, and
  unary shape-conversion lemmas for the new names are provided below; the cardinality
  characterizations that follow are stated through `realizationSet`.
- `FirstOrder.Language.Formula.realizationSet_fin_one_equiv` and
  `FirstOrder.Language.Formula.finOneRealizationsEquiv`: the subtype-level forms of the unary shape
  conversion, respectively with and without parameters, identifying a `Fin 1`-tuple with its only
  entry.
- `Set.image_fin_one_eq`: the set-level unary shape conversion.
- `FirstOrder.Language.Formula.realizationSet₁_sdiff`: the set difference of two unary realization
  sets is again a unary realization set, on the combined parameter type.
- `FirstOrder.Language.Formula.realize_iExsAtLeast_iff_exists_injective`: normalize realization of
  `iExsAtLeast` into an injective family `Fin n → (β → M)` of elements of the realization set
  `φ.realizationSet v`.
- `FirstOrder.Language.Formula.realize_iExsAtLeast`: characterize the lower-bound constructor by
  `(n : ℕ∞) ≤ (φ.realizationSet v).encard`.
- `FirstOrder.Language.Formula.realize_iExsAtMost`: characterize the upper-bound constructor by
  `(φ.realizationSet v).encard ≤ n`.
- `FirstOrder.Language.Formula.realize_iExsExactly`: characterize exact finite cardinality by
  `(φ.realizationSet v).encard = n`.
- `FirstOrder.Language.Formula.realize_existsExactlyLeft`: semantic theorem for the caller-facing
  variable order `Sum.elim x v`.
- `FirstOrder.Language.Formula.realize_existsRight`: characterize `existsRight` by existence of an
  assignment to the right variables.
- `FirstOrder.Language.Formula.realize_existsLeft`: the symmetric statement for `existsLeft`.
- `FirstOrder.Language.Formula.exists_fin_params` (and the `BoundedFormula` analogue): every formula
  over a parameter set is, up to realization, a substitution instance of a constant-free formula in
  finitely many extra variables.
- `FirstOrder.Language.BoundedFormula.realize_restrictFreeVar_iff`: realization of a bounded formula
  is unchanged by restricting its free variables to their finite set of occurrences, for an
  arbitrary ambient structure and an assignment factoring through a map out of the domain.
- `FirstOrder.Language.BoundedFormula.realize_iff_of_realize_fin`: two assignment families into
  `L`-structures that agree on all `Fin n`-indexed formulas agree on every bounded formula over an
  arbitrary type of free variables.
- `FirstOrder.Language.Formula.realize_bindParam`: realize a formula after binding left variables as
  parameters.
- `FirstOrder.Language.Formula.realize_unbindParam`: realize a formula after unbinding parameters
  back to free variables.
- `FirstOrder.Language.Formula.realize_bind_unbind`: unbinding the parameters of a formula and
  rebinding them along an interpretation-preserving map is semantically the identity.
- `FirstOrder.Language.LEquiv.onTheory_completeTheory_eq_iff`: a language equivalence carries the
  complete theory of one structure onto that of another exactly when it preserves satisfaction of
  all sentences.
- `FirstOrder.Language.LHom.realize_onSentence_equivSentence`: renaming parameters along a map of
  parameter sets commutes with `Formula.equivSentence`, identifying satisfaction of the translated
  sentence in the constant expansion with realization of the original base-language formula.

## Proof outline

First unfold only the new formula constructors and simplify with the existing realization theorems
for indexed existential quantification, finite conjunctions, relabeling, equality, negation, and
conjunction. Convert pairwise coordinate inequality into injectivity of the candidate family.

Then isolate the set-theoretic step in a pure helper relating an injection from `Fin n` into a set
to a lower bound on its extended cardinality. Search `Mathlib.Data.Set.Card` and the `ENat` API
before filling this helper. If Mathlib lacks it, a generally stated helper should migrate to the
appropriate cardinality file rather than into `Mathlib.ModelTheory.Semantics`.

The public cardinality characterizations are tagged with `@[simp]`. The injective-family normal form
is an intermediate theorem and is not a simp lemma.

## Boundary cases

- Exact cardinality zero is equivalent to having no realizing `β`-tuple.
- Exact cardinality one is semantically equivalent to `Formula.iExsUnique`.
- Having at most `n` realizations rules out `n + 1` pairwise distinct realizations.
- The statements remain correct when `β` is empty or when `n = 0`.

This module must not import `Mathlib.ModelTheory.ElementaryMaps`; those applications belong to the
corresponding local extension of `ElementaryMaps`.
-/

@[expose] public section

universe u v u' v' w w'

open Function Set

namespace Set

/-- An injection `Fin n → α` into a set is equivalent to a lower bound of `n` on its extended
cardinality.

This is pure set-cardinality scaffolding for the semantic theorems below. Prefer an existing Mathlib
lemma if one is available; otherwise migrate a general form to `Mathlib.Data.Set.Card`. -/
theorem le_encard_iff_exists_injection_fin {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ Injective f := by
  constructor
  · intro h
    obtain ⟨t, hts, hte⟩ := exists_subset_encard_eq h
    let := (finite_of_encard_eq_coe hte).fintype
    let e := Fintype.equivFinOfCardEq <| ENat.natCast_inj.mp <| (coe_fintypeCard t).trans hte
    exact ⟨Subtype.val ∘ e.symm, fun i ↦ hts (e.symm i).2,
      (Equiv.injective_comp e.symm Subtype.val).mpr Subtype.val_injective⟩
  · rintro ⟨f, hf, hfi⟩
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ENat.card_coe_set_eq] using ENat.card_le_card_of_injective
        (f := fun i : Fin n ↦ ⟨f i, hf i⟩) (fun _ _ hi ↦ hfi (Subtype.ext_iff.mp hi))

/-- Identify unary tuples with the image of their single entry. -/
theorem image_fin_one_eq {M : Type w} (s : Set M) :
    (fun x : M => fun _ : Fin 1 => x) '' s = {x : Fin 1 → M | x 0 ∈ s} := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨x 0, hx, funext fun i => by rw [Fin.eq_zero i]⟩

end Set

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} {α β : Type*} {M : Type w}

namespace Formula

variable [L.Structure M]

section RealizationSet

variable {β' : Type*}

/-- `φ.realizationSet a` is the set of `β`-tuples realizing `φ` when the `α`-variables are assigned
the parameter tuple `a`.

This is the unbundled companion of `Set.Definable`: the witnessing formula of a definable set is
exactly the formula whose realization set it is.  Keeping the object a plain `Set` lets images,
preimages, `Set.encard`, and `Cardinal.mk` apply directly; the Boolean-algebra structure itself
stays in Mathlib's `L.DefinableSet`. -/
def realizationSet (φ : L.Formula (α ⊕ β)) (a : α → M) : Set (β → M) :=
  {x | φ.Realize (Sum.elim a x)}

@[simp]
theorem mem_realizationSet {φ : L.Formula (α ⊕ β)} {a : α → M} {x : β → M} :
    x ∈ φ.realizationSet a ↔ φ.Realize (Sum.elim a x) :=
  Iff.rfl

/-- `φ.realizationSetIn M` is the set of `β`-tuples of `M` realizing the parameter-free formula
`φ`.

Unlike `Formula.realizationSet`, there is no parameter tuple from which the model could be
inferred, so `M` is an explicit argument. -/
def realizationSetIn (φ : L.Formula β) (M : Type w) [L.Structure M] : Set (β → M) :=
  {x | φ.Realize x}

@[simp]
theorem mem_realizationSetIn (φ : L.Formula β) (M : Type w) [L.Structure M] {x : β → M} :
    x ∈ φ.realizationSetIn M ↔ φ.Realize x :=
  Iff.rfl

/-- The unary realization set: the elements of `M` realizing `φ` when the `α`-variables are assigned
the parameter tuple `a`. -/
def realizationSet₁ (φ : L.Formula (α ⊕ Fin 1)) (a : α → M) : Set M :=
  {x | φ.Realize (Sum.elim a (fun _ : Fin 1 => x))}

@[simp]
theorem mem_realizationSet₁ {φ : L.Formula (α ⊕ Fin 1)} {a : α → M} {x : M} :
    x ∈ φ.realizationSet₁ a ↔ φ.Realize (Sum.elim a (fun _ : Fin 1 => x)) :=
  Iff.rfl

/-- The `Fin 1`-indexed realization set is the image of the unary one under the canonical
identification of `M` with `Fin 1 → M`. -/
theorem realizationSet_fin_one_image (φ : L.Formula (α ⊕ Fin 1)) (a : α → M) :
    φ.realizationSet a = (fun x : M => fun _ : Fin 1 => x) '' φ.realizationSet₁ a := by
  ext x
  constructor
  · intro hx
    have hx' : (fun _ : Fin 1 => x 0) = x :=
      funext fun i => by simp [Fin.eq_zero i]
    exact ⟨x 0, by rwa [mem_realizationSet₁, hx'], hx'⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

/-- The `Fin 1`-indexed realization set is equivalent to the unary realization set, by identifying a
`Fin 1`-tuple with its only entry.

This strengthens `realizationSet_fin_one_image` from an equality of sets to an equivalence of the
subtypes, which also yields equality of their extended and cardinal cardinalities;
`finOneRealizationsEquiv` is the parameter-free companion. -/
def realizationSet_fin_one_equiv (φ : L.Formula (α ⊕ Fin 1)) (a : α → M) :
    φ.realizationSet a ≃ φ.realizationSet₁ a :=
  ((Equiv.funUnique (Fin 1) M).symm.subtypeEquiv fun _ => Iff.rfl).symm

/-- The `Fin 1`-indexed and unary realization sets are infinite simultaneously. -/
theorem infinite_realizationSet_fin_one_iff (φ : L.Formula (α ⊕ Fin 1)) (a : α → M) :
    (φ.realizationSet a).Infinite ↔ (φ.realizationSet₁ a).Infinite := by
  rw [← Set.infinite_coe_iff, ← Set.infinite_coe_iff]
  exact (realizationSet_fin_one_equiv φ a).infinite_iff

/-- The parameter-free form of the unary shape conversion: the `Fin 1`-indexed realization set of a
formula is equivalent to the set of its unary realizations, by identifying a `Fin 1`-tuple with its
only entry.

This is the subtype-level companion of `realizationSet_fin_one_image` and
`infinite_realizationSet_fin_one_iff`; the identification is `Equiv.funUnique (Fin 1) M`.  A
parameter-free formula has no `realizationSet₁` shape, so the unary side stays a set-builder. -/
def finOneRealizationsEquiv (φ : L.Formula (Fin 1)) :
    φ.realizationSetIn M ≃ {x : M | φ.Realize fun _ ↦ x} := by
  refine (Equiv.funUnique (Fin 1) M).subtypeEquiv ?_
  intro v
  simp
  congr!

/-- Two realization sets are equal as soon as the two formulas realize the same tuples after their
respective parameter assignments. -/
theorem realizationSet_congr {φ ψ : L.Formula (α ⊕ β)} {a b : α → M}
    (h : ∀ x : β → M, φ.Realize (Sum.elim a x) ↔ ψ.Realize (Sum.elim b x)) :
    φ.realizationSet a = ψ.realizationSet b :=
  Set.ext h

@[simp]
theorem realizationSet_top (a : α → M) :
    (⊤ : L.Formula (α ⊕ β)).realizationSet a = Set.univ := by
  ext x
  simp

@[simp]
theorem realizationSet_bot (a : α → M) :
    (⊥ : L.Formula (α ⊕ β)).realizationSet a = ∅ := by
  ext x
  simp

@[simp]
theorem realizationSet_inf (φ ψ : L.Formula (α ⊕ β)) (a : α → M) :
    (φ ⊓ ψ).realizationSet a = φ.realizationSet a ∩ ψ.realizationSet a := by
  ext x
  simp

@[simp]
theorem realizationSet_sup (φ ψ : L.Formula (α ⊕ β)) (a : α → M) :
    (φ ⊔ ψ).realizationSet a = φ.realizationSet a ∪ ψ.realizationSet a := by
  ext x
  simp

/-- Negation of a formula corresponds to complement of its realization set.  Mathlib has no `Compl`
instance on `Formula`, so this is stated with `Formula.not` rather than with `ᶜ`. -/
@[simp]
theorem realizationSet_not (φ : L.Formula (α ⊕ β)) (a : α → M) :
    φ.not.realizationSet a = (φ.realizationSet a)ᶜ := by
  ext x
  simp

/-- Implication of formulas corresponds to the set-theoretic implication `sᶜ ∪ t`. -/
@[simp]
theorem realizationSet_imp (φ ψ : L.Formula (α ⊕ β)) (a : α → M) :
    (φ.imp ψ).realizationSet a = (φ.realizationSet a)ᶜ ∪ ψ.realizationSet a := by
  ext x
  simp [imp_iff_not_or]

/-- Relabelling the realized variables of a formula precomposes the realization set with the
corresponding reindexing. -/
theorem realizationSet_relabel (φ : L.Formula (α ⊕ β)) (a : α → M) (f : β → β') :
    (φ.relabel (Sum.map id f)).realizationSet a =
      (fun x : β' → M => x ∘ f) ⁻¹' φ.realizationSet a := by
  ext x
  simp only [mem_realizationSet, Set.mem_preimage, Formula.realize_relabel, Sum.elim_comp_map,
    Function.comp_id]

/-- Relabelling the parameter variables of a unary formula precomposes the parameter assignment.

This is the parameter-variable counterpart of `realizationSet_relabel`. -/
theorem realizationSet₁_relabel_params {α' : Type*} (φ : L.Formula (α ⊕ Fin 1)) (a : α' → M)
    (g : α → α') :
    (φ.relabel (Sum.map g id)).realizationSet₁ a = φ.realizationSet₁ (a ∘ g) := by
  ext x
  simp only [mem_realizationSet₁, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]

/-- Conjunction of unary formulas intersects their realization sets. -/
@[simp]
theorem realizationSet₁_inf (φ ψ : L.Formula (α ⊕ Fin 1)) (a : α → M) :
    (φ ⊓ ψ).realizationSet₁ a = φ.realizationSet₁ a ∩ ψ.realizationSet₁ a := by
  ext x
  simp

/-- Negation of a unary formula complements its realization set. -/
@[simp]
theorem realizationSet₁_not (φ : L.Formula (α ⊕ Fin 1)) (a : α → M) :
    φ.not.realizationSet₁ a = (φ.realizationSet₁ a)ᶜ := by
  ext x
  simp

/-- The set difference of two unary realization sets is the unary realization set of the conjunction
of the first formula with the negated second, on the combined parameter type.

This is a corollary of the atomic Boolean lemmas `realizationSet₁_inf` and `realizationSet₁_not`
together with the parameter relabelling lemma `realizationSet₁_relabel_params`. -/
theorem realizationSet₁_sdiff {γ₁ γ₂ : Type*}
    (φ : L.Formula (γ₁ ⊕ Fin 1)) (ψ : L.Formula (γ₂ ⊕ Fin 1)) (p : γ₁ → M) (q : γ₂ → M) :
    ((Formula.relabel (Sum.map Sum.inl id) φ) ⊓
        (Formula.relabel (Sum.map Sum.inr id) ψ).not).realizationSet₁ (Sum.elim p q) =
      φ.realizationSet₁ p \ ψ.realizationSet₁ q := by
  rw [Set.sdiff_eq, realizationSet₁_inf, realizationSet₁_not,
    realizationSet₁_relabel_params, realizationSet₁_relabel_params]
  rfl

end RealizationSet

/-- Realization of `iExsAtLeast` is equivalent to the existence of an injective family of `n`
pairwise distinct elements of the realization set `φ.realizationSet v`. -/
theorem realize_iExsAtLeast_iff_exists_injective [Finite β]
    (φ : L.Formula (α ⊕ β)) (v : α → M) (n : ℕ) :
    (φ.iExsAtLeast β n).Realize v ↔
      ∃ f : Fin n → (β → M), (∀ i, f i ∈ φ.realizationSet v) ∧ Injective f := by
  simp [iExsAtLeast]
  refine (Equiv.curry (Fin n) β M).exists_congr fun u ↦ and_congr ?_ ?_
  · refine forall_congr' fun i ↦ iff_of_eq <| congrArg φ.Realize ?_
    funext x
    cases x <;> rfl
  · rw [Function.injective_iff_pairwise_ne]
    simp [Pairwise, funext_iff, Function.onFun]

/-- The lower-bound constructor asserts that the realization set has extended cardinality at least
`n`. -/
@[simp]
theorem realize_iExsAtLeast [Finite β] (φ : L.Formula (α ⊕ β)) (v : α → M) (n : ℕ) :
    (φ.iExsAtLeast β n).Realize v ↔
      (n : ℕ∞) ≤ (φ.realizationSet v).encard := by
  rw [realize_iExsAtLeast_iff_exists_injective]
  exact Iff.symm (le_encard_iff_exists_injection_fin _ _)

/-- The upper-bound constructor asserts that the realization set has extended cardinality at most
`n`. -/
@[simp]
theorem realize_iExsAtMost [Finite β] (φ : L.Formula (α ⊕ β)) (v : α → M) (n : ℕ) :
    (φ.iExsAtMost β n).Realize v ↔
      (φ.realizationSet v).encard ≤ n := by
  simpa [iExsAtMost] using ENat.lt_natCast_add_one_iff

/-- Exact finite cardinality of the realization set. -/
@[simp]
theorem realize_iExsExactly [Finite β] (φ : L.Formula (α ⊕ β)) (v : α → M) (n : ℕ) :
    (φ.iExsExactly β n).Realize v ↔
      (φ.realizationSet v).encard = n := by
  simpa [iExsExactly] using Iff.symm ge_antisymm_iff

/-- Semantic characterization of `existsExactlyLeft` in the caller-facing variable order
`β ⊕ α`, where free parameters are on the right. -/
@[simp]
theorem realize_existsExactlyLeft [Finite β] (φ : L.Formula (β ⊕ α)) (v : α → M) (n : ℕ) :
    (φ.existsExactlyLeft n).Realize v ↔
      {x : β → M | φ.Realize (Sum.elim x v)}.encard = n := by
  simp [existsExactlyLeft, realizationSet]

/-- `existsRight` realizes exactly when some assignment to the right variables realizes `φ`.

The `[Nonempty M]` hypothesis is needed to extend a witness on the free right variables of `φ` to a
total assignment on `β`. -/
@[simp]
theorem realize_existsRight [DecidableEq α] [DecidableEq β] [Nonempty M]
    (φ : L.Formula (α ⊕ β)) (v : α → M) :
    (φ.existsRight).Realize v ↔ ∃ x : β → M, φ.Realize (Sum.elim v x) := by
  simp only [existsRight, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨x, hx⟩
    let y : β → M := fun b =>
      if h : b ∈ φ.freeVarFinset.toRight then x ⟨b, h⟩ else Classical.choice ‹Nonempty M›
    exact ⟨y, (BoundedFormula.realize_restrictFreeVar (Sum.elim v y) (by grind)).mp hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun b ↦ y b,
      (BoundedFormula.realize_restrictFreeVar (Sum.elim v y) (by grind)).mpr hy⟩

/-- `existsLeft` realizes exactly when some assignment to the left variables realizes `φ`.

This is the left-handed counterpart of `realize_existsRight`; the `[Nonempty M]` hypothesis is
needed to extend the witness to a total assignment on `α`. -/
@[simp]
theorem realize_existsLeft [DecidableEq α] [DecidableEq β] [Nonempty M]
    (φ : L.Formula (α ⊕ β)) (v : β → M) :
    (φ.existsLeft).Realize v ↔ ∃ x : α → M, φ.Realize (Sum.elim x v) := by
  rw [existsLeft, realize_existsRight]
  simp only [Formula.realize_relabel]
  refine exists_congr fun x ↦ iff_of_eq <| congrArg φ.Realize ?_
  funext z
  cases z <;> rfl

/-- Realization of `bindParam`: binding the left variables as parameters is equivalent to
interpreting those variables by the corresponding constants. -/
theorem realize_bindParam {γ : Type*} [L[[γ]].Structure M]
    [(L.lhomWithConstants γ).IsExpansionOn M]
    (φ : L.Formula (β ⊕ α)) (b : β → γ) (v : α → M) :
    (φ.bindParam b).Realize v ↔
      φ.Realize (Sum.elim (fun x => (L.con (b x) : M)) v) := by
  rw [bindParam, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    _root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel,
    Sum.elim_comp_map, Function.comp_id, Function.comp_def]

/-- Realization of `unbindParam`: unbinding parameters back to free variables is equivalent to the
original formula, provided the new left variables are interpreted as the corresponding constants. -/
theorem realize_unbindParam {γ : Type*} [DecidableEq (γ ⊕ α)] [L[[γ]].Structure M]
    [(L.lhomWithConstants γ).IsExpansionOn M]
    (φ : L[[γ]].Formula α) {v₁ : φ.paramFinset → M} {v₂ : α → M}
    (hv : ∀ c : φ.paramFinset, v₁ c = (L.con c.1 : M)) :
    (unbindParam φ).Realize (Sum.elim v₁ v₂) ↔ φ.Realize v₂ := by
  rw [unbindParam, Formula.realize_relabel, Formula.Realize,
    BoundedFormula.realize_restrictFreeVar (Sum.elim (fun c : γ => (L.con c : M)) v₂)
      (by rintro ⟨_ | _, _⟩ <;> simp [hv]),
    BoundedFormula.realize_constantsVarsEquiv, Formula.Realize]

/-- Realization of `unbindParam` followed by `bindParam`: unbinding the finite parameters of a
formula and rebinding them along a map that preserves their interpretation does not change the
realization relation.

This is the semantic justification for replacing the parameter set of a formula by a smaller one
that still contains all parameters occurring in it: the map `b` sends each occurring parameter to an
element of the new parameter type `δ` interpreted by the same element of `M`. -/
theorem realize_bind_unbind {γ δ : Type*} [DecidableEq (γ ⊕ α)]
    [L[[γ]].Structure M] [L[[δ]].Structure M]
    [(L.lhomWithConstants γ).IsExpansionOn M] [(L.lhomWithConstants δ).IsExpansionOn M]
    (φ : L[[γ]].Formula α) (b : φ.paramFinset → δ)
    (hb : ∀ c : φ.paramFinset, (L.con (b c) : M) = (L.con c.1 : M)) (v : α → M) :
    ((φ.unbindParam).bindParam b).Realize v ↔ φ.Realize v :=
  (realize_bindParam φ.unbindParam b v).trans (realize_unbindParam φ hb)

section BoundaryCases

/-- Exact cardinality zero means there is no realizing `β`-tuple. -/
theorem realize_iExsExactly_zero [Finite β] (φ : L.Formula (α ⊕ β)) (v : α → M) :
    (φ.iExsExactly β 0).Realize v ↔ ¬∃ x : β → M, φ.Realize (Sum.elim v x) := by
  simp only [realize_iExsExactly, Nat.cast_zero, Set.encard_eq_zero, not_exists]
  exact Set.eq_empty_iff_forall_notMem

/-- Exact cardinality one is semantically equivalent to unique existence. -/
theorem realize_iExsExactly_one_iff_iExsUnique [Finite β]
    (φ : L.Formula (α ⊕ β)) (v : α → M) :
    (φ.iExsExactly β 1).Realize v ↔ (φ.iExsUnique β).Realize v := by
  simp [realize_iExsUnique, Set.encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hmem := Set.ext_iff.mp hx
    exact ⟨x, (hmem x).2 rfl, fun y hy ↦ (hmem y).1 hy⟩
  · rintro ⟨x, hx, hunique⟩
    exact ⟨x, Set.ext fun y ↦ ⟨hunique y, fun hy ↦ hy ▸ hx⟩⟩

/-- Having at most `n` realizations is the negation of having at least `n + 1` realizations. -/
theorem realize_iExsAtMost_iff_not_iExsAtLeast_succ [Finite β]
    (φ : L.Formula (α ⊕ β)) (v : α → M) (n : ℕ) :
    (φ.iExsAtMost β n).Realize v ↔ ¬(φ.iExsAtLeast β (n + 1)).Realize v := by
  simpa using Iff.symm ENat.lt_natCast_add_one_iff

/-- Having at most `n` realizations rules out any injective family of `n + 1` elements of the
realization set. -/
theorem realize_iExsAtMost_iff_not_exists_injection [Finite β]
    (φ : L.Formula (α ⊕ β)) (v : α → M) (n : ℕ) :
    (φ.iExsAtMost β n).Realize v ↔
      ¬∃ f : Fin (n + 1) → (β → M),
        (∀ i, f i ∈ φ.realizationSet v) ∧ Injective f := by
  simpa only [realize_iExsAtMost_iff_not_iExsAtLeast_succ] using
    not_congr (realize_iExsAtLeast_iff_exists_injective φ v (n + 1))

end BoundaryCases

end Formula

namespace BoundedFormula

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Every bounded formula over a parameter set is, up to realization, a substitution instance of a
constant-free bounded formula in finitely many extra variables. -/
lemma exists_fin_params {α : Type*} {B : Set M} {k : ℕ} (φ : (L[[B]]).BoundedFormula α k) :
    ∃ n : ℕ, ∃ b : Fin n → B, ∃ φ' : L.BoundedFormula (α ⊕ Fin n) k,
      ∀ v : α → M, ∀ xs : Fin k → M,
        φ.Realize v xs ↔ φ'.Realize (Sum.elim v (fun i => (b i : M))) xs := by
  classical
  let φ₀ : L.BoundedFormula (B ⊕ α) k := BoundedFormula.constantsVarsEquiv φ
  let S : Finset B := φ₀.freeVarFinset.toLeft
  let n : ℕ := S.card
  let e : S ≃ Fin n := Finset.equivFin S
  let b : Fin n → B := fun i => (e.symm i : B)
  let f : φ₀.freeVarFinset → (α ⊕ Fin n) := fun z =>
    match h : z.1 with
    | Sum.inl x => Sum.inr (e ⟨x, (Finset.mem_toLeft).mpr (h ▸ z.2)⟩)
    | Sum.inr w => Sum.inl w
  refine ⟨n, b, BoundedFormula.restrictFreeVar φ₀ f, fun v xs => ?_⟩
  simp_rw [φ₀]
  rw [BoundedFormula.realize_restrictFreeVar (Sum.elim (fun x : B => (L.con x : M)) v) (by
    rintro ⟨z, hz⟩
    cases z <;> simp [f, b]), BoundedFormula.realize_constantsVarsEquiv]

/-- Realization of a bounded formula is unchanged by restricting its free variables to their finite
set of occurrences.

Compared with `BoundedFormula.realize_restrictFreeVar`, the ambient structure and the assignment are
kept general: values are placed by an arbitrary map `F : γ → X` out of the domain, which is the form
needed when `γ` is a subset of a larger structure rather than a structure itself. -/
theorem realize_restrictFreeVar_iff {α γ X : Type*} [L.Structure X] [DecidableEq α] {n : ℕ}
    (φ : L.BoundedFormula α n) (v : α → γ) (xs : Fin n → γ) (F : γ → X) :
    φ.Realize (F ∘ v) (F ∘ xs) ↔
      (φ.restrictFreeVar id).Realize ((F ∘ v) ∘ (↑)) (F ∘ xs) :=
  show φ.Realize (F ∘ v) (F ∘ xs) ↔
      (φ.restrictFreeVar id).Realize ((F ∘ v) ∘ (↑)) (F ∘ xs) from
    (BoundedFormula.realize_restrictFreeVar (L := L) (f := id) (v := (F ∘ v) ∘ (↑)) (F ∘ v)
      (fun _ => rfl) (xs := F ∘ xs)).symm

/-- Realization of a bounded formula is determined by realization of the `Fin n`-indexed formulas.

If two families of assignments, one into an `L`-structure `M` and one into an `L`-structure `N`,
agree on `ψ.Realize` for every `ψ : L.Formula (Fin n)`, then they agree on `φ.Realize` for every
bounded formula `φ : L.BoundedFormula α n` over an arbitrary type `α` of free variables.

This turns a formula-preservation hypothesis stated for `Fin n`-indexed formulas into one for
bounded formulas over an arbitrary free-variable type; it is the form in which the `Fin n`-indexed
fields of partial and total elementary embeddings are used. -/
theorem realize_iff_of_realize_fin {N : Type w'} [L.Structure N]
    {γ : Type*} {s : γ → M} {g : γ → N}
    (hmap : ∀ ⦃n⦄ (ψ : L.Formula (Fin n)) (x : Fin n → γ),
      ψ.Realize (g ∘ x) ↔ ψ.Realize (s ∘ x))
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (v : α → γ) (xs : Fin n → γ) :
    φ.Realize (g ∘ v) (g ∘ xs) ↔ φ.Realize (s ∘ v) (s ∘ xs) := by
  classical
  let e := Fintype.equivFin (↑φ.freeVarFinset ⊕ Fin n)
  have h := hmap ((φ.restrictFreeVar id).toFormula.relabel e)
    (Sum.elim (v ∘ (↑)) xs ∘ e.symm)
  simp only [Formula.realize_relabel, BoundedFormula.realize_toFormula] at h
  rw [BoundedFormula.realize_restrictFreeVar_iff φ v xs g,
    BoundedFormula.realize_restrictFreeVar_iff φ v xs s]
  -- The two sides differ only by the relabeling bookkeeping `e.symm ∘ e = id` together with the
  -- `Sum.inl`/`Sum.inr` splitting of `Sum.elim`.
  convert h <;> ext a <;> cases a <;> simp

end BoundedFormula

namespace Formula

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Every formula over a parameter set is, up to realization, a substitution instance of a
constant-free formula in finitely many extra variables. -/
lemma exists_fin_params {α : Type*} {B : Set M} (φ : (L[[B]]).Formula α) :
    ∃ n : ℕ, ∃ b : Fin n → B, ∃ φ' : L.Formula (α ⊕ Fin n),
      ∀ v : α → M, φ.Realize v ↔ φ'.Realize (Sum.elim v (fun i => (b i : M))) := by
  classical
  rcases BoundedFormula.exists_fin_params φ with ⟨n, b, φ', h⟩
  exact ⟨n, b, φ', fun v => h v default⟩

end Formula

namespace LEquiv

variable {L' : Language.{u', v'}} {N : Type w'}
variable [L.Structure M] [L'.Structure N]

/-- A language equivalence carries the complete theory of one structure onto that of another exactly
when it preserves satisfaction of all sentences.

This is the cross-language form of `completeTheory`: the forward direction pushes a sentence through
`LHom.onTheory`, while the reverse direction pulls an arbitrary sentence of the target language back
along the bijection `LEquiv.onSentence`. -/
theorem onTheory_completeTheory_eq_iff (e : L ≃ᴸ L') :
    e.toLHom.onTheory (L.completeTheory M) = L'.completeTheory N ↔
      ∀ σ : L.Sentence, M ⊨ σ ↔ N ⊨ e.toLHom.onSentence σ := by
  constructor
  · intro h σ
    rw [← mem_completeTheory (M := N), ← h, LHom.mem_onTheory, ← mem_completeTheory]
    exact ⟨fun hσ => ⟨σ, hσ, rfl⟩,
      fun ⟨τ, hτ, hτσ⟩ => (_root_.Equiv.injective e.onSentence hτσ) ▸ hτ⟩
  · intro h
    ext ψ
    rw [LHom.mem_onTheory, mem_completeTheory]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact (h φ).mp hφ
    · intro hψ
      obtain ⟨φ, hφ⟩ := e.onSentence.surjective ψ
      subst hφ
      exact ⟨φ, (h φ).mpr hψ, rfl⟩

end LEquiv

namespace LHom

variable {N : Type w'}
variable [L.Structure N]

/-- Renaming parameters along a map of subsets `g : A → B` preserves the realization of a formula of
the base language in the constant expansions: `N` with the constants of `A` interpreted by
`Subtype.val ∘ g` satisfies `Formula.equivSentence θ` exactly when `θ` is realized by those
parameters.

This is the semantic bridge between `L[[A]]`-sentences and base-language formulas. The temporary
`L[[A]]`-structure on `N` determined by `Subtype.val ∘ g` is local to the proof, so the statement
itself only mentions the canonical structures. -/
theorem realize_onSentence_equivSentence {A : Set M} {B : Set N} (g : A → B)
    (θ : L.Formula A) :
    N ⊨ (L.lhomWithConstantsMap g).onSentence (Formula.equivSentence θ) ↔
      θ.Realize ((Subtype.val : B → N) ∘ g) := by
  let : (constantsOn A).Structure N := constantsOn.structure ((Subtype.val : B → N) ∘ g)
  have : (LHom.constantsOnMap g).IsExpansionOn N := constantsOnMap_isExpansionOn (f := g) rfl
  have : (L.lhomWithConstantsMap g).IsExpansionOn N :=
    LHom.sumMap_isExpansionOn (LHom.id L) (LHom.constantsOnMap g) N
  rw [LHom.realize_onSentence, Formula.realize_equivSentence]
  rfl

section ReductRealizationSet

variable {L' : Language.{u', v'}} {M : Type w} [L.Structure M] [L'.Structure M]
variable {α : Type*}

/-- Expanding the language and then reducing back does not change a unary realization set: the
transported formula realizes exactly the tuples realizing the original one.

This is the realization-set form of `LHom.realize_onFormula`, used to compare an `L`-formula with
its image in an expansion of `L`. -/
theorem realizationSet₁_onFormula (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M]
    (φ : L.Formula (α ⊕ Fin 1)) (b : α → M) :
    (ϕ.onFormula φ).realizationSet₁ b = φ.realizationSet₁ b := by
  ext x
  simp only [Formula.mem_realizationSet₁]
  exact ϕ.realize_onFormula φ

end ReductRealizationSet

end LHom

end Language

end FirstOrder
