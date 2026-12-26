/-
Copyright (c) 2026 NoneMore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NoneMore
-/
module

public import MorleyCategoricityTheorem.ModelTheory.Semantics

/-!
# Explicit parameters and their constants-language view

Explicit parameter formulas `L.Formula (ι ⊕ α)` are the canonical syntactic representation in this
project.  The constants-language view `L[[ι]].Formula α` is a presentation of the same formula in
which the parameter type `ι` is opaque; it is used internally for compactness, elementary diagrams,
and complete type spaces.  `Formula.constantsView` is the canonical syntactic map between the two
presentations, built from Mathlib's `BoundedFormula.constantsVarsEquiv`.

This module records the semantic bridge between the presentations.  With the canonical constants
structure on a model, realization of a constants-language formula is realization of the underlying
explicit-parameter formula at the corresponding parameter assignment; the bridge also commutes with
renaming parameters by language maps of constant expansions.  The full design conventions are
recorded in `docs/plan/parameter-presentation.md`.

## Main results

- `FirstOrder.Language.Formula.constantsView_apply`: the two directions of `constantsView` are
  inverse to `BoundedFormula.constantsVarsEquiv`.
- `FirstOrder.Language.Formula.realize_constantsView`: realization of the constants-language view
  via the constants structure.
- `FirstOrder.Language.Formula.realizationSet_eq_ofPred_constantsView`: the realization set of an
  explicit-parameter formula is the set of realizations of its constants-language view.
- `FirstOrder.Language.Formula.realize_lhomWithConstantsMap_constantsView`: the constants-language
  view commutes with renaming parameters along a map.
-/

@[expose] public section

universe u v w

namespace FirstOrder

namespace Language

namespace Formula

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- `constantsView` and `BoundedFormula.constantsVarsEquiv` are inverse syntactic operations. -/
@[simp]
theorem constantsView_apply {ι : Type*} {α : Type*} (φ : L.Formula (ι ⊕ α)) :
    BoundedFormula.constantsVarsEquiv φ.constantsView = φ := by
  simp [constantsView]

/-- The inverse direction of `constantsView` on a constants-language formula. -/
@[simp]
theorem constantsView_apply_symm {ι : Type*} {α : Type*} (φ : L[[ι]].Formula α) :
    constantsView (BoundedFormula.constantsVarsEquiv φ) = φ := by
  simp [constantsView]

/-- Realization of the constants-language view of an explicit-parameter formula. -/
theorem realize_constantsView {ι : Type*} {α : Type*} [L[[ι]].Structure M]
    [(L.lhomWithConstants ι).IsExpansionOn M]
    (φ : L.Formula (ι ⊕ α)) (v : α → M) :
    φ.constantsView.Realize v ↔
      φ.Realize (Sum.elim (fun i : ι => (L.con i : M)) v) := by
  have h := (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ι) (M := M)
    (φ := φ.constantsView) (v := v) (xs := default))
  rw [constantsView_apply] at h
  exact h.symm

/-- The realization set of an explicit-parameter formula is the set of realizations of its
constants-language view. -/
theorem realizationSet_eq_ofPred_constantsView {ι : Type*} {α : Type*}
    [L[[ι]].Structure M] [(L.lhomWithConstants ι).IsExpansionOn M]
    (φ : L.Formula (ι ⊕ α)) :
    φ.realizationSet (fun i : ι => (L.con i : M)) =
      {v : α → M | φ.constantsView.Realize v} := by
  ext v
  simp [Formula.realizationSet, realize_constantsView]

/-- The constants-language view commutes with renaming parameters along a map of parameter
indices.  This is the semantic form of the syntactic naturality of `constantsView`. -/
theorem realize_lhomWithConstantsMap_constantsView {N : Type*} [L.Structure N]
    {ι : Type*} {κ : Type*} {α : Type*}
    [L[[κ]].Structure N] [(L.lhomWithConstants κ).IsExpansionOn N]
    [L[[ι]].Structure N] [(L.lhomWithConstants ι).IsExpansionOn N]
    (b : ι → κ) [(L.lhomWithConstantsMap b).IsExpansionOn N]
    (φ : L.Formula (ι ⊕ α)) (v : α → N) :
    ((L.lhomWithConstantsMap b).onFormula φ.constantsView).Realize v ↔
      φ.Realize (Sum.elim (fun i : ι => (L.con (b i) : N)) v) := by
  rw [LHom.realize_onFormula, realize_constantsView]
  apply iff_of_eq
  congr 1
  ext x
  cases x with
  | inl i =>
      simp only [Sum.elim_inl]
      exact (LHom.map_onFunction (L.lhomWithConstantsMap b)
        (Sum.inr i : L[[ι]].Functions 0) (default)).symm
  | inr a => rfl

end Formula

end Language

end FirstOrder
