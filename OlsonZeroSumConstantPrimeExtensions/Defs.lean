module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

open Finset

open scoped Classical

def IsZeroSumFree {G : Type*} [AddCommGroup G]
    (A : Finset G) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∑ x ∈ S, x ≠ 0

noncomputable def olsonConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {k : ℕ | ∀ A : Finset G, A.card = k → ¬ IsZeroSumFree A}

section General

variable {G : Type*} [AddCommGroup G]

end General

section ExponentTwo

variable {G : Type*} [AddCommGroup G] [Fintype G]

end ExponentTwo

abbrev BinaryGroup (r : ℕ) := Fin r → ZMod 2

section Extension

variable {K G Q : Type*}
  [AddCommGroup K] [AddCommGroup G] [AddCommGroup Q]
  [Fintype K] [Fintype G] [Fintype Q]

end Extension
