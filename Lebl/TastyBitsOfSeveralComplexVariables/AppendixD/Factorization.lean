import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
open Polynomial

theorem definition_D_5 {R : Type*} [CommRing R] [Nontrivial R] (x : R) :
    Irreducible x ↔ ¬ IsUnit x ∧ ∀ a b : R, x = a * b → IsUnit a ∨ IsUnit b :=
  ⟨fun h => ⟨h.not_isUnit, fun _ _ e => h.isUnit_or_isUnit e⟩,
    fun h => ⟨h.1, fun {a b} => h.2 a b⟩⟩
abbrev IrreducibleCriterion := @definition_D_5

def p228_l08 (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧ UniqueFactorizationMonoid R
abbrev UniqueFactorizationDomain := @p228_l08

variable {R : Type*} [CommRing R]

private lemma empty_of_unit_product {f : Multiset R}
    (h : ∀ x ∈ f, Irreducible x) (u : IsUnit f.prod) : f = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx =>
    not_isUnit_of_not_isUnit_dvd (h x hx).not_isUnit (Multiset.dvd_prod hx) u

theorem p228_l09 [IsDomain R] :
    p228_l08 R ↔ ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      (∃ f : Multiset R, (∀ y ∈ f, Irreducible y) ∧ f.prod = x ∧ f ≠ ∅) ∧
      ∀ f g : Multiset R, (∀ y ∈ f, Irreducible y) → (∀ y ∈ g, Irreducible y) →
        Associated f.prod x → Associated g.prod x → Multiset.Rel Associated f g := by
  constructor
  · intro h x hx ux
    letI : UniqueFactorizationMonoid R := h.2
    exact ⟨(WfDvdMonoid.not_unit_iff_exists_factors_eq x hx).mp ux,
      fun _ _ hf hg a b => UniqueFactorizationMonoid.factors_unique hf hg (a.trans b.symm)⟩
  · intro h
    refine ⟨inferInstance, UniqueFactorizationMonoid.of_existsUnique_irreducible_factors ?_ ?_⟩
    · intro x hx
      by_cases u : IsUnit x
      · exact ⟨0, fun y hy => (Multiset.notMem_zero y hy).elim,
          by rw [Multiset.prod_zero]; exact (associated_one_iff_isUnit.mpr u).symm⟩
      obtain ⟨f, hf, e, _⟩ := (h x hx u).1
      exact ⟨f, hf, e ▸ Associated.refl _⟩
    · intro f g hf hg e
      by_cases u : IsUnit f.prod
      · rw [empty_of_unit_product hf u, empty_of_unit_product hg (e.isUnit_iff.mp u)]
        exact Multiset.rel_zero_left.mpr rfl
      have nz : f.prod ≠ 0 := Multiset.prod_ne_zero fun hz => (hf 0 hz).ne_zero rfl
      exact (h _ nz u).2 f g hf hg (Associated.refl _) e.symm
abbrev UniqueIrreducibleFactorizations := @p228_l09

theorem theorem_D_6 (h : p228_l08 R) : p228_l08 R[X] := by
  letI : IsDomain R := h.1
  letI : UniqueFactorizationMonoid R := h.2
  exact ⟨inferInstance, Polynomial.uniqueFactorizationMonoid⟩
abbrev PolynomialGaussLemma := @theorem_D_6

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
