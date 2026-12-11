import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Module.Equiv.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
universe u v w z

theorem basisExists (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] :
    ∃ s : Set V, Nonempty (Module.Basis s K V) := Module.Basis.exists_basis K V
abbrev BasisExists := basisExists

theorem basisCardinality {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type w} {κ : Type z} (b : Module.Basis ι K V) (c : Module.Basis κ K V) :
    Cardinal.lift.{z} (Cardinal.mk ι) = Cardinal.lift.{w} (Cardinal.mk κ) :=
  mk_eq_mk_of_basis b c
abbrev BasisCardinality := @basisCardinality

theorem properIdealContainedInMaximal {R : Type u} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M := Ideal.exists_le_maximal I hI
abbrev ProperIdealContainedInMaximal := @properIdealContainedInMaximal

theorem freeAbelianBasisCriterion (G : Type u) [AddCommGroup G] :
    (Module.Free ℤ G ↔ ∃ ι : Type u, Nonempty (Module.Basis ι ℤ G)) ∧
    (Module.Free ℤ G ↔ ∃ ι : Type u, Nonempty (G ≃+ (ι →₀ ℤ))) := by
  constructor
  · constructor
    · intro h
      letI := h
      obtain ⟨ι,b⟩ := Module.Free.exists_basis ℤ G
      exact ⟨ι,⟨b⟩⟩
    · rintro ⟨ι,⟨b⟩⟩
      exact Module.Free.of_basis b
  · constructor
    · intro h
      letI := h
      obtain ⟨ι,b⟩ := Module.Free.exists_basis ℤ G
      exact ⟨ι,⟨b.repr.toAddEquiv⟩⟩
    · rintro ⟨ι,⟨e⟩⟩
      exact Module.Free.of_equiv e.toIntLinearEquiv.symm
abbrev FreeAbelianBasisCriterion := freeAbelianBasisCriterion

theorem integerSubgroupCyclic (H : AddSubgroup ℤ) : IsAddCyclic H := inferInstance
abbrev IntegerSubgroupCyclic := integerSubgroupCyclic

theorem primaryGroupCriterion (p : ℕ) (G : Type u) [AddCommGroup G] :
    IsPGroup p (Multiplicative G) ↔ ∀ x : G, ∃ n : ℕ, 0 < n ∧ (p^n) • x = 0 := by
  change (∀ x : G, ∃ k : ℕ, (p^k) • x = 0) ↔ _
  constructor
  · intro h x
    obtain ⟨k,hk⟩ := h x
    refine ⟨k+1,Nat.succ_pos k,?_⟩
    rw [pow_succ,mul_nsmul,hk,nsmul_zero]
  · intro h x
    obtain ⟨n,_,hn⟩ := h x
    exact ⟨n,hn⟩
abbrev PrimaryGroupCriterion := primaryGroupCriterion
end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
