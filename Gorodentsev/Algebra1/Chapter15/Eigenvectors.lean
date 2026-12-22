import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Nilpotent.Basic

noncomputable section
open Module Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Gorodentsev.Algebra1.Chapter15

abbrev p376_l07 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :=
  Module.End K V
abbrev LinearOperator := @p376_l07

abbrev p382_l16 (T : Module.End K V) := IsNilpotent T
abbrev NilpotentOperator := @p382_l16

abbrev p386_l17 (T : Module.End K V) (a : K) (v : V) := T.HasEigenvector a v
abbrev Eigenvector := @p386_l17

theorem p386_l24 [FiniteDimensional K V] (T : Module.End K V) (a : K) :
    T.HasEigenvalue a ↔ T.charpoly.IsRoot a := T.hasEigenvalue_iff_isRoot_charpoly a
abbrev CharacteristicRoots := @p386_l24

theorem p386_l30 [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V] (T : Module.End K V) :
    ∃ a : K, T.HasEigenvalue a := T.exists_eigenvalue
abbrev EigenvalueExists := @p386_l30

theorem exercise_15_13 {T : Module.End K V} {a : K} {p : K[X]} (hp : aeval T p = 0)
    (ha : T.HasEigenvalue a) : p.IsRoot a := by
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp ha
  have he : p.eval a • v = 0 := by
    simp only [← Module.End.aeval_apply_of_hasEigenvector (f := T) (μ := a) ⟨hv, hne⟩, hp, LinearMap.zero_apply]
  exact (smul_eq_zero.mp he).resolve_right hne
abbrev AnnihilatorRoots := @exercise_15_13

theorem proposition_15_5 {ι : Type*} (T : Module.End K V) (a : ι → K) (ha : Function.Injective a)
    (v : ι → V) (h : ∀ i, T.HasEigenvector (a i) (v i)) : LinearIndependent K v :=
  T.eigenvectors_linearIndependent' a ha v h
abbrev DistinctEigenvalues := @proposition_15_5

abbrev p387_l14 (T : Module.End K V) (a : K) := T.eigenspace a
abbrev Eigenspace := @p387_l14

theorem exercise_15_19 {T U : Module.End K V} (h : Commute T U) (ht : IsNilpotent T) (hu : IsNilpotent U) :
    IsNilpotent (T + U) := h.isNilpotent_add ht hu
abbrev CommutingNilpotentSum := @exercise_15_19

end Gorodentsev.Algebra1.Chapter15
