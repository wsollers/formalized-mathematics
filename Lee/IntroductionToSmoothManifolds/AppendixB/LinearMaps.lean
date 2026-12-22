import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Real.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.AppendixB

open Module
open scoped Matrix

variable {V W X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup X] [Module ℝ X] {n m k : ℕ}

theorem exercise_B_13 (e : Basis (Fin n) ℝ V) (w : Fin n → W) :
    ∃! T : V →ₗ[ℝ] W, ∀ i, T (e i) = w i := by
  refine ⟨e.constr ℝ w, e.constr_basis ℝ w, ?_⟩
  intro T hT
  exact e.ext fun i => (hT i).trans (e.constr_basis ℝ w i).symm
abbrev LinearExtensionFromBasis := @exercise_B_13

theorem exercise_B_14_b (S : V →ₗ[ℝ] W) : Function.Injective S ↔ LinearMap.ker S = ⊥ :=
  LinearMap.ker_eq_bot.symm
abbrev InjectiveKernel := @exercise_B_14_b

theorem exercise_B_14_d (S : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] X) :
    (Function.Injective S → Function.Injective T → Function.Injective (T.comp S)) ∧
    (Function.Surjective S → Function.Surjective T → Function.Surjective (T.comp S)) :=
  ⟨fun hS hT => hT.comp hS, fun hS hT => hT.comp hS⟩
abbrev CompositionPreservesMaps := @exercise_B_14_d

theorem exercise_B_14_e (S : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] X) :
    (Function.Surjective (T.comp S) → Function.Surjective T) ∧
    ∃ (i : ℝ →ₗ[ℝ] ℝ × ℝ) (p : ℝ × ℝ →ₗ[ℝ] ℝ),
      Function.Surjective (p.comp i) ∧ ¬ Function.Surjective i := by
  constructor
  · intro h x
    obtain ⟨v, hv⟩ := h x
    exact ⟨S v, hv⟩
  · refine ⟨LinearMap.inl ℝ ℝ ℝ, LinearMap.fst ℝ ℝ ℝ, fun x => ⟨x, rfl⟩, ?_⟩
    intro h
    obtain ⟨x, hx⟩ := h (0, 1)
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Prod.snd hx)
abbrev SurjectivityOfOuterMap := @exercise_B_14_e

theorem exercise_B_14_f (S : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] X) :
    (Function.Injective (T.comp S) → Function.Injective S) ∧
    ∃ (i : ℝ →ₗ[ℝ] ℝ × ℝ) (p : ℝ × ℝ →ₗ[ℝ] ℝ),
      Function.Injective (p.comp i) ∧ ¬ Function.Injective p := by
  constructor
  · intro h x y hxy
    exact h (congrArg T hxy)
  · refine ⟨LinearMap.inl ℝ ℝ ℝ, LinearMap.fst ℝ ℝ ℝ, fun _ _ h => h, ?_⟩
    intro h
    have hp : ((0, 0) : ℝ × ℝ) = (0, 1) := h rfl
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Prod.snd hp)
abbrev InjectivityOfInnerMap := @exercise_B_14_f

theorem exercise_B_15_a (S : Submodule ℝ V) : Function.Surjective S.mkQ ∧ LinearMap.ker S.mkQ = S :=
  ⟨LinearMap.range_eq_top.mp S.range_mkQ, S.ker_mkQ⟩
abbrev ProjectionKernel := @exercise_B_15_a

theorem exercise_B_15_b (S : Submodule ℝ V) (T : V →ₗ[ℝ] W) :
    (∃ F : (V ⧸ S) →ₗ[ℝ] W, F.comp S.mkQ = T) ↔ S ≤ LinearMap.ker T := by
  constructor
  · rintro ⟨F, rfl⟩ x hx
    have hx' : S.mkQ x = 0 := LinearMap.mem_ker.mp (by rw [S.ker_mkQ]; exact hx)
    change F (S.mkQ x) = 0
    rw [hx', map_zero]
  · exact fun h => ⟨S.liftQ T h, S.liftQ_mkQ T h⟩
abbrev LinearDescent := @exercise_B_15_b

theorem exercise_B_15 (S : Submodule ℝ V) (T : V →ₗ[ℝ] W) :
    (Function.Surjective S.mkQ ∧ LinearMap.ker S.mkQ = S) ∧
    ((∃ F : (V ⧸ S) →ₗ[ℝ] W, F.comp S.mkQ = T) ↔ S ≤ LinearMap.ker T) :=
  ⟨exercise_B_15_a S, exercise_B_15_b S T⟩
abbrev QuotientMaps := @exercise_B_15

theorem corollary_B_21 [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] W) :
    finrank ℝ V = finrank ℝ (LinearMap.range T) + finrank ℝ (LinearMap.ker T) :=
  T.finrank_range_add_finrank_ker.symm
abbrev RankNullity := @corollary_B_21

theorem exercise_B_22_a [FiniteDimensional ℝ V] (S : V →ₗ[ℝ] W) :
    finrank ℝ (LinearMap.range S) ≤ finrank ℝ V ∧
    (finrank ℝ (LinearMap.range S) = finrank ℝ V ↔ Function.Injective S) := by
  refine ⟨S.finrank_range_le, ?_, fun h => LinearMap.finrank_range_of_inj h⟩
  intro hr
  rw [exercise_B_14_b S, ← Submodule.finrank_eq_zero]
  have hd := corollary_B_21 S
  omega
abbrev FullSourceRank := @exercise_B_22_a

theorem exercise_B_22_b [FiniteDimensional ℝ W] (S : V →ₗ[ℝ] W) :
    finrank ℝ (LinearMap.range S) ≤ finrank ℝ W ∧
    (finrank ℝ (LinearMap.range S) = finrank ℝ W ↔ Function.Surjective S) := by
  refine ⟨(LinearMap.range S).finrank_le, ?_⟩
  rw [← LinearMap.range_eq_top]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩
abbrev FullTargetRank := @exercise_B_22_b

theorem exercise_B_22_c [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (S : V →ₗ[ℝ] W)
    (h : finrank ℝ V = finrank ℝ W) (hp : Function.Injective S ∨ Function.Surjective S) :
    Function.Bijective S := by
  have e : Function.Injective S ↔ Function.Surjective S :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
  exact hp.elim (fun hi => ⟨hi, e.mp hi⟩) (fun hs => ⟨e.mpr hs, hs⟩)
abbrev EqualDimensionIsomorphism := @exercise_B_22_c

theorem exercise_B_22_f (S : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] X) (h : Function.Surjective S) :
    finrank ℝ (LinearMap.range (T.comp S)) = finrank ℝ (LinearMap.range T) := by
  rw [LinearMap.range_comp_of_range_eq_top T (LinearMap.range_eq_top.mpr h)]
abbrev RankAfterEquivalence := @exercise_B_22_f

theorem exercise_B_23 (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B)ᵀ = Bᵀ * Aᵀ := Matrix.transpose_mul A B
abbrev TransposeProduct := @exercise_B_23

theorem proposition_B_24 (A : Matrix (Fin m) (Fin n) ℝ) : Aᵀ.rank = A.rank := Matrix.rank_transpose A
abbrev RowRankColumnRank := @proposition_B_24

theorem theorem_B_31 (A B : Matrix (Fin n) (Fin n) ℝ) : (A * B).det = A.det * B.det := Matrix.det_mul A B
abbrev DeterminantProduct := @theorem_B_31

theorem corollary_B_32 (A : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit A) :
    A.det ≠ 0 ∧ A⁻¹.det = A.det⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp h
  refine ⟨hu.ne_zero, mul_right_cancel₀ hu.ne_zero ?_⟩
  rw [Matrix.det_nonsing_inv_mul_det A hu, inv_mul_cancel₀ hu.ne_zero]
abbrev DeterminantInverse := @corollary_B_32

theorem corollary_B_33 (A : Matrix (Fin n) (Fin n) ℝ) : ¬ IsUnit A ↔ A.det = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
abbrev SingularityByDeterminant := @corollary_B_33

theorem corollary_B_34 (A B : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit B) : (B * A * B⁻¹).det = A.det :=
  Matrix.det_conj h A
abbrev DeterminantConjugate := @corollary_B_34

end Lee.IntroductionToSmoothManifolds.AppendixB
