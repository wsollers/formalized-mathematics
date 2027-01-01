import OSearcoid.MetricSpaces.Chapter01.Norms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.ConditionallyCompleteLattice.Finset

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter01

variable {𝕜 V ι : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  (basis : Module.Basis ι 𝕜 V)

def coefficientSizes (x : V) : Set ℝ :=
  insert 0 (Set.range fun i => ‖basis.repr x i‖)

def coefficientMax (x : V) := sSup (coefficientSizes basis x)

theorem p037_l26 (x : V) :
    (∃! coordinates : ι →₀ 𝕜, basis.repr.symm coordinates = x) ∧
    IsGreatest (coefficientSizes basis x) (coefficientMax basis x) := by
  have finite : (coefficientSizes basis x).Finite := by
    unfold coefficientSizes
    rw [show (fun i => ‖basis.repr x i‖) = norm ∘ (basis.repr x) by rfl, Set.range_comp]
    exact ((basis.repr x).finite_range.image norm).insert _
  have inhabited : (coefficientSizes basis x).Nonempty := ⟨0, Set.mem_insert _ _⟩
  exact ⟨⟨basis.repr x, basis.repr.symm_apply_apply x, fun c equality =>
      basis.repr.symm.injective (equality.trans (basis.repr.symm_apply_apply x).symm)⟩,
    inhabited.csSup_mem finite, fun _ member => le_csSup finite.bddAbove member⟩
abbrev UniqueCoordinatesAndMaximum := @p037_l26

theorem attainedCoefficientMax [Nonempty ι] (x : V) :
    IsGreatest (Set.range fun i => ‖basis.repr x i‖) (coefficientMax basis x) := by
  have greatest := (p037_l26 basis x).2
  have upper : ∀ i, ‖basis.repr x i‖ ≤ coefficientMax basis x :=
    fun i => greatest.2 (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  constructor
  · rcases greatest.1 with zero | attained
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨i, le_antisymm (upper i) (zero.le.trans (norm_nonneg _))⟩
    exact attained
  rintro _ ⟨i, rfl⟩
  exact upper i

-- Zero is included in the maximum because of Errata OSearcoid-002.
theorem question_1_7_10 : IsNorm 𝕜 (coefficientMax basis) := by
  have nonnegative (x : V) : 0 ≤ coefficientMax basis x :=
    (p037_l26 basis x).2.2 (Set.mem_insert _ _)
  have lower (x : V) (i : ι) : ‖basis.repr x i‖ ≤ coefficientMax basis x :=
    (p037_l26 basis x).2.2 (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have upper (x : V) {bound : ℝ} (positive : 0 ≤ bound)
      (bounds : ∀ i, ‖basis.repr x i‖ ≤ bound) : coefficientMax basis x ≤ bound := by
    rcases (p037_l26 basis x).2.1 with zero | ⟨i, attained⟩
    · exact zero.le.trans positive
    · exact attained.symm.le.trans (bounds i)
  refine ⟨nonnegative, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro zero
      apply basis.repr.injective
      rw [map_zero]
      ext i
      exact norm_eq_zero.mp (le_antisymm ((lower x i).trans_eq zero) (norm_nonneg _))
    rintro rfl
    exact le_antisymm (upper 0 le_rfl (by simp)) (nonnegative _)
  · intro c x
    have scale (i : ι) : ‖basis.repr (c • x) i‖ = ‖c‖ * ‖basis.repr x i‖ := by
      simp [norm_mul]
    apply le_antisymm
    · exact upper _ (mul_nonneg (norm_nonneg _) (nonnegative _))
        fun i => (scale i).le.trans (mul_le_mul_of_nonneg_left (lower x i) (norm_nonneg _))
    rcases (p037_l26 basis x).2.1 with zero | ⟨i, attained⟩
    · rw [zero, mul_zero]; exact nonnegative _
    rw [← attained, ← scale]
    exact lower _ _
  intro x y
  apply upper _ (add_nonneg (nonnegative _) (nonnegative _))
  intro i
  rw [map_add, Finsupp.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (lower _ _) (lower _ _))
abbrev BasisMaximumNorm := @question_1_7_10

theorem p037_l21 (𝕜 V : Type*) [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] :
    ∃ length : V → ℝ, IsNorm 𝕜 length :=
  ⟨_, question_1_7_10 (Module.Basis.ofVectorSpace 𝕜 V)⟩
abbrev NormExistsByChoice := @p037_l21

theorem p037_l29_counterexample (coordinates : Empty →₀ ℝ) :
    ¬ ∃ m, IsGreatest (Set.range fun i => ‖coordinates i‖) m := by
  rintro ⟨_, ⟨index, _⟩, _⟩
  exact isEmptyElim index
abbrev EmptyBasisHasNoMaximum := p037_l29_counterexample

end OSearcoid.MetricSpaces.Chapter01
