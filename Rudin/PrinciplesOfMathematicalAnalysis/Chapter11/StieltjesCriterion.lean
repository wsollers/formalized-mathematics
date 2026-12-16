import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Subdivision
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Criterion
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Fundamental

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open Chapter06 MeasureTheory
variable {a b x y t : ℝ} {f : ℝ → ℝ} {P Q : List ℝ}

variable {α : ℝ → ℝ}

def exercise_11_7_mass (f α : ℝ → ℝ) (a b δ : ℝ) (P : List ℝ) :=
  CellSum P (fun x y => if δ ≤ CellSup f x y - CellInf f x y then α y - α x else 0) a b
noncomputable abbrev OscillationMass := @exercise_11_7_mass

theorem exercise_11_7_bounds {K δ : ℝ} (d : 0 < δ) (P : List ℝ)
    (ab : a ≤ b) (m : MonotoneOn α (Icc a b)) (h : ∀ x ∈ Icc a b, |f x| ≤ K) :
    δ * exercise_11_7_mass f α a b δ P ≤ UpperSum f α P a b - LowerSum f α P a b ∧
    UpperSum f α P a b - LowerSum f α P a b ≤
      δ * (α b - α a) + 2*K * exercise_11_7_mass f α a b δ P := by
  unfold exercise_11_7_mass UpperSum LowerSum definition_6_2_lower definition_6_2_upper
  induction P generalizing a b with
  | nil =>
    have r := helper_cell_bounds (f := f) ab (fun t ht => (abs_le.mp (h t ht)).1)
      (fun t ht => (abs_le.mp (h t ht)).2)
    have z := sub_nonneg.mpr (m (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
    simp only [CellSum,helper_sum,List.foldr_nil,← sub_mul]
    split
    next k =>
      exact ⟨mul_le_mul_of_nonneg_right k z,
        (mul_le_mul_of_nonneg_right (show CellSup f a b - CellInf f a b ≤ 2*K by linarith) z).trans
          (le_add_of_nonneg_left (mul_nonneg d.le z))⟩
    next k =>
      rw [mul_zero,mul_zero,add_zero]
      exact ⟨mul_nonneg (sub_nonneg.mpr r.2.1) z,mul_le_mul_of_nonneg_right (not_le.mp k).le z⟩
  | cons t P ih =>
    simp only [helper_cons]
    split
    next k =>
      have l : Icc a t ⊆ Icc a b := Icc_subset_Icc_right k.2.le
      have r : Icc t b ⊆ Icc a b := Icc_subset_Icc_left k.1.le
      have u := ih k.1.le (m.mono l) (fun x hx => h x (l hx))
      have v := ih k.2.le (m.mono r) (fun x hx => h x (r hx))
      constructor <;> linarith
    next => exact ih ab m h
noncomputable abbrev OscillationMassBounds := @exercise_11_7_bounds

theorem exercise_11_7 (ab : a ≤ b) (m : MonotoneOn α (Icc a b)) (h : BoundedOnInterval f a b) :
    RSIntegrable f α a b ↔ ∀ δ > 0, ∀ ε > 0, ∃ P, exercise_11_7_mass f α a b δ P < ε := by
  rw [theorem_6_6 ab m h]
  obtain ⟨K,k⟩ := h
  constructor
  · intro H δ d ε e
    obtain ⟨P,p⟩ := H (δ*ε) (mul_pos d e)
    exact ⟨P,lt_of_mul_lt_mul_left (((exercise_11_7_bounds d P ab m k).1).trans_lt p) d.le⟩
  · intro H ε e
    have z := sub_nonneg.mpr (m (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
    have kp := (abs_nonneg _).trans (k a (left_mem_Icc.mpr ab))
    let δ := ε / 2 / (α b - α a + 1)
    have d : 0 < δ := by unfold δ; positivity
    have u := div_mul_cancel₀ (ε/2) (show α b - α a + 1 ≠ 0 by positivity)
    change δ * _ = _ at u
    obtain ⟨P,p⟩ := H δ d (ε/2/(2*K+1)) (by positivity)
    have l := (lt_div_iff₀ (by positivity)).mp p
    refine ⟨P,lt_of_le_of_lt (exercise_11_7_bounds d P ab m k).2 ?_⟩
    have q : 2*K * exercise_11_7_mass f α a b δ P < ε/2 := by
      rcases le_total 0 (exercise_11_7_mass f α a b δ P) with w|w
      · linarith
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) w).trans_lt (half_pos e)
    linarith
noncomputable abbrev StieltjesCriterion := @exercise_11_7

theorem exercise_11_8 (h : RiemannIntegrable f a b) :
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt (fun y => RiemannIntegral f a y) (f x) x := by
  have t := theorem_11_33_derivative h.1 (theorem_11_33_a h).1
  rw [← restrict_Ioo_eq_restrict_Icc,ae_restrict_iff' measurableSet_Ioo] at t ⊢
  filter_upwards [t] with x l j
  apply (l j).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds j.1 j.2] with y k
  exact (theorem_11_33_a (theorem_6_12_c h k.1.le k.2.le).1).2.symm
noncomputable abbrev RiemannPrimitive := @exercise_11_8

theorem exercise_11_9 (i : IntegrableOn f (Icc a b)) :
    ContinuousOn (theorem_11_33_notation f a) (Icc a b) := intervalIntegral.continuousOn_primitive_Icc i
noncomputable abbrev ContinuousPrimitive := @exercise_11_9

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
