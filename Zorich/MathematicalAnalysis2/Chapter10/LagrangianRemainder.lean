import Zorich.MathematicalAnalysis2.Chapter10.LagrangianGradient

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set
open scoped ENNReal

-- PDF 107:30–49. Each maximum norm in the last line bounds
-- the corresponding Euclidean norm up to a factor √3.
theorem threeCoordinateBound (v : LagrangianPoint) {M : ℝ}
    (nonnegative : 0 ≤ M) (bound : ∀ i, |v i| ≤ M) :
    ‖v‖ ≤ Real.sqrt 3 * M := by
  have squares : ‖v‖ ^ 2 ≤ ∑ _ : Fin 3, M ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (bound i) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  simpa using squares

def partialChange (L : LagrangianPoint → ℝ) (u Δ : LagrangianPoint) (t : ℝ) (i : Fin 3) : ℝ :=
  |lagrangianPartial L (u + t • Δ) i - lagrangianPartial L u i|

def gradientChangeSup (L : LagrangianPoint → ℝ) (u Δ : LagrangianPoint) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1),
    ENNReal.ofReal ‖lagrangianGradient L (u + t • Δ) - lagrangianGradient L u‖

variable {L : LagrangianPoint → ℝ}

-- Each partial change has a maximum on the closed parameter
-- interval. Take the largest of these three attained maxima.
private theorem greatestChange (smooth : definition_10_4_1 ℝ univ L)
    (u Δ : LagrangianPoint) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∃ j : Fin 3,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, partialChange L u Δ t i ≤ partialChange L u Δ θ j := by
  have attained (i : Fin 3) : ∃ θ ∈ Icc (0 : ℝ) 1,
      IsMaxOn (fun t => partialChange L u Δ t i) (Icc (0 : ℝ) 1) θ := by
    apply isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    have path : Continuous (fun t : ℝ => u + t • Δ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (((lagrangianPartial_continuous smooth i).comp path).sub
      (continuous_const (y := lagrangianPartial L u i))).abs.continuousOn
  choose θ member largest using attained
  obtain ⟨j, _, greatest⟩ := Finset.exists_max_image Finset.univ
    (fun i => partialChange L u Δ (θ i) i) Finset.univ_nonempty
  exact ⟨θ j, member j, j, fun t inside i =>
    (isMaxOn_iff.mp (largest i) t inside).trans (greatest i (Finset.mem_univ _))⟩

-- Multiply the two Euclidean estimates. The two factors √3
-- account for the constant 3 in the printed formula.
private theorem compareGradientChange (u Δ : LagrangianPoint) {M : ℝ}
    (nonnegative : 0 ≤ M)
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, partialChange L u Δ t i ≤ M) :
    gradientChangeSup L u Δ * ENNReal.ofReal ‖Δ‖ ≤ ENNReal.ofReal (3 * M * ‖Δ.ofLp‖) := by
  have gradients : gradientChangeSup L u Δ ≤ ENNReal.ofReal (Real.sqrt 3 * M) :=
    iSup₂_le fun t member => ENNReal.ofReal_le_ofReal
      (threeCoordinateBound _ nonnegative (bound t (Ioo_subset_Icc_self member)))
  have increment := threeCoordinateBound Δ (norm_nonneg Δ.ofLp)
    (fun i => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm Δ.ofLp i)
  refine (mul_le_mul' gradients (ENNReal.ofReal_le_ofReal increment)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm,
    Real.mul_self_sqrt (by norm_num), mul_assoc]

-- The first inequality is the corollary to the mean-value
-- theorem. In the second one the segment must still run from
-- u to u+Δ, so its points are u+θΔ throughout.
theorem formula_10_77_corrected (smooth : definition_10_4_1 ℝ univ L)
    (u Δ : LagrangianPoint) :
    ENNReal.ofReal |L (u + Δ) - L u - ∑ i, lagrangianPartial L u i * Δ i| ≤
      gradientChangeSup L u Δ * ENNReal.ofReal ‖Δ‖ ∧
    ∃ θ ∈ Icc (0 : ℝ) 1, ∃ j : Fin 3,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, partialChange L u Δ t i ≤ partialChange L u Δ θ j) ∧
      gradientChangeSup L u Δ * ENNReal.ofReal ‖Δ‖ ≤
        ENNReal.ofReal (3 * partialChange L u Δ θ j * ‖Δ.ofLp‖) := by
  obtain ⟨θ, member, j, bound⟩ := greatestChange smooth u Δ
  refine ⟨?_, θ, member, j, bound, compareGradientChange u Δ (abs_nonneg _) bound⟩
  have continuous := lagrangianContinuous smooth
  obtain ⟨d, _⟩ := smooth
  have estimate := corollary_10_4_1 (x := u) (h := Δ)
    (differentialAt (d.2 u (mem_univ _))) isOpen_univ continuous.continuousOn
    (fun _ _ => mem_univ _) (fun _ _ => d.2 _ (mem_univ _))
  rw [Real.norm_eq_abs, lagrangianDerivative_apply d] at estimate
  refine estimate.trans (mul_le_mul_of_nonneg_right (iSup₂_le ?_) bot_le)
  intro t inside
  refine le_iSup₂_of_le t inside ?_
  simpa [segmentPoint] using gradientDifferenceBound d u (u + t • Δ)

abbrev LagrangianRemainderEstimate := @formula_10_77_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
