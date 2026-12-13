import Bruckner.ElementaryRealAnalysis.Chapter11.SequencesExercises
import Bruckner.ElementaryRealAnalysis.Chapter12.LinearApproximation
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! §12.4.2. Changing the denominator of a relative error is legitimate
when there are bounds in both directions. Dropping it is not. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12
open Chapter11 Filter Asymptotics
open scoped Topology

variable {n : ℕ} {f : Rn n → ℝ} {x : Rn n}

private theorem changeScale (N : Rn n → ℝ) (h₀ : N 0 = 0)
    (hn : ∀ v, N v = 0 → v = 0)
    (h₁ : (fun h : Rn n => h) =O[𝓝 0] N)
    (h₂ : N =O[𝓝 0] fun h => h) :
    CoordinateDifferentiableAt f x ↔
      (∀ i, ∃ a, HasPartialAt f i x a) ∧
      ∃ ε : Rn n → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ h, f (x + h) - f x = (∑ i, Partial f i x * h i) + ε h * N h := by
  let r (h : Rn n) := f (x + h) - f x - partialLinear f x h
  have he : (r =o[𝓝 0] N) ↔ HasFDerivAt f (partialLinear f x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    exact ⟨fun h => h.trans_isBigO h₂, fun h => h.trans_isBigO h₁⟩
  rw [vanishingCoefficient (r := r) h₀ (fun v hv => by simp [r, hn v hv])] at he
  constructor
  · intro h
    have hd := definition_12_16_iff.mp h
    have hl : fderiv ℝ f x = partialLinear f x := by
      ext v
      rw [p736_l13 hd, partialLinear_apply]
    obtain ⟨ε, hz, ht, hε⟩ := he.mpr (hl ▸ hd.hasFDerivAt)
    refine ⟨h.1, ε, hz, ht, fun v => ?_⟩
    rw [← partialLinear_apply]
    exact sub_eq_iff_eq_add'.mp (hε v)
  · rintro ⟨_, ε, hz, ht, hε⟩
    apply definition_12_16_iff.mpr
    refine (he.mp ⟨ε, hz, ht, fun v => ?_⟩).differentiableAt
    exact sub_eq_iff_eq_add'.mpr (by rw [partialLinear_apply, hε v])

theorem exercise_12_4_2_bounds (v : Rn n) :
    ‖v‖ ≤ oneNorm v ∧ oneNorm v ≤ Real.sqrt n * ‖v‖ := exercise_11_2_6_c v

abbrev SumNormBoundsForIncrements := @exercise_12_4_2_bounds

theorem exercise_12_4_2_corrected :
    CoordinateDifferentiableAt f x ↔
      (∀ i, ∃ a, HasPartialAt f i x a) ∧
      ∃ ε : Rn n → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ h, f (x + h) - f x = (∑ i, Partial f i x * h i) + ε h * oneNorm h := by
  apply changeScale oneNorm (by simp [oneNorm])
  · exact fun v hv => norm_le_zero_iff.mp ((exercise_12_4_2_bounds v).1.trans_eq hv)
  · exact IsBigO.of_norm_le fun v => (exercise_12_4_2_bounds v).1
  · refine isBigO_iff.mpr ⟨Real.sqrt n, Eventually.of_forall fun v => ?_⟩
    obtain ⟨hv, hw⟩ := exercise_12_4_2_bounds v
    rwa [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans hv)]

abbrev RelativeErrorMayUseTheSumNorm := @exercise_12_4_2_corrected

theorem exercise_12_4_2_counterexample :
    let g : Rn 1 → ℝ := fun v => |v 0|
    Tendsto (fun v => |g v - (0 : Rn 1 →L[ℝ] ℝ) v|)
      (comap (@oneNorm 1) (𝓝 0)) (𝓝 0) ∧ ¬ CoordinateDifferentiableAt g 0 := by
  intro g
  constructor
  · simpa [oneNorm, g, Fin.sum_univ_one] using
      (tendsto_comap : Tendsto (@oneNorm 1) (comap (@oneNorm 1) (𝓝 0)) (𝓝 0))
  · intro h
    obtain ⟨d, hd⟩ := h.1 0
    have ha : HasDerivAt (abs : ℝ → ℝ) d 0 := by
      simpa [HasPartialAt, p713_l10, HasLineDerivAt, g, p667_l09, Axis, p713_l04,
        EuclideanSpace.single_apply] using hd
    exact not_differentiableAt_abs_zero ha.differentiableAt

abbrev VanishingUnscaledErrorDoesNotImplyDifferentiability := exercise_12_4_2_counterexample

theorem note_277 (v : Rn n) :
    maxNorm v ≤ ‖v‖ ∧ ‖v‖ ≤ oneNorm v ∧ oneNorm v ≤ n * maxNorm v :=
  ⟨(p672_l21 v).1, (exercise_11_2_6_c v).1, (p672_l21 v).2⟩

abbrev ThreeWayComparisonForIncrements := @note_277

theorem exercise_12_4_3 (u : ℕ → Rn n) :
    ((∀ i, Tendsto (fun k => u k i) atTop (𝓝 0)) ↔
      Tendsto (fun k => oneNorm (u k)) atTop (𝓝 0)) ∧
    (Tendsto (fun k => oneNorm (u k)) atTop (𝓝 0) ↔
      Tendsto (fun k => ‖u k‖) atTop (𝓝 0)) ∧
    (Tendsto (fun k => ‖u k‖) atTop (𝓝 0) ↔
      Tendsto (fun k => maxNorm (u k)) atTop (𝓝 0)) := by
  have h₁ := exercise_11_4_1_b_corrected u 0
  have h₂ := exercise_11_4_1_a u 0
  have h₃ := exercise_11_4_1_c u 0
  simp only [sub_zero] at h₁ h₂ h₃
  exact ⟨(theorem_11_15 (u := u) (x := 0)).symm.trans h₁,
    h₁.symm.trans h₂, h₂.symm.trans h₃⟩

abbrev FourEquivalentTestsForNullIncrements := @exercise_12_4_3

theorem exercise_12_4_3_max :
    CoordinateDifferentiableAt f x ↔
      (∀ i, ∃ a, HasPartialAt f i x a) ∧
      ∃ ε : Rn n → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ h, f (x + h) - f x = (∑ i, Partial f i x * h i) + ε h * maxNorm h := by
  have h (v : Rn n) : ‖v‖ ≤ n * maxNorm v :=
    (note_277 v).2.1.trans (note_277 v).2.2
  apply changeScale maxNorm (by simp [maxNorm])
  · exact fun v hv => norm_le_zero_iff.mp (by simpa [hv] using h v)
  · refine isBigO_iff.mpr ⟨n, Eventually.of_forall fun v => ?_⟩
    simpa only [maxNorm, norm_norm] using h v
  · exact isBigO_of_le _ fun v => by simpa only [maxNorm, norm_norm] using (note_277 v).1

abbrev RelativeErrorMayUseTheMaximumNorm := @exercise_12_4_3_max

theorem p733_l15 {g : Rn 2 → ℝ} {z : Rn 2} :
    PlanarDifferentiability g z ↔
      (∀ i, ∃ a, HasPartialAt g i z a) ∧
      ∃ ε : Rn 2 → ℝ, ε 0 = 0 ∧ Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ h, g (z + h) - g z = Partial g 0 z * h 0 + Partial g 1 z * h 1 +
          ε h * (|h 0| + |h 1|) := by
  simpa only [oneNorm, Fin.sum_univ_two] using (exercise_12_4_2_corrected (f := g) (x := z))

abbrev PlanarExpansionWithSumOfAbsoluteIncrements := @p733_l15

end Bruckner.ElementaryRealAnalysis.Chapter12
