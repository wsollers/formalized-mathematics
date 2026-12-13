import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FieldSimp

/-! §12.4.4. A directional derivative is a two-sided derivative on a unit
line. Only at differentiability points do we identify the vector of partials
with Mathlib's gradient. The maximizing direction is the *normalized* gradient. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter InnerProductGeometry
open scoped Asymptotics RealInnerProductSpace Topology

variable {n : ℕ} {f : Rn n → ℝ} {x u : Rn n} {a : ℝ}
variable {g : Rn 2 → ℝ} {z v : Rn 2}

theorem exercise_12_4_12 (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ = 1) :
    HasDirectionalAt f u x (∑ i, Partial f i x * u i) :=
  p717_l53 hf hu

abbrev DirectionalDerivativeByAllPartialDerivatives := @exercise_12_4_12

abbrev p740_l37 := @exercise_12_4_12

abbrev PlanarFormulaExtendsToEveryDimension := @p740_l37

theorem p739_l25 (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ = 1) :
    HasDirectionalAt f u x a ↔ a = ∑ i, Partial f i x * u i := by
  have h := exercise_12_4_12 hf hu
  exact ⟨fun ha => ha.2.unique h.2, fun e => e.symm ▸ h⟩

abbrev AllUnitDirectionsHaveThePrescribedRate := @p739_l25

theorem theorem_12_18 (hg : DifferentiableAt ℝ g z) (hv : ‖v‖ = 1) :
    HasDirectionalAt g v z (Partial g 0 z * v 0 + Partial g 1 z * v 1) := by
  simpa only [Fin.sum_univ_two] using exercise_12_4_12 hg hv

abbrev DirectionalDerivativeInThePlane := @theorem_12_18

abbrev p740_l44 (g : Rn n → ℝ) (y : Rn n) : Rn n := gradient g y

abbrev GradientVector := @p740_l44

theorem p740_l44_coordinates (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    gradient f x i = Partial f i x := by
  change gradient f x i = lineDeriv ℝ f x (Axis i)
  rw [hf.lineDeriv_eq_fderiv, hf.hasGradientAt.fderiv_apply, Axis, p713_l04,
    EuclideanSpace.inner_single_right]
  simp

abbrev GradientCoordinatesAreThePartials := @p740_l44_coordinates

theorem p740_l05 (hg : DifferentiableAt ℝ g z) :
    ∃ ε : Rn 2 → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ h : Rn 2,
      g (z + h) - g z = Partial g 0 z * h 0 + Partial g 1 z * h 1 +
        ε h * (|h 0| + |h 1|) := by
  let R := fun h : Rn 2 => g (z + h) - g z - (Partial g 0 z * h 0 + Partial g 1 z * h 1)
  let L := fun h : Rn 2 => |h 0| + |h 1|
  have hL (h : Rn 2) : ‖h‖ ≤ L h := by
    simpa only [L, oneNorm, Fin.sum_univ_two] using (exercise_11_2_6_c h).1
  have hr : R =o[𝓝 0] (fun h : Rn 2 => h) := by
    simpa only [R, p668_l05, Fin.sum_univ_two, p740_l44_coordinates hg] using
      (hasGradientAt_iff_isLittleO_nhds_zero.mp hg.hasGradientAt)
  have he : R =o[𝓝 0] L := hr.trans_isBigO <| Asymptotics.isBigO_of_le _ fun h =>
    (hL h).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  refine ⟨fun h => R h / L h, he.tendsto_div_nhds_zero, ?_⟩
  intro h
  by_cases hz : h = 0
  · simp [hz]
  have hn := ((norm_pos_iff.mpr hz).trans_le (hL h)).ne'
  change g (z + h) - g z = Partial g 0 z * h 0 + Partial g 1 z * h 1 + R h / L h * L h
  rw [div_mul_cancel₀ _ hn]
  dsimp only [R]
  ring

abbrev PlanarIncrementWithVanishingRelativeError := @p740_l05

theorem p740_l09 (hg : DifferentiableAt ℝ g z) (v : Rn 2) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ ∀ t : ℝ,
      g (z + t • v) - g z = Partial g 0 z * (t * v 0) + Partial g 1 z * (t * v 1) +
        ε t * (|t * v 0| + |t * v 1|) := by
  obtain ⟨e, he, h⟩ := p740_l05 hg
  have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (hc.tendsto 0)
  exact ⟨fun t => e (t • v), he.comp ht, fun t => h (t • v)⟩

abbrev RestrictTheIncrementToALine := @p740_l09

theorem p740_l22 {ε : ℝ → ℝ} (he : Tendsto ε (𝓝 0) (𝓝 0)) (c : ℝ) :
    (∀ t : ℝ, t ≠ 0 → |(|t| / t)| = 1) ∧
    Tendsto (fun t => ε t * (|t| / t) * c) (𝓝[≠] 0) (𝓝 0) := by
  have h (t : ℝ) (ht : t ≠ 0) : |(|t| / t)| = 1 := by
    rw [abs_div, abs_abs, div_self (abs_pos.mpr ht).ne']
  have h₀ : Tendsto ε (𝓝[≠] 0) (𝓝 0) := he.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun t => ε t * c) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using h₀.mul_const c
  refine ⟨h, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine (tendsto_zero_iff_norm_tendsto_zero.mp hc).congr' (eventually_nhdsWithin_of_forall ?_)
  intro t ht
  simp only [Real.norm_eq_abs, abs_mul, h t ht, mul_one]

abbrev SignFactorPreservesVanishingError := @p740_l22

theorem p740_l13 (hg : DifferentiableAt ℝ g z) (v : Rn 2) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧
      (∀ t : ℝ, t ≠ 0 → (g (z + t • v) - g z) / t =
        Partial g 0 z * v 0 + Partial g 1 z * v 1 + ε t * (|t| / t) * (|v 0| + |v 1|)) ∧
      Tendsto (fun t : ℝ => (g (z + t • v) - g z) / t) (𝓝[≠] 0)
        (𝓝 (Partial g 0 z * v 0 + Partial g 1 z * v 1)) := by
  obtain ⟨ε, he, h⟩ := p740_l09 hg v
  have hq (t : ℝ) (ht : t ≠ 0) : (g (z + t • v) - g z) / t =
      Partial g 0 z * v 0 + Partial g 1 z * v 1 + ε t * (|t| / t) * (|v 0| + |v 1|) := by
    rw [h, abs_mul, abs_mul]
    field_simp <;> ring
  refine ⟨ε, he, hq, ?_⟩
  have hl := (p740_l22 he (|v 0| + |v 1|)).2.const_add (Partial g 0 z * v 0 + Partial g 1 z * v 1)
  rw [add_zero] at hl
  exact hl.congr' (eventually_nhdsWithin_of_forall fun t ht => (hq t ht).symm)

abbrev PlanarQuotientAndItsTwoSidedLimit := @p740_l13

/- The proof's final line drops the subscript on its second partial.
The constant function one on the vertical line detects that misprint. -/
theorem p740_l34_counterexample :
    ∃ (g : Rn 2 → ℝ) (v : Rn 2), DifferentiableAt ℝ g 0 ∧ ‖v‖ = 1 ∧
      ¬ Tendsto (fun t : ℝ => (g (0 + t • v) - g 0) / t) (𝓝[≠] 0)
        (𝓝 (Partial g 0 0 * v 0 + g 0 * v 1)) := by
  refine ⟨fun _ => 1, !₂[0, 1], differentiableAt_const _, ?_, ?_⟩
  · rw [note_275, Fin.sum_univ_two]
    change (0 : ℝ) ^ 2 + 1 ^ 2 = 1
    norm_num
  · intro h
    change Tendsto (fun t : ℝ => (1 - 1) / t) (𝓝[≠] 0)
      (𝓝 (Partial (fun _ : Rn 2 => 1) 0 0 * 0 + 1 * 1)) at h
    simp only [mul_zero, one_mul, zero_add, sub_self, zero_div] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

abbrev FunctionValueCannotReplaceSecondPartial := p740_l34_counterexample

theorem p740_l34_corrected (hg : DifferentiableAt ℝ g z) (hv : ‖v‖ = 1) :
    Tendsto (fun t : ℝ => (g (z + t • v) - g z) / t) (𝓝[≠] 0)
      (𝓝 (Partial g 0 z * v 0 + Partial g 1 z * v 1)) :=
  (exercise_12_2_6.mp (theorem_12_18 hg hv)).2

abbrev SecondCoefficientIsTheSecondPartial := @p740_l34_corrected

theorem p740_l40 (hg : DifferentiableAt ℝ g z) (hv : ‖v‖ = 1) :
    HasDirectionalAt g v z ⟪(!₂[Partial g 0 z, Partial g 1 z] : Rn 2), v⟫_ℝ := by
  rw [p668_l05, Fin.sum_univ_two]
  exact theorem_12_18 hg hv

abbrev PlanarRateAsDotProductOfPartials := @p740_l40

theorem p741_l08 (hf : DifferentiableAt ℝ f x) (hu : ‖u‖ = 1) :
    HasDirectionalAt f u x ⟪gradient f x, u⟫_ℝ := by
  rw [inner_gradient_left]
  exact ⟨hu, hf.hasFDerivAt.hasLineDerivAt u⟩

abbrev DirectionalDerivativeIsGradientDotDirection := @p741_l08

theorem p741_l07 (hf : DifferentiableAt ℝ f x) (hg : gradient f x ≠ 0) (hu : ‖u‖ = 1) :
    0 < ‖gradient f x‖ * ‖u‖ ∧
    ⟪gradient f x, u⟫_ℝ = ‖gradient f x‖ * ‖u‖ * Real.cos (angle (gradient f x) u) ∧
    HasDirectionalAt f u x (‖gradient f x‖ * Real.cos (angle (gradient f x) u)) := by
  have he : ⟪gradient f x, u⟫_ℝ = ‖gradient f x‖ * ‖u‖ * Real.cos (angle (gradient f x) u) :=
    (cos_angle_mul_norm_mul_norm _ _).symm.trans (mul_comm _ _)
  refine ⟨by rw [hu, mul_one]; exact norm_pos_iff.mpr hg, he, ?_⟩
  rw [hu, mul_one] at he
  rw [← he]
  exact p741_l08 hf hu

abbrev DirectionalDerivativeByGradientLengthAndAngle := @p741_l07

theorem p741_l12 (hf : DifferentiableAt ℝ f x) (hg : gradient f x ≠ 0)
    (hd : HasDirectionalAt f u x a) :
    a ≤ ‖gradient f x‖ ∧
    (a = ‖gradient f x‖ ↔ angle (gradient f x) u = 0) ∧
    (Real.cos (angle (gradient f x) u) ≤ 1 ∧
      (Real.cos (angle (gradient f x) u) = 1 ↔ angle (gradient f x) u = 0)) ∧
    (angle (gradient f x) u = 0 ↔ u = NormedSpace.normalize (gradient f x)) := by
  have hu := hd.1
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have ha := hd.2.unique (p741_l08 hf hu).2
  rw [ha]
  refine ⟨?_, ?_, ⟨Real.cos_le_one _, cos_eq_one_iff_angle_eq_zero⟩, ?_⟩
  · simpa only [hu, mul_one] using real_inner_le_norm (gradient f x) u
  · simpa only [hu, mul_one] using inner_eq_mul_norm_iff_angle_eq_zero hg hu₀
  · constructor
    · intro h
      apply eq_of_angle_eq_zero_of_norm_eq
      · rw [angle_normalize_right, angle_comm, h]
      · exact hu.trans (NormedSpace.norm_normalize hg).symm
    · rintro rfl
      rw [angle_normalize_right, angle_self hg]

abbrev MaximumRateExactlyAtZeroAngle := @p741_l12

theorem p741_l14 (hf : DifferentiableAt ℝ f x) (hg : gradient f x ≠ 0) :
    HasDirectionalAt f (NormedSpace.normalize (gradient f x)) x ‖gradient f x‖ ∧
    IsGreatest {b : ℝ | ∃ w, HasDirectionalAt f w x b} ‖gradient f x‖ := by
  have hd := p741_l08 hf (NormedSpace.norm_normalize hg)
  have he := (p741_l12 hf hg hd).2.1.mpr (by rw [angle_normalize_right, angle_self hg])
  rw [he] at hd
  refine ⟨hd, ⟨_, hd⟩, ?_⟩
  rintro b ⟨w, hw⟩
  exact (p741_l12 hf hg hw).1

abbrev NormalizedGradientAttainsGreatestRate := @p741_l14

theorem theorem_12_19 {D : Set (Rn n)} (hD : IsOpen D) (hf : DifferentiableOn ℝ f D)
    (hx : x ∈ D) (hg : gradient f x ≠ 0) :
    IsGreatest {b : ℝ | ∃ w, HasDirectionalAt f w x b} ‖gradient f x‖ ∧
    ∀ w, HasDirectionalAt f w x ‖gradient f x‖ ↔ w = NormedSpace.normalize (gradient f x) := by
  have h := hf.differentiableAt (hD.mem_nhds hx)
  have hm := p741_l14 h hg
  refine ⟨hm.2, fun w => ⟨fun hw => ?_, fun e => e.symm ▸ hm.1⟩⟩
  have hs := p741_l12 h hg hw
  exact hs.2.2.2.mp (hs.2.1.mp rfl)

abbrev UniqueDirectionOfGreatestIncreaseOnOpenSet := @theorem_12_19

end Bruckner.ElementaryRealAnalysis.Chapter12
