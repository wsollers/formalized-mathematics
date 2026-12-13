import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring

/-! §12.4.6. Take the exceptional coordinate step first, from the given point.
Only the subsequent steps use derivatives at moving base points. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Asymptotics Filter Set
open scoped Topology

variable {n : ℕ} {f : Rn n → ℝ} {x : Rn n} {i j : Fin n}

namespace SufficientProof

theorem coordinate (i : Fin n) :
    Tendsto (fun h : Rn n => h i) (𝓝 0) (𝓝 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).tendsto (0 : Rn n)

theorem step (i : Fin n) :
    Tendsto (fun h : Rn n => h i • Axis i) (𝓝 0) (𝓝 0) := by
  simpa only [zero_smul] using (coordinate i).smul (tendsto_const_nhds (x := Axis i))

theorem bound (i : Fin n) :
    (fun h : Rn n => h i) =O[𝓝 0] fun h => h :=
  isBigO_of_le _ fun h => PiLp.norm_apply_le h i

end SufficientProof

theorem p745_l20 (g : Rn 2 → ℝ) (z h : Rn 2) :
    g (z + h) - g z =
      (g (z + h 1 • Axis 1 + h 0 • Axis 0) - g (z + h 1 • Axis 1)) +
      (g (z + h 1 • Axis 1) - g z) := by
  have hs := expandAxes h
  rw [Fin.sum_univ_two, add_comm] at hs
  rw [add_assoc z, hs]
  ring

abbrev SplitPlanarIncrementIntoTwoAxisSteps := p745_l20

/-- (33), parametrized on the unit interval even for negative or zero increments. -/
theorem p745_l24 (y : Rn n) (i : Fin n) (u : ℝ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, HasPartialAt f i (y + t • (u • Axis i)) a) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      f (y + u • Axis i) - f y = Partial f i (y + t • (u • Axis i)) * u := by
  let g (t : ℝ) := f (y + t • (u • Axis i))
  let d (t : ℝ) := u * Partial f i (y + t • (u • Axis i))
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (d t) t := by
    intro t ht
    obtain ⟨a, ha⟩ := hd t ht
    have hu := ha.smul u
    rw [← p713_l18 ha] at hu
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [g, d, add_smul, ← add_assoc, smul_eq_mul] using
      hasLineDerivAt_iff_isLittleO_nhds_zero.mp hu
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg s (Ioo_subset_Icc_self hs))
  refine ⟨t, ht, ?_⟩
  rw [mul_comm _ u]
  simpa only [g, d, one_smul, zero_smul, add_zero, sub_zero, div_one] using he.symm

abbrev MeanValueForACoordinateIncrement := @p745_l24

/-- (34). Both endpoints eventually lie in the same small ball, hence so
does every possible intermediate point. The moving base `y` need only tend to `x`. -/
theorem p746_l04 {y : Rn n → Rn n} (hy : Tendsto y (𝓝 0) (𝓝 x))
    (hd : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f i z a) (hc : ContinuousAt (Partial f i) x) :
    (fun h : Rn n => f (y h + h i • Axis i) - f (y h) - Partial f i x * h i)
      =o[𝓝 0] fun h => h i := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hd.and (Metric.tendsto_nhds.mp hc.tendsto ε hε))
  have hy' : Tendsto (fun h : Rn n => y h + h i • Axis i) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using hy.add (SufficientProof.step i)
  filter_upwards [hy.eventually (Metric.ball_mem_nhds x hr),
    hy'.eventually (Metric.ball_mem_nhds x hr)] with h h₀ h₁
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      y h + t • (h i • Axis i) ∈ Metric.ball x r := by
    simpa only [add_sub_cancel_left] using (convex_ball x r).add_smul_sub_mem h₀ h₁ ht
  obtain ⟨t, ht, he⟩ := p745_l24 (f := f) (y h) i (h i)
    (fun s hs => (hball _ (hseg s hs)).1)
  have hsmall := (hball _ (hseg t (Ioo_subset_Icc_self ht))).2
  rw [dist_eq_norm] at hsmall
  rw [he, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

abbrev MovingBaseErrorFromOneContinuousPartial := @p746_l04

/-- (35). No derivative of the exceptional slice away from zero is used. -/
theorem p746_l08 (hj : ∃ a, HasPartialAt f j x a) :
    (fun h : Rn n => f (x + h j • Axis j) - f x - Partial f j x * h j)
      =o[𝓝 0] fun h => h j := by
  obtain ⟨a, ha⟩ := hj
  rw [p713_l18 ha]
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    (hasLineDerivAt_iff_isLittleO_nhds_zero.mp ha).comp_tendsto (SufficientProof.coordinate j)

abbrev FixedBaseErrorFromOneFinitePartial := @p746_l08

section Plane

variable {g : Rn 2 → ℝ} {z : Rn 2}

theorem p746_l15 (hd : ∀ᶠ y in 𝓝 z, ∃ a, HasPartialAt g 0 y a)
    (hc : ContinuousAt (Partial g 0) z) (hj : ∃ a, HasPartialAt g 1 z a) :
    ∃ e d : Rn 2 → ℝ, Tendsto e (𝓝 0) (𝓝 0) ∧ Tendsto d (𝓝 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝 (0 : Rn 2), g (z + h) - g z =
        Partial g 0 z * h 0 + Partial g 1 z * h 1 + (e h * h 0 + d h * h 1) := by
  have hy : Tendsto (fun h : Rn 2 => z + h 1 • Axis 1) (𝓝 0) (𝓝 z) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := z)).add (SufficientProof.step (1 : Fin 2))
  obtain ⟨e, he, heq⟩ := (p746_l04 hy hd hc).exists_eq_mul
  obtain ⟨d, hd', hdq⟩ := (p746_l08 hj).exists_eq_mul
  refine ⟨e, d, he, hd', ?_⟩
  filter_upwards [heq, hdq] with h h₁ h₂
  simp only [Pi.mul_apply] at h₁ h₂
  rw [p745_l20, ← h₁, ← h₂]
  ring

abbrev PlanarIncrementWithTwoVanishingCoefficients := @p746_l15

/-- Combine the errors without dividing by either individual coordinate. -/
theorem p746_l20 (a b h k : ℝ) :
    let e := (a * h + b * k) / (|h| + |k|)
    a * h + b * k = e * (|h| + |k|) ∧ |e| ≤ |a| + |b| := by
  dsimp only
  by_cases hd : |h| + |k| = 0
  · obtain ⟨hh, hk⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg h) (abs_nonneg k)).mp hd
    simp [abs_eq_zero.mp hh, abs_eq_zero.mp hk, add_nonneg (abs_nonneg a) (abs_nonneg b)]
  have hp := lt_of_le_of_ne (add_nonneg (abs_nonneg h) (abs_nonneg k)) (Ne.symm hd)
  refine ⟨(div_mul_cancel₀ _ hd).symm, ?_⟩
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg k)) (abs_nonneg a))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg h)) (abs_nonneg b))

abbrev NormalizeTwoCoordinateErrors := p746_l20

theorem p745_l12 (hd : ∀ᶠ y in 𝓝 z, ∃ a, HasPartialAt g 0 y a)
    (hc : ContinuousAt (Partial g 0) z) (hj : ∃ a, HasPartialAt g 1 z a) :
    ∃ ε : Rn 2 → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝 (0 : Rn 2), g (z + h) - g z =
        Partial g 0 z * h 0 + Partial g 1 z * h 1 + ε h * (|h 0| + |h 1|) := by
  obtain ⟨e, d, he, hd', heq⟩ := p746_l15 hd hc hj
  refine ⟨fun h => (e h * h 0 + d h * h 1) / (|h 0| + |h 1|), ?_, ?_⟩
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (g := fun h => |e h| + |d h|) (fun _ => abs_nonneg _)
      (fun h => (p746_l20 (e h) (d h) (h 0) (h 1)).2) ?_
    simpa only [abs_zero, zero_add] using he.abs.add hd'.abs
  · filter_upwards [heq] with h hh
    exact hh.trans (congrArg (fun v => Partial g 0 z * h 0 + Partial g 1 z * h 1 + v)
      (p746_l20 (e h) (d h) (h 0) (h 1)).1)

abbrev PlanarExpansionWithOneVanishingCoefficient := @p745_l12

end Plane

/-- Note 281. At every stage the partial increment contains the exceptional
coordinate `j`. The induction adds only coordinates with a nearby partial. -/
theorem note_281 (j : Fin n) (hj : ∃ a, HasPartialAt f j x a)
    (hrest : ∀ i, i ≠ j →
      (∀ᶠ y in 𝓝 x, ∃ a, HasPartialAt f i y a) ∧ ContinuousAt (Partial f i) x) :
    HasFDerivAt f (innerSL ℝ (WithLp.toLp 2 (fun i => Partial f i x) : Rn n)) x := by
  have aux : ∀ s : Finset (Fin n), j ∉ s →
      (fun h : Rn n => f (x + ∑ k ∈ insert j s, h k • Axis k) - f x -
        ∑ k ∈ insert j s, Partial f k x * h k) =o[𝓝 0] fun h => h := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using (p746_l08 hj).trans_isBigO (SufficientProof.bound j)
    | @insert i s hi ih =>
      intro hjs
      have hij : i ≠ j := fun he => hjs (Finset.mem_insert.mpr (Or.inl he.symm))
      have hs : j ∉ s := fun h => hjs (Finset.mem_insert.mpr (Or.inr h))
      have hi' : i ∉ insert j s := by simp [hij, hi]
      let y (h : Rn n) := x + ∑ k ∈ insert j s, h k • Axis k
      have hy : Tendsto y (𝓝 0) (𝓝 x) := by
        have hcont : Continuous y := continuous_const.add
          (continuous_finsetSum (insert j s) fun k _ =>
            (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).smul
              (continuous_const (y := Axis k)))
        simpa [y] using hcont.tendsto (0 : Rn n)
      obtain ⟨hd, hc⟩ := hrest i hij
      have hstep := (p746_l04 hy hd hc).trans_isBigO (SufficientProof.bound i)
      rw [Finset.insert_comm j i s]
      apply (hstep.add (ih hs)).congr_left
      intro h
      dsimp only [y]
      rw [Finset.sum_insert hi', Finset.sum_insert hi', add_comm (h i • Axis i), ← add_assoc x]
      ring
  have hfull := aux (Finset.univ.erase j) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase (Finset.mem_univ j)] at hfull
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply hfull.congr_left
  intro h
  simp only [expandAxes, innerSL_apply_apply, p668_l05, PiLp.toLp_apply]

abbrev DerivativeFromAllButOneContinuousPartial := @note_281

theorem exercise_12_4_16 (j : Fin n) (hj : ∃ a, HasPartialAt f j x a)
    (hrest : ∀ i, i ≠ j →
      (∀ᶠ y in 𝓝 x, ∃ a, HasPartialAt f i y a) ∧ ContinuousAt (Partial f i) x) :
    DifferentiableAt ℝ f x :=
  (note_281 j hj hrest).differentiableAt

abbrev DifferentiabilityFromAllButOneContinuousPartial := @exercise_12_4_16

theorem theorem_12_21 {g : Rn 2 → ℝ} {z : Rn 2}
    (h : ((∀ᶠ y in 𝓝 z, ∃ a, HasPartialAt g 0 y a) ∧ ContinuousAt (Partial g 0) z ∧
           (∃ a, HasPartialAt g 1 z a)) ∨
         ((∀ᶠ y in 𝓝 z, ∃ a, HasPartialAt g 1 y a) ∧ ContinuousAt (Partial g 1) z ∧
           (∃ a, HasPartialAt g 0 z a))) :
    DifferentiableAt ℝ g z := by
  rcases h with ⟨hd, hc, hj⟩ | ⟨hd, hc, hj⟩
  · apply exercise_12_4_16 1 hj
    intro i hi
    fin_cases i
    · exact ⟨hd, hc⟩
    · exact (hi rfl).elim
  · apply exercise_12_4_16 0 hj
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨hd, hc⟩

abbrev EitherContinuousPartialSufficesInThePlane := @theorem_12_21

end Bruckner.ElementaryRealAnalysis.Chapter12
