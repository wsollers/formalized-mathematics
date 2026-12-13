import Bruckner.ElementaryRealAnalysis.Chapter12.ChainExamples
import Mathlib.Analysis.Calculus.DSlope

/-! §12.5.2. The parameter increment is signed, the displacement
norm is not. The error coefficient is defined even when the path
returns to its base point at arbitrarily small nonzero times. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter
open scoped Topology

variable {x y : ℝ → ℝ} {F : Rn 2 → ℝ} {t a b : ℝ}

private theorem quotientLimit (hx : HasDerivAt x a t) :
    Tendsto (fun h => (x (t + h) - x t) / h) (𝓝[≠] 0) (𝓝 a) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using hx.tendsto_slope_zero

-- (47), its specialization to the curve, and division by the time step in (48).
theorem p756_l26 (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    (hF : DifferentiableAt ℝ F !₂[x t, y t]) :
    let γ := fun u => (!₂[x u, y u] : Rn 2)
    let Δ := fun h => γ (t + h) - γ t
    let A := Partial F 0 (γ t)
    let B := Partial F 1 (γ t)
    Tendsto Δ (𝓝 0) (𝓝 0) ∧
    ∃ ε : Rn 2 → ℝ, Tendsto ε (𝓝 0) (𝓝 0) ∧ Tendsto (ε ∘ Δ) (𝓝 0) (𝓝 0) ∧
      (∀ v : Rn 2, F (γ t + v) - F (γ t) = A * v 0 + B * v 1 + ε v * (|v 0| + |v 1|)) ∧
      ∀ h : ℝ, h ≠ 0 →
        (F (γ (t + h)) - F (γ t)) / h =
          A * ((x (t + h) - x t) / h) + B * ((y (t + h) - y t) / h) +
            ε (Δ h) * (|x (t + h) - x t| / h + |y (t + h) - y t| / h) := by
  intro γ Δ A B
  have hγ : ContinuousAt γ t := (ChainExamples.pair hx hy).continuousAt
  have ht : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_def, add_zero] using (continuous_const.add continuous_id :
      Continuous (fun h : ℝ => t + h)).tendsto 0
  have hΔ : Tendsto Δ (𝓝 0) (𝓝 0) := by
    simpa only [sub_self, Function.comp_def, Δ] using
      (hγ.tendsto.comp ht).sub (tendsto_const_nhds (x := γ t))
  obtain ⟨ε, hε, he⟩ := p747_l21 hF
  refine ⟨hΔ, ε, hε, hε.comp hΔ, he, fun h _ => ?_⟩
  have hinc : F (γ t + Δ h) - F (γ t) =
      A * (Δ h) 0 + B * (Δ h) 1 + ε (Δ h) * (|(Δ h) 0| + |(Δ h) 1|) := he (Δ h)
  have hv : γ t + Δ h = γ (t + h) := by
    dsimp only [Δ]
    rw [add_comm, sub_add_cancel]
  rw [hv] at hinc
  rw [hinc]
  change (A * (x (t + h) - x t) + B * (y (t + h) - y t) +
      ε (Δ h) * (|x (t + h) - x t| + |y (t + h) - y t|)) / h = _
  simp only [div_eq_mul_inv]
  ring

abbrev PullBackThePlanarRemainderAndDivide := @p756_l26

-- The bare parentheses have limits ±(|a|+|b|), without ε.
theorem p756_l48_corrected (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    let Q := fun h => |x (t + h) - x t| / h + |y (t + h) - y t| / h
    Tendsto Q (𝓝[>] 0) (𝓝 (|a| + |b|)) ∧
    Tendsto Q (𝓝[<] 0) (𝓝 (-(|a| + |b|))) := by
  intro Q
  have h := (quotientLimit hx).abs.add (quotientLimit hy).abs
  constructor
  · refine (h.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Q]
    rw [abs_div, abs_div, abs_of_pos hu]
  · refine (h.neg.mono_left (nhdsLT_le_nhdsNE 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
    dsimp only [Q]
    rw [abs_div, abs_div, abs_of_neg hu, div_neg, div_neg]
    ring

abbrev SignedDisplacementFactorHasOppositeOneSidedLimits := @p756_l48_corrected

-- Take F(x,y) = x and (x(t),y(t)) = (t,0) at t = 0. In (47) ε = 0
-- identically, but the factor in parentheses has neither limit equal to zero.
theorem p756_l48_counterexample :
    let P := fun q : Rn 2 => q 0
    let Q := fun h : ℝ => |h| / h + |(0 : ℝ)| / h
    DifferentiableAt ℝ P 0 ∧
    (∀ v : Rn 2, P (0 + v) - P 0 = 1 * v 0 + 0 * v 1 + 0 * (|v 0| + |v 1|)) ∧
    HasDerivAt (fun t : ℝ => t) 1 0 ∧ HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 ∧
    ¬ Tendsto Q (𝓝[>] 0) (𝓝 0) ∧ ¬ Tendsto Q (𝓝[<] 0) (𝓝 0) := by
  intro P Q
  have hx := hasDerivAt_id' (0 : ℝ)
  have hy := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have h : Tendsto Q (𝓝[>] 0) (𝓝 1) ∧ Tendsto Q (𝓝[<] 0) (𝓝 (-1)) := by
    simpa [Q] using p756_l48_corrected hx hy
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt,
    fun v => ?_, hx, hy, fun he => one_ne_zero (tendsto_nhds_unique h.1 he),
    fun he => neg_ne_zero.mpr one_ne_zero (tendsto_nhds_unique h.2 he)⟩
  simp [P]

abbrev AZeroRemainderNeedNotMeanAZeroFactor := p756_l48_counterexample

theorem p756_l103 (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    {E : ℝ → ℝ} (hE : Tendsto E (𝓝 0) (𝓝 0)) :
    Tendsto (fun h => E h * (|x (t + h) - x t| / h + |y (t + h) - y t| / h))
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hr, hl⟩ := p756_l48_corrected hx hy
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · simpa only [zero_mul] using (hE.mono_left nhdsWithin_le_nhds).mul hl
  · simpa only [zero_mul] using (hE.mono_left nhdsWithin_le_nhds).mul hr

abbrev VanishingErrorOnBothSides := @p756_l103

theorem p756_l104 (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    (hF : DifferentiableAt ℝ F !₂[x t, y t]) :
    let z := fun u => F !₂[x u, y u]
    let d := Partial F 0 !₂[x t, y t] * a + Partial F 1 !₂[x t, y t] * b
    Tendsto (fun h => (z (t + h) - z t) / h) (𝓝[≠] 0) (𝓝 d) ∧ HasDerivAt z d t := by
  intro z d
  obtain ⟨_, ε, _, hE, _, heq⟩ := p756_l26 hx hy hF
  have h := (((quotientLimit hx).const_mul (Partial F 0 !₂[x t, y t])).add
    ((quotientLimit hy).const_mul (Partial F 1 !₂[x t, y t]))).add (p756_l103 hx hy hE)
  rw [add_zero] at h
  have hz : Tendsto (fun h => (z (t + h) - z t) / h) (𝓝[≠] 0) (𝓝 d) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    exact (heq u hu).symm
  refine ⟨hz, hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  simpa only [smul_eq_mul, div_eq_inv_mul] using hz

abbrev TwoPathChainByTakingTheIncrementLimit := @p756_l104

-- A different chain, (44). Factor the composite quotient using the
-- continuous extension of the outer secant slope. This does not require
-- cancelling the intermediate increment when it happens to be zero.
theorem exercise_12_5_5 {u : Rn 2 → ℝ} {G : ℝ → ℝ} {p : Rn 2} {i : Fin 2}
    (hu : HasLineDerivAt ℝ u a p (Axis i)) (hG : HasDerivAt G b (u p)) :
    let w := fun h : ℝ => u (p + h • Axis i)
    (∀ h : ℝ, (G (w h) - G (u p)) / h = dslope G (u p) (w h) * ((w h - u p) / h)) ∧
    Tendsto (fun h => dslope G (u p) (w h)) (𝓝[≠] 0) (𝓝 b) ∧
    HasLineDerivAt ℝ (fun q => G (u q)) (b * a) p (Axis i) := by
  intro w
  have hw : HasDerivAt w a 0 := hu
  have hw₀ : w 0 = u p := by simp [w]
  have ht : Tendsto w (𝓝[≠] 0) (𝓝 (u p)) := by
    rw [← hw₀]
    exact hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hσ : Tendsto (fun h => dslope G (u p) (w h)) (𝓝[≠] 0) (𝓝 b) := by
    have hc := (continuousAt_dslope_same.mpr hG.differentiableAt).tendsto
    rw [dslope_same, hG.deriv] at hc
    exact hc.comp ht
  have he (h : ℝ) :
      (G (w h) - G (u p)) / h = dslope G (u p) (w h) * ((w h - u p) / h) := by
    rw [← sub_smul_dslope G (u p) (w h), smul_eq_mul, mul_comm (w h - u p), mul_div_assoc]
  refine ⟨he, hσ, p713_l12.mpr ?_⟩
  exact (hσ.mul (p713_l12.mp hu)).congr' (Eventually.of_forall fun h => (he h).symm)

abbrev ScalarOuterChainByExtendedSecantSlopes := @exercise_12_5_5

end Bruckner.ElementaryRealAnalysis.Chapter12
