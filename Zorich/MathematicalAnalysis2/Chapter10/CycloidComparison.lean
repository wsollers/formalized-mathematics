import Zorich.MathematicalAnalysis2.Chapter10.CycloidDifference
import Mathlib.Order.Interval.Set.Infinite

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

variable {g r a b u v δ : ℝ} {p : descentTrack}

-- PDF 112:53–113:5. Keep a small phase offset δ for now, so
-- the comparison does not divide by zero at the initial cusp.
theorem cycloidComparison (gravity : 0 < g) (radius : 0 < r)
    (path : AdmissibleDescent g a b p) (left : u ∈ Icc a b) (right : v ∈ Icc a b)
    (ordered : u ≤ v) (first : 0 < descentPhase g r a p u + δ)
    (last : descentPhase g r a p v + δ < π) :
    cycloidDifference r (descentPhase g r a p u + δ) (p u) ≤
      cycloidDifference r (descentPhase g r a p v + δ) (p v) := by
  let s := fun t => descentPhase g r a p t + δ
  have subset : Icc u v ⊆ Icc a b := Icc_subset_Icc left.1 right.2
  have increasing := phaseMonotone path r
  have range (t : ℝ) (inside : t ∈ Icc u v) : s t ∈ Ioo 0 π :=
    ⟨first.trans_le (add_le_add_left (increasing left (subset inside) inside.1) δ),
      lt_of_le_of_lt (add_le_add_left (increasing (subset inside) right inside.2) δ) last⟩
  have argument : ContinuousOn s (Icc u v) :=
    ((phaseContinuous path (left.1.trans left.2) r).mono subset).add continuousOn_const
  have cotangent : ContinuousOn (phaseCotangent ∘ s) (Icc u v) :=
    (continuous_cos.comp_continuousOn argument).div (continuous_sin.comp_continuousOn argument)
      (fun t ht => (sin_pos_of_pos_of_lt_pi (range t ht).1 (range t ht).2).ne')
  have position := path.continuous.mono subset
  have continuous : ContinuousOn (fun t => cycloidDifference r (s t) (p t)) (Icc u v) :=
    ((continuousOn_const.mul argument).sub (position.fst.mul cotangent)).sub position.snd
  obtain ⟨E, finite, regular⟩ := path.smooth
  apply descentIncrementNonnegative finite ordered continuous
  intro t interior good
  have inside : t ∈ Ioo a b := ⟨left.1.trans_lt interior.1, interior.2.trans_le right.2⟩
  obtain ⟨depth, smooth⟩ := regular t inside good
  obtain ⟨rate, forward, speed⟩ := phaseDerivative gravity radius path inside depth smooth
  exact cycloidDifferenceRate radius depth smooth (rate.add_const δ)
    forward speed (range t (Ioo_subset_Icc_self interior))

-- Clear the sine before letting the offset decrease to zero.
-- This also gives a useful conclusion at zero elapsed time.
theorem phaseLowerBound (gravity : 0 < g) (radius : 0 < r)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (member : v ∈ Icc a b) (last : descentPhase g r a p v < π) :
    let θ := descentPhase g r a p v
    (p v).1 * cos θ ≤ (2 * r * θ - (p v).2) * sin θ := by
  intro θ
  have left := left_mem_Icc.mpr (member.1.trans member.2)
  have nonneg := phaseMonotone path r left member member.1
  rw [phaseStart] at nonneg
  have lower (δ : ℝ) (positive : 0 < δ) (limit : θ + δ < π) :
      (p v).1 * cos (θ + δ) ≤ (2 * r * θ - (p v).2) * sin (θ + δ) := by
    have comparison := cycloidComparison gravity radius path left member member.1
      (δ := δ) (by rw [phaseStart, zero_add]; exact positive) limit
    rw [phaseStart, origin, cycloidDifference, cycloidDifference] at comparison
    change 2 * r * (0 + δ) - 0 * _ - 0 ≤
      2 * r * (θ + δ) - (p v).1 * (cos (θ + δ) / sin (θ + δ)) - (p v).2 at comparison
    have sine := sin_pos_of_pos_of_lt_pi (add_pos_of_nonneg_of_pos nonneg positive) limit
    rw [zero_mul, sub_zero, sub_zero, zero_add, ← mul_div_assoc] at comparison
    apply (div_le_iff₀ sine).mp
    linarith
  have bound : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (p v).1 * cos (θ + δ) ≤ (2 * r * θ - (p v).2) * sin (θ + δ) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < π - θ from sub_pos.mpr last))]
      with δ positive upper
    exact lower δ positive (by change δ < π - θ at upper; linarith)
  have argument : Tendsto (fun δ : ℝ => θ + δ) (𝓝[>] 0) (𝓝 θ) := by
    have result := (continuous_const.add continuous_id : Continuous
      (fun δ : ℝ => θ + δ)).tendsto 0
    simp only [Pi.add_apply, add_zero] at result
    exact result.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul ((continuous_cos.tendsto θ).comp argument))
    (tendsto_const_nhds.mul ((continuous_sin.tendsto θ).comp argument)) bound

-- A nontrivial initial interval includes a positive-depth
-- point, where the preceding inequality excludes zero time.
theorem phasePositive (gravity : 0 < g) (radius : 0 < r)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (member : v ∈ Ioc a b) : 0 < descentPhase g r a p v := by
  obtain ⟨E, finite, regular⟩ := path.smooth
  obtain ⟨t, inside, good⟩ := (Ioo_infinite member.1).exists_notMem_finite finite
  have sub : t ∈ Ioo a b := ⟨inside.1, inside.2.trans_le member.2⟩
  have depth := (regular t sub good).1
  have mid := Ioo_subset_Icc_self sub
  apply lt_of_lt_of_le _ (phaseMonotone path r mid (Ioc_subset_Icc_self member) inside.2.le)
  have nonneg := phaseMonotone path r (left_mem_Icc.mpr (sub.1.trans sub.2).le) mid mid.1
  rw [phaseStart] at nonneg
  refine nonneg.lt_of_ne fun zero => ?_
  have estimate := phaseLowerBound gravity radius path origin mid (by rw [← zero]; exact pi_pos)
  simp only [← zero, cos_zero, sin_zero, mul_one, mul_zero] at estimate
  exact depth.not_ge estimate

end
end Zorich.MathematicalAnalysis2.Chapter10
