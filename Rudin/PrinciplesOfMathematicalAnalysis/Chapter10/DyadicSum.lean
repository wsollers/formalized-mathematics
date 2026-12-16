import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.CompactOrder
import Mathlib.Analysis.SpecificLimits.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
open Finset
variable {φ : ℕ → ℝ → ℝ}
local notation "δ" => (fun n : ℕ => ((2:ℝ)⁻¹)^n)
local notation "B" => (fun n : ℕ => Set.Ioo (δ (n+1)) (δ n))
variable (c : ∀ n, Continuous (φ n)) (s : ∀ n, tsupport (φ n) ⊆ B n)
  (u : ∀ n, (∫ x, φ n x) = 1)

def exercise_10_2_series (φ : ℕ → ℝ → ℝ) (p : ℝ × ℝ) :=
  ∑' n, (φ n p.1 - φ (n+1) p.1) * φ n p.2
noncomputable abbrev DyadicSeries := @exercise_10_2_series

local notation "D" => exercise_10_2_series
include s
theorem helper_dyadic_range {n : ℕ} {t : ℝ} (h : φ n t ≠ 0) :
    0 < t ∧ t < δ n ∧ t < 1 := by
  have a := s n (subset_closure (show t ∈ Function.support (φ n) from h))
  exact ⟨lt_trans (by positivity) a.1,a.2,a.2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))⟩
noncomputable abbrev DyadicSupportBounds := @helper_dyadic_range

theorem helper_dyadic_cut (t : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, φ n t = 0 ∧ φ (n+1) t = 0 := by
  by_cases h : 0 < t
  · obtain ⟨N,e⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).eventually (gt_mem_nhds h))
    have z (n : ℕ) (a : n ≥ N) : φ n t = 0 :=
      Classical.byContradiction fun b => (helper_dyadic_range s b).2.1.not_ge (e n a).le
    exact ⟨N,fun n a => ⟨z n a,z _ (by omega)⟩⟩
  have z (n : ℕ) : φ n t = 0 := Classical.byContradiction fun b => h (helper_dyadic_range s b).1
  exact ⟨0,fun n _ => ⟨z n,z _⟩⟩
noncomputable abbrev DyadicPointCutoff := @helper_dyadic_cut

omit s in
theorem helper_dyadic_sum {N : ℕ} {p : ℝ × ℝ}
    (h : ∀ n ≥ N, (φ n p.1 - φ (n+1) p.1) * φ n p.2 = 0) :
    D φ p = ∑ n ∈ Finset.range N, (φ n p.1 - φ (n+1) p.1) * φ n p.2 :=
  tsum_eq_sum (fun n a => h n (le_of_not_gt (mt Finset.mem_range.mpr a)))
noncomputable abbrev DyadicFiniteSum := @helper_dyadic_sum

include c
theorem helper_dyadic_integrable (n : ℕ) : Integrable (φ n) := by
  apply (c n).integrable_of_hasCompactSupport
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((s n).trans Ioo_subset_Icc_self)
noncomputable abbrev DyadicBumpIntegrable := @helper_dyadic_integrable

include u
theorem exercise_10_2_x (y : ℝ) : (∫ x, D φ (x,y)) = 0 := by
  obtain ⟨N,h⟩ := helper_dyadic_cut s y
  have e (x : ℝ) := helper_dyadic_sum (φ := φ) (p := (x,y)) (N := N)
    (fun n hn => by simp [(h n hn).1])
  simp_rw [e]
  have i := helper_dyadic_integrable c s
  rw [integral_finsetSum _ (fun n _ => show Integrable (fun x => (φ n x - φ (n+1) x) * φ n y) from ((i n).sub (i (n+1))).mul_const _)]
  simp [integral_mul_const,integral_sub (i _) (i _),u]
noncomputable abbrev DyadicHorizontalIntegral := @exercise_10_2_x

theorem exercise_10_2_y (x : ℝ) : (∫ y, D φ (x,y)) = φ 0 x := by
  obtain ⟨N,h⟩ := helper_dyadic_cut s x
  have e (y : ℝ) := helper_dyadic_sum (φ := φ) (p := (x,y)) (N := N)
    (fun n hn => by simp [(h n hn).1,(h n hn).2])
  simp_rw [e]
  rw [integral_finsetSum _ (fun n _ => (helper_dyadic_integrable c s n).const_mul _)]
  simp only [integral_const_mul,u,mul_one]
  simpa [(h N le_rfl).1] using sum_range_sub' (fun n => φ n x) N
noncomputable abbrev DyadicVerticalIntegral := @exercise_10_2_y

theorem exercise_10_2 :
    (∫ y, ∫ x, D φ (x,y)) = 0 ∧ (∫ x, ∫ y, D φ (x,y)) = 1 := by
  simp [exercise_10_2_x c s u,exercise_10_2_y c s u,u]
noncomputable abbrev DyadicIteratedIntegrals := @exercise_10_2

omit c u in
theorem helper_dyadic_radius {n : ℕ} {p : ℝ × ℝ}
    (h : (φ n p.1 - φ (n+1) p.1) * φ n p.2 ≠ 0) : ‖p‖ < δ n := by
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  have q := helper_dyadic_range s (right_ne_zero_of_mul h)
  refine ⟨?_,by rw [abs_of_pos q.1]; exact q.2.1⟩
  by_cases a : φ n p.1 = 0
  · have b : φ (n+1) p.1 ≠ 0 := fun b => h (by simp [a,b])
    have r := helper_dyadic_range s b
    rw [abs_of_pos r.1]
    exact r.2.1.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have r := helper_dyadic_range s a
  rw [abs_of_pos r.1]
  exact r.2.1
noncomputable abbrev DyadicTermRadius := @helper_dyadic_radius

omit c u in
theorem exercise_10_2_support : HasCompactSupport (D φ) := by
  apply (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p h
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! e
  apply h
  rw [helper_dyadic_sum (N := 0) (fun n _ => Classical.byContradiction fun b =>
    e.not_ge ((helper_dyadic_radius s (p := p) (n := n) b).le.trans
      (pow_le_one₀ (by norm_num) (by norm_num))))]
  simp
noncomputable abbrev DyadicCompactSupport := @exercise_10_2_support

omit u in
theorem exercise_10_2_continuous {p : ℝ × ℝ} (hp : p ≠ 0) : ContinuousAt (D φ) p := by
  obtain ⟨N,e⟩ := eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).eventually (gt_mem_nhds (norm_pos_iff.mpr hp)))
  let f := fun q : ℝ × ℝ => ∑ n ∈ Finset.range N, (φ n q.1 - φ (n+1) q.1) * φ n q.2
  have C : Continuous f := by unfold f; fun_prop
  apply C.continuousAt.congr
  filter_upwards [continuous_norm.continuousAt (lt_mem_nhds (show δ N < ‖p‖ from e N le_rfl))]
    with q hq
  symm
  apply helper_dyadic_sum
  intro n hn
  exact Classical.byContradiction fun b =>
    (helper_dyadic_radius s (p := q) (n := n) b).not_ge
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (le_of_lt hq))
noncomputable abbrev DyadicContinuity := @exercise_10_2_continuous

theorem exercise_10_2_unbounded {V : Set (ℝ × ℝ)} (v : V ∈ 𝓝 0) (M : ℝ) :
    ∃ p ∈ V, M < ‖D φ p‖ := by
  by_contra! h
  have k : IsCompact (tsupport (D φ)) := exercise_10_2_support s
  have m : Measurable (D φ) := by
    apply measurable_of_measurable_on_compl_singleton 0
    exact (continuousOn_iff_continuous_restrict.mp
      (fun p hp => (exercise_10_2_continuous c s (p := p) hp).continuousWithinAt)).measurable
  obtain ⟨U,a,b,d⟩ := mem_nhds_iff.mp v
  have i : Integrable (D φ) := by
    rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport (D φ))]
    rw [← Set.inter_union_diff (tsupport (D φ)) U,integrableOn_union]
    constructor
    · apply IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono inter_subset_left) k.measure_lt_top)
        m.aestronglyMeasurable M
      filter_upwards [ae_restrict_mem (k.measurableSet.inter b.measurableSet)] with p hp
      exact h p (a hp.2)
    · apply ContinuousOn.integrableOn_compact (k.diff b)
      exact fun p hp => (exercise_10_2_continuous c s
        (p := p) (by rintro rfl; exact hp.2 d)).continuousWithinAt
  have e := integral_integral_swap (f := fun x y : ℝ => D φ (x,y))
    (μ := volume) (ν := volume) i
  rw [(exercise_10_2 c s u).2,(exercise_10_2 c s u).1] at e
  exact one_ne_zero e
noncomputable abbrev DyadicLocalUnboundedness := @exercise_10_2_unbounded

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
