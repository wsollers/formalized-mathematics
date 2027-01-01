import Vasudeva.MetricSpaces.Chapter01.Sequences
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic

/-! Pointwise convergence on `C[a, b]` is not given by a metric. -/

open Filter Set Topology

namespace Vasudeva.MetricSpaces.Chapter01

/-- At `s = 1 / n` the value is one, but the values at each fixed `s` tend to zero. -/
noncomputable def travellingPeak (n : ℕ) (s : ℝ) : ℝ := 2 * (n * s) / (1 + (n * s) ^ 2)

theorem continuous_travellingPeak (n : ℕ) : Continuous (travellingPeak n) := by
  unfold travellingPeak
  exact (by fun_prop : Continuous fun s : ℝ => 2 * (n * s)).div (by fun_prop)
    fun s => by positivity

theorem travellingPeak_tendsto (s : ℝ) :
    Tendsto (fun n => travellingPeak n s) atTop (𝓝 0) := by
  by_cases zero : s = 0
  · simp [travellingPeak, zero]
  have pos : 0 < |s| := abs_pos.mpr zero
  have bound : Tendsto (fun n : ℕ => (2 / |s|) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 / |s|)
  refine squeeze_zero_norm' ?_ bound
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have denominator : (0 : ℝ) < 1 + (n * s) ^ 2 := by positivity
  rw [travellingPeak, Real.norm_eq_abs, abs_div, abs_of_pos denominator, abs_mul, abs_mul,
    abs_of_pos n_pos, abs_two, div_mul_div_comm, mul_one, div_le_div_iff₀ denominator
    (by positivity)]
  nlinarith [sq_abs s, mul_pow (n : ℝ) s 2]

theorem travellingPeak_apply {n : ℕ} (hn : 0 < n) : travellingPeak n (1 / n) = 1 := by
  have n_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [travellingPeak, mul_one_div_cancel n_ne]
  norm_num

/-- However the widths are chosen, some point of the interval lies near infinitely many peaks. -/
theorem exists_frequent_peak {a b : ℝ} (order : a < b) (n : ℕ → ℕ) (positive : ∀ k, 0 < n k) :
    ∃ x ∈ Ioo a b, ∃ᶠ k in atTop, 1 / 2 < travellingPeak (n k) (Real.sin (k * x)) := by
  let U (m : ℕ) : Set ℝ := ⋃ k ≥ m, {x | 1 / 2 < travellingPeak (n k) (Real.sin (k * x))}
  have isOpen (m : ℕ) : IsOpen (U m) := isOpen_biUnion fun k _ =>
    isOpen_lt continuous_const ((continuous_travellingPeak _).comp (by fun_prop))
  have dense (m : ℕ) : Dense (U m) := by
    rw [dense_iff_exists_between]
    intro c d less
    obtain ⟨k, large⟩ := exists_nat_gt (max (m + 1 : ℝ) (2 * Real.pi / (d - c)))
    have k_large : (m + 1 : ℝ) < k := (le_max_left _ _).trans_lt large
    have k_pos : (0 : ℝ) < k := by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
    have wide : 2 * Real.pi < (d - c) * k := by
      have := (div_lt_iff₀ (sub_pos.mpr less)).mp ((le_max_right _ _).trans_lt large)
      linarith
    let θ := Real.arcsin (1 / n k)
    obtain ⟨y, ⟨lower, upper⟩, same⟩ :=
      Real.sin_periodic.exists_mem_Ioc Real.two_pi_pos θ (c * k)
    refine ⟨y / k, ?_, ?_, ?_⟩
    · refine mem_biUnion (show k ∈ {k | k ≥ m} from ?_) ?_
      · show m ≤ k
        have : (m : ℝ) ≤ k := by linarith
        exact_mod_cast this
      · have n_one : (1 : ℝ) ≤ n k := by exact_mod_cast positive k
        have value : Real.sin y = 1 / n k := by
          rw [← same]
          exact Real.sin_arcsin (by have : (0 : ℝ) ≤ 1 / n k := by positivity
                                    linarith) ((div_le_one (by positivity)).mpr n_one)
        show 1 / 2 < travellingPeak (n k) (Real.sin (k * (y / k)))
        rw [mul_div_cancel₀ _ k_pos.ne', value, travellingPeak_apply (positive k)]
        norm_num
    · exact (lt_div_iff₀ k_pos).mpr lower
    · exact (div_lt_iff₀ k_pos).mpr (by linarith)
  obtain ⟨x, inside, member⟩ :=
    (dense_iInter_of_isOpen_nat isOpen dense).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr order)
  refine ⟨x, member, frequently_atTop.mpr fun m => ?_⟩
  obtain ⟨k, hk, peak⟩ := mem_iUnion₂.mp (mem_iInter.mp inside m)
  exact ⟨k, hk, peak⟩

/-- PDF p. 51, lines 1-9. No metric on `C[a, b]` describes pointwise convergence of sequences.
The book says this of every "nontrivial class of functions". -/
-- `C[a, b]` with `a < b` replaces the unnamed class because of Errata Vasudeva-011.
theorem p051_l01_corrected {a b : ℝ} (order : a < b) :
    ¬ ∃ d : C(Icc a b, ℝ) → C(Icc a b, ℝ) → ℝ, definition_1_2_1 d ∧
      ∀ (f : ℕ → C(Icc a b, ℝ)) (g : C(Icc a b, ℝ)),
      Approaches d f g ↔
        ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  rintro ⟨d, _, describes⟩
  let f (k n : ℕ) : C(Icc a b, ℝ) :=
    ⟨fun x => travellingPeak n (Real.sin (k * x)), (continuous_travellingPeak n).comp (by fun_prop)⟩
  have small (k : ℕ) : ∃ n, 0 < n ∧ d (f k n) 0 < 1 / ((k : ℝ) + 1) := by
    obtain ⟨N, close⟩ := (describes (f k) 0).mpr (fun x => travellingPeak_tendsto _)
      (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨N + 1, N.succ_pos, close _ N.le_succ⟩
  choose n positive near using small
  have limit : Approaches d (fun k => f k (n k)) 0 := by
    intro ε hε
    obtain ⟨N, small⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun k hk => (near k).trans
      ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt small)⟩
  obtain ⟨x, member, frequent⟩ := exists_frequent_peak order n positive
  have pointwise := (describes (fun k => f k (n k)) 0).mp limit ⟨x, Ioo_subset_Icc_self member⟩
  obtain ⟨k, peak, low⟩ := (frequent.and_eventually
    (pointwise.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  exact lt_asymm peak low

abbrev PointwiseConvergenceNotMetrizable := @p051_l01_corrected

end Vasudeva.MetricSpaces.Chapter01
