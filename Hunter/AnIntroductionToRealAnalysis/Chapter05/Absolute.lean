import Hunter.AnIntroductionToRealAnalysis.Chapter05.Series
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set Chapter01

def p073_l45 (F : ℕ → ℝ → ℝ) (A : Set ℝ) :=
  ∀ x ∈ A, ∃ s, Tendsto (scalarPrefixes (fun k => |F k x|)) atTop (𝓝 s)

abbrev AbsolutelyOn := p073_l45

def majorized (F : ℕ → ℝ → ℝ) (A : Set ℝ) :=
  ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ (∀ n, ∀ x ∈ A, |F n x| ≤ M n) ∧
    ∃ s, Tendsto (scalarPrefixes M) atTop (𝓝 s)

theorem p073_l36 {F : ℕ → ℝ → ℝ} {A : Set ℝ} (h : majorized F A) :
    AbsolutelyOn F A := by
  obtain ⟨M, hm, hb, hs⟩ := h
  obtain ⟨g, hg⟩ := theorem_5_22 (F := fun k x => |F k x|) (A := A) hm
    (fun k x hx => by simpa using hb k x hx) hs
  exact fun x hx => ⟨g x, hg.tendsto_at hx⟩

abbrev MajorantImpliesAbsolute := @p073_l36

theorem p073_l43 {F : ℕ → ℝ → ℝ} {A : Set ℝ} (h : ¬ AbsolutelyOn F A) :
    ¬ majorized F A := fun hm => h (p073_l36 hm)

abbrev AbsoluteFailureRulesOutMajorant := @p073_l43

def alternating (k : ℕ) := (-1 : ℝ) ^ k * reciprocal k
def constantTerms (k : ℕ) (_ : ℝ) := alternating k

theorem p073_l50 (i : ℕ) : alternating i = (-1 : ℝ) ^ (i + 1 + 1) / counting i := by
  rw [alternating, reciprocal, pow_succ _ (i + 1), pow_succ _ i]
  ring

abbrev AlternatingSignsFromOne := p073_l50

lemma alternating_even (n : ℕ) :
    scalarPrefixes alternating (2 * n) = (harmonic (2 * n) : ℝ) - harmonic n := by
  induction n with
  | zero => simp [scalarPrefixes]
  | succ n ih =>
    unfold scalarPrefixes at *
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, harmonic_succ (2 * n + 1), harmonic_succ (2 * n),
      harmonic_succ n]
    have e : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    simp only [alternating, reciprocal, counting, pow_succ _ (2 * n), e]
    push_cast
    rw [show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring]
    simp only [one_div, mul_inv_rev]
    ring

theorem p073_l55 : Tendsto (scalarPrefixes alternating) atTop (𝓝 (Real.log 2)) := by
  have ha : Antitone reciprocal := by
    intro i j hij
    apply one_div_le_one_div_of_le (posCount i)
    unfold counting
    gcongr
  obtain ⟨s, hs⟩ := ha.tendsto_alternating_series_of_tendsto_zero reciprocal_tendsto
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have h : Tendsto (fun n : ℕ => scalarPrefixes alternating (2 * n)) atTop (𝓝 (Real.log 2)) := by
    have h' := ((Real.tendsto_harmonic_sub_log.comp ht).sub
      Real.tendsto_harmonic_sub_log).add_const (Real.log 2)
    rw [sub_self, zero_add] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [alternating_even, Function.comp_apply]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
    ring
  have e : s = Real.log 2 := tendsto_nhds_unique (hs.comp ht) h
  exact e ▸ (show Tendsto (scalarPrefixes alternating) atTop (𝓝 s) from hs)

abbrev AlternatingHarmonicLogTwo := p073_l55

theorem p073_l63 : Tendsto (scalarPrefixes (fun i => |alternating i|)) atTop atTop := by
  have e (i : ℕ) : |alternating i| = reciprocal i := by
    rw [alternating, abs_mul, abs_pow, abs_of_pos (reciprocal_pos i)]
    simp
  simp only [e]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

abbrev HarmonicAbsoluteDivergence := p073_l63

theorem example_5_25 :
    uniformSum constantTerms (fun _ => Real.log 2) univ ∧
    (∀ x : ℝ, ¬ ∃ s, Tendsto (scalarPrefixes (fun k => |constantTerms k x|)) atTop (𝓝 s)) ∧
    ¬ majorized constantTerms univ := by
  have h : ¬ ∃ s, Tendsto (scalarPrefixes (fun k => |alternating k|)) atTop (𝓝 s) :=
    fun ⟨s, hs⟩ => not_tendsto_nhds_of_tendsto_atTop p073_l63 s hs
  refine ⟨uniform_errors.mpr ?_, fun _ => h, p073_l43 (fun ha => h (ha 0 (mem_univ _)))⟩
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp p073_l55 ε he] with n hn x _
  rw [Real.dist_eq] at hn
  exact hn

abbrev UniformConditionalConstants := example_5_25

theorem p073_l46 : AbsolutelyOn geometric (Ioo (-1) 1) ∧
    ¬ ∃ f, uniformSum geometric f (Ioo (-1) 1) := by
  refine ⟨fun x hx => ?_, example_5_20.2.2.1⟩
  have h := (hasSum_geometric_of_lt_one (abs_nonneg x) (abs_lt.mpr hx)).tendsto_sum_nat
  refine ⟨(1 - |x|)⁻¹, ?_⟩
  unfold scalarPrefixes
  simpa only [geometric, abs_pow] using h

abbrev AbsoluteWithoutUniform := p073_l46

end Hunter.AnIntroductionToRealAnalysis.Chapter05
