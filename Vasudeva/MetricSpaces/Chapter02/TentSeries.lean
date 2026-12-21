import Vasudeva.MetricSpaces.Chapter02.Category
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Filter
open scoped Topology

def p100_l39 (x : ℝ) := ∑' n : ℕ, Real.cos (3^n * x) / 2^n
abbrev LacunaryCosine := p100_l39
theorem p100_l39_continuous : Continuous LacunaryCosine := by
  apply continuous_tsum (fun n => by fun_prop)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  intro n x
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^n), div_pow, one_pow]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
abbrev ContinuousLacunaryCosine := p100_l39_continuous

def example_2_4_8_tent (x : ℝ) := |x - (round x : ℝ)|
abbrev Tent := example_2_4_8_tent
theorem figure_2_7 (x : ℝ) :
    (x ∈ Icc (0 : ℝ) (1/2) → Tent x = x) ∧
    (x ∈ Icc (1/2 : ℝ) 1 → Tent x = 1-x) ∧ Tent (x+1) = Tent x := by
  have formula (inside : x ∈ Ico (0 : ℝ) 1) : Tent x = min x (1-x) := by
    rw [Tent, example_2_4_8_tent, abs_sub_round_eq_min, Int.fract_eq_self.mpr inside]
  refine ⟨fun inside => ?_, fun inside => ?_, ?_⟩
  · rw [formula ⟨inside.1, by linarith [inside.2]⟩, min_eq_left (by linarith [inside.2])]
  · rcases inside.2.eq_or_lt with equal | less
    · simp [equal, Tent, example_2_4_8_tent]
    · rw [formula ⟨by linarith [inside.1], less⟩, min_eq_right (by linarith [inside.1])]
  · simp [Tent, example_2_4_8_tent, round_add_one]
abbrev PeriodicTentShape := figure_2_7

lemma shiftTent (x : ℝ) (j : ℤ) : Tent (x+j) = Tent x := by
  simp [Tent, example_2_4_8_tent, round_add_intCast]
theorem p101_l01 : Continuous Tent ∧ ∀ x, 0 ≤ Tent x ∧ Tent x ≤ 1/2 := by
  refine ⟨?_, fun x => ⟨abs_nonneg _, abs_sub_round x⟩⟩
  have shape : Tent = (fun t : ℝ => min t (1-t)) ∘ Int.fract := by
    funext x; exact abs_sub_round_eq_min x
  rw [shape]
  exact (show Continuous (fun t : ℝ => min t (1-t)) by fun_prop).continuousOn.comp_fract''
    (by norm_num)
abbrev ContinuousBoundedTent := p101_l01

def wave (n : ℕ) (x : ℝ) := Tent (10^n*x) / 10^n
def example_2_4_8_series (x : ℝ) := ∑' n, wave n x
abbrev DecimalTentSeries := example_2_4_8_series
private lemma majorant : Summable (fun n : ℕ => (1/2 : ℝ)*(1/10)^n) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/10) (by norm_num)).mul_left _
private lemma waveBound (n : ℕ) (x : ℝ) : ‖wave n x‖ ≤ (1/2 : ℝ)*(1/10)^n := by
  rw [wave, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10^n),
    abs_of_nonneg (p101_l01.2 _).1, div_pow, one_pow, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (p101_l01.2 _).2 (by positivity)

theorem p101_l10 :
    TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, wave n x) DecimalTentSeries atTop ∧
    Continuous DecimalTentSeries ∧ Function.Periodic DecimalTentSeries 1 := by
  refine ⟨tendstoUniformly_tsum_nat majorant waveBound, continuous_tsum ?_ majorant waveBound, ?_⟩
  · intro n
    exact (p101_l01.1.comp (show Continuous (fun x : ℝ => 10^n*x) by fun_prop)).div_const _
  · intro x
    apply tsum_congr
    intro n
    unfold wave
    rw [mul_add, mul_one]
    congr 1
    simpa using shiftTent (10^n*x) ((10 : ℤ)^n)
abbrev UniformTentSeries := p101_l10

def digitStep (n : ℕ) (x : ℝ) :=
  (if ⌊10^n*x⌋ % 5 = 4 then (-1 : ℝ) else 1) / 10^n

theorem p101_l17 (x : ℝ) :
    (∀ n, |digitStep n x| = 1/10^n) ∧ Tendsto (fun n => x + digitStep n x) atTop (𝓝 x) := by
  have size (n : ℕ) : |digitStep n x| = 1/10^n := by
    unfold digitStep; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10^n)]
    split <;> simp
  refine ⟨size, Metric.tendsto_atTop.mpr fun ε positive => ?_⟩
  obtain ⟨N, tail⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/10)
      (by norm_num)).eventually (gt_mem_nhds positive))
  exact ⟨N, fun n large => by simpa [Real.dist_eq, size, div_pow] using tail n large⟩
abbrev DecimalNeighborConvergence := p101_l17

private lemma halfCell {a b : ℝ} (ordered : a ≤ b)
    (clear : ∀ j : ℤ, ¬(2*a < j ∧ (j : ℝ) < 2*b)) :
    Tent b - Tent a = b-a ∨ Tent b - Tent a = -(b-a) := by
  let j := ⌊a⌋
  have lower : (j : ℝ) ≤ a := Int.floor_le _
  have upper : a < (j : ℝ)+1 := Int.lt_floor_add_one _
  have cap : b ≤ (j : ℝ)+1 := by
    by_contra! larger
    apply clear (2*j+2); push_cast; constructor <;> linarith
  have shift (t : ℝ) : Tent t = Tent (t-j) := by
    simpa using (shiftTent (t-j) j).symm
  rw [shift b, shift a]
  by_cases first : a < (j : ℝ)+1/2
  · have half : b ≤ (j : ℝ)+1/2 := by
      by_contra! larger
      apply clear (2*j+1); push_cast; constructor <;> linarith
    left
    rw [(figure_2_7 _).1 ⟨by linarith, by linarith⟩, (figure_2_7 _).1 ⟨by linarith, by linarith⟩]
    ring
  · right
    rw [(figure_2_7 _).2.1 ⟨by linarith, by linarith⟩, (figure_2_7 _).2.1 ⟨by linarith, by linarith⟩]
    ring

private lemma noCrossing {m n : ℕ} (earlier : m < n) (x : ℝ) (j : ℤ) :
    ¬(2 * (10^m*x) < j ∧ (j : ℝ) < 2 * (10^m*(x + digitStep n x))) ∧
    ¬(2 * (10^m*(x + digitStep n x)) < j ∧ (j : ℝ) < 2 * (10^m*x)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt earlier)
  let k := ⌊10^(m+1+d)*x⌋
  let t : ℤ := j*10^d
  have lower : (k : ℝ) ≤ 10^(m+1+d)*x := Int.floor_le _
  have upper : 10^(m+1+d)*x < (k : ℝ)+1 := Int.lt_floor_add_one _
  have scale (u : ℝ) :
      (2 * (10^m*u)) * (5*10^d) = 10^(m+1+d)*u := by rw [pow_add, pow_succ]; ring
  have compare (u : ℝ) :
      (2 * (10^m*u) < j ↔ 10^(m+1+d)*u < 5*(t : ℝ)) ∧
      ((j : ℝ) < 2 * (10^m*u) ↔ 5*(t : ℝ) < 10^(m+1+d)*u) := by
    have cast : (j : ℝ)*(5*10^d) = 5*(t : ℝ) := by unfold t; push_cast; ring
    rw [← scale u, ← cast, mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < 5*10^d)]
    simp [mul_lt_mul_iff_left₀, show (0 : ℝ) < 5*10^d by positivity]
  have shifted : 10^(m+1+d)*(x + digitStep (m+1+d) x) =
      10^(m+1+d)*x + (if k % 5 = 4 then (-1 : ℝ) else 1) := by
    rw [mul_add, digitStep, mul_div_cancel₀ _ (by positivity : (10 : ℝ)^(m+1+d) ≠ 0)]; rfl
  rw [(compare _).1, (compare _).2, (compare (x + _)).1, (compare x).2, shifted]
  split
  · rename_i last
    refine ⟨by intro wrong; linarith [wrong.1, wrong.2], ?_⟩
    rintro ⟨left, right⟩
    have lo : k - 1 < 5*t := by exact_mod_cast (show (k : ℝ)-1 < 5*t by linarith)
    have hi : 5*t < k + 1 := by exact_mod_cast (show 5*(t : ℝ) < k+1 by linarith)
    omega
  · rename_i other
    refine ⟨?_, by intro wrong; linarith [wrong.1, wrong.2]⟩
    rintro ⟨left, right⟩
    have lo : k < 5*t := by exact_mod_cast (show (k : ℝ) < 5*t by linarith)
    have hi : 5*t < k + 2 := by exact_mod_cast (show 5*(t : ℝ) < k+2 by linarith)
    omega

theorem p101_l29 (m n : ℕ) (x : ℝ) :
    let increment := wave m (x + digitStep n x) - wave m x
    (n ≤ m → increment = 0) ∧
      (m < n → increment = digitStep n x ∨ increment = -digitStep n x) := by
  dsimp only [wave]
  constructor
  · intro later
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le later
    let j : ℤ := (10 : ℤ)^d * (if ⌊10^n*x⌋ % 5 = 4 then -1 else 1)
    have equal : 10^(n+d) * digitStep n x = (j : ℝ) := by
      unfold digitStep j; rw [pow_add]; split <;> push_cast <;> field_simp
    rw [mul_add, equal, shiftTent, sub_self]
  · intro earlier
    rcases le_total (10^m*x) (10^m*(x+digitStep n x)) with order | order
    · rcases halfCell order (fun j => (noCrossing earlier x j).1) with up | down
      · left; rw [← sub_div, up]; field_simp; ring
      · right; rw [← sub_div, down]; field_simp; ring
    · rcases halfCell order (fun j => (noCrossing earlier x j).2) with up | down
      · left; rw [← sub_div, ← neg_sub, up]; field_simp; ring
      · right; rw [← sub_div, ← neg_sub, down]; field_simp; ring
abbrev DecimalWaveIncrements := p101_l29

def quotient (x : ℝ) (n : ℕ) :=
  (digitStep n x)⁻¹ * (DecimalTentSeries (x + digitStep n x) - DecimalTentSeries x)
private lemma stepNe (x : ℝ) (n : ℕ) : digitStep n x ≠ 0 :=
  abs_pos.mp (by rw [(p101_l17 x).1]; positivity)

theorem equation_2_3_decimal (x : ℝ) (n : ℕ) :
    ∃ j : ℤ, quotient x n = (n : ℝ) + 2*j := by
  let d := digitStep n x
  let increment := fun m => wave m (x+d) - wave m x
  have sums (y : ℝ) : Summable (fun m => wave m y) :=
    Summable.of_norm_bounded majorant fun m => waveBound m y
  have finite : DecimalTentSeries (x+d) - DecimalTentSeries x =
      ∑ m ∈ Finset.range n, increment m := by
    unfold DecimalTentSeries example_2_4_8_series
    rw [← (sums (x+d)).tsum_sub (sums x)]
    exact tsum_eq_sum fun m outside => (p101_l29 m n x).1 (Nat.le_of_not_gt
      (fun earlier => outside (Finset.mem_range.mpr earlier)))
  have prefixParity (k : ℕ) (small : k ≤ n) :
      ∃ j : ℤ, d⁻¹ * (∑ m ∈ Finset.range k, increment m) = k + 2*(j : ℝ) := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k previous =>
      obtain ⟨j, equality⟩ := previous (by omega)
      rw [Finset.sum_range_succ, mul_add, equality]
      have nonzero : d ≠ 0 := stepNe x n
      rcases (show increment k = d ∨ increment k = -d from (p101_l29 k n x).2 small) with plus | minus
      · exact ⟨j, by rw [plus, inv_mul_cancel₀ nonzero]; push_cast; ring⟩
      · exact ⟨j-1, by rw [minus, mul_neg, inv_mul_cancel₀ nonzero]; push_cast; ring⟩
  unfold quotient
  rw [finite]
  exact prefixParity n le_rfl
abbrev DecimalSlopeParity := equation_2_3_decimal

theorem p102_l26 (x : ℝ) : ¬∃ a, Tendsto (quotient x) atTop (𝓝 a) := by
  rintro ⟨a, tends⟩
  obtain ⟨n, tail⟩ := Metric.cauchySeq_iff.mp tends.cauchySeq 1 one_pos
  obtain ⟨j, first⟩ := equation_2_3_decimal x n
  obtain ⟨k, second⟩ := equation_2_3_decimal x (n+1)
  have close := tail n le_rfl (n+1) (by omega)
  rw [Real.dist_eq, first, second, abs_lt] at close
  have lo : (-1 : ℤ) < (n : ℤ) + 2*j - ((n+1 : ℕ) + 2*k : ℤ) := by exact_mod_cast close.1
  have hi : (n : ℤ) + 2*j - ((n+1 : ℕ) + 2*k : ℤ) < 1 := by exact_mod_cast close.2
  omega
abbrev NonconvergentDecimalSlopes := p102_l26

theorem example_2_4_8 (x : ℝ) : ¬ DifferentiableAt ℝ DecimalTentSeries x := by
  intro differentiable
  have tends : Tendsto (fun n => digitStep n x) atTop (𝓝 0) := by
    simpa using ((p101_l17 x).2.sub_const x)
  have punctured : Tendsto (fun n => digitStep n x) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tends, Eventually.of_forall (stepNe x)⟩
  exact p102_l26 x ⟨_, differentiable.hasDerivAt.tendsto_slope_zero.comp punctured⟩
abbrev NowhereDifferentiableTentSeries := example_2_4_8
end Vasudeva.MetricSpaces.Chapter02
