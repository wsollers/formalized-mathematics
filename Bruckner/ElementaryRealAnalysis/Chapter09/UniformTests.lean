import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! §9.3.2. The M-test, including uniform convergence of the series of magnitudes. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set

theorem p576_l18 {F : ℕ → ℝ → ℝ} {D : Set ℝ} {M : ℕ → ℝ}
    (h : ∀ n, ∀ x ∈ D, |F n x| ≤ M n) {m n : ℕ} (hmn : m < n) {x : ℝ} (hx : x ∈ D) :
    |FunctionPartialSum F (n + 1) x - FunctionPartialSum F (m + 1) x| ≤
      ∑ k ∈ Finset.Icc (m + 1) n, M k := by
  have he : FunctionPartialSum F (n + 1) x - FunctionPartialSum F (m + 1) x =
      ∑ k ∈ Finset.Icc (m + 1) n, F k x := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sub _ (show m + 1 ≤ n + 1 from Nat.succ_le_succ hmn.le)]
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h k x hx)

abbrev MajorantBoundsEveryPrefixDifference := @p576_l18

theorem p577_l36 {F : ℕ → ℝ → ℝ} {D : Set ℝ} {M : ℕ → ℝ}
    (h : ∀ n, ∀ x ∈ D, |F n x| ≤ M n) (hs : Summable M) :
    UniformSeriesOn F (fun x => ∑' n, F n x) D ∧
    UniformSeriesOn (fun n x => |F n x|) (fun x => ∑' n, |F n x|) D ∧
    ∀ x ∈ D, Chapter03.AbsolutelyConvergent (fun n => F n x) := by
  refine ⟨tendstoUniformlyOn_tsum_nat (f := F) hs ?_,
    tendstoUniformlyOn_tsum_nat (f := fun n x => |F n x|) hs ?_, ?_⟩
  · intro n x hx
    simpa only [Real.norm_eq_abs] using h n x hx
  · intro n x hx
    simpa only [Real.norm_eq_abs, abs_abs] using h n x hx
  · intro x hx
    exact (Chapter03.Criteria.nonneg (fun n => abs_nonneg (F n x))).mpr
      (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => h n x hx) hs)

abbrev MajorizedSeriesConvergeAbsolutelyAndUniformly := @p577_l36

theorem theorem_9_16 {F : ℕ → ℝ → ℝ} {D : Set ℝ} {M : ℕ → ℝ}
    (h : ∀ n, ∀ x ∈ D, |F n x| ≤ M n) (hs : Summable M) :
    ∃ f, UniformSeriesOn F f D :=
  ⟨_, (p577_l36 h hs).1⟩

abbrev WeierstrassUniformSeriesTest := @theorem_9_16

theorem example_9_17 {a : ℝ} (ha : 0 < a) (h : a < 1) :
    UniformSeriesOn (fun n x => x ^ n) (fun x => (1 - x)⁻¹) (Icc (-a) a) := by
  have bound (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-a) a) : |x ^ n| ≤ a ^ n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) n
  have hu := (p577_l36 (F := fun n x => x ^ n) bound
    (summable_geometric_of_lt_one ha.le h)).1
  exact TendstoUniformlyOn.congr_right hu fun _ hx =>
    tsum_geometric_of_abs_lt_one ((abs_le.mpr hx).trans_lt h)

abbrev UniformGeometricSeriesOnSymmetricSubinterval := @example_9_17

end Bruckner.ElementaryRealAnalysis.Chapter09
