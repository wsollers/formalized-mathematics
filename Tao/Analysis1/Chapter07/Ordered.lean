import Tao.Analysis1.Chapter07.Finite
import Tao.Analysis1.Chapter06.Completeness
import Tao.Analysis1.Chapter01.Series
import Mathlib.Algebra.BigOperators.Intervals

/-! §7.2. Ordered partial sums. Offset zero is the first term, even for a negative start. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter05 Chapter06 Finset Filter
open scoped Topology

-- 181:38-51 A formal series with start m carries the terms, not an assigned value.
abbrev definition_7_2_1 := RealFrom
abbrev FormalSeries := definition_7_2_1

-- 182:4-8 The first k terms, with the empty prefix allowed for arithmetic.
def definition_7_2_2_prefix (a : Stream) (k : ℕ) := ∑ i ∈ range k, a i
abbrev Prefix := definition_7_2_2_prefix

-- 182:4-8 At integer label m+j the partial sum contains j+1 terms.
def definition_7_2_2_partial (m : ℤ) (a : FormalSeries m) (N : Set.Ici m) :=
  Prefix (offsets m a) (N.val+1-m).toNat
abbrev PartialAt := definition_7_2_2_partial

-- 182:4-8 The labelled partial sum is the earlier integer interval sum of any extension.
theorem definition_7_2_2_interval (m : ℤ) (a : ℤ → ℝ) (N : Set.Ici m) :
    PartialAt m (fun i => a i) N = IntervalTotal m N a := rfl
abbrev PartialAtInterval := definition_7_2_2_interval

-- 182:9-16 Ordered convergence to L is the limit of initial sums in the given order.
abbrev definition_7_2_2 (a : Stream) (L : ℝ) := Approaches (Prefix a) L
abbrev SumsTo := definition_7_2_2

-- 182:9-16 The empty prefix does not change the limit starting at the first allowed label.
theorem definition_7_2_2_labels (m : ℤ) (a : FormalSeries m) (L : ℝ) :
    SumsTo (offsets m a) L ↔ Approaches (offsets m (PartialAt m a)) L := by
  rw [SumsTo,definition_7_2_2,ShiftLimit _ _ 1]
  have e : offsets m (PartialAt m a) = fun n => Prefix (offsets m a) (n+1) := by
    funext n
    change Prefix _ (m+n+1-m).toNat = _
    rw [show (m+(n:ℤ)+1-m).toNat = n+1 by omega]
  rw [e]
abbrev OrderedLabelBridge := definition_7_2_2_labels

-- 182:9-16 Existence of an ordered sum.
abbrev definition_7_2_2_converges (a : Stream) := Converges (Prefix a)
abbrev SeriesConverges := definition_7_2_2_converges

-- 182:13-19 A sum value requires a convergence proof.
def definition_7_2_2_value (a : Stream) (h : SeriesConverges a) := LimitOf (Prefix a) h
abbrev SeriesValue := definition_7_2_2_value

-- 182:16-19 A divergent series has no real sum.
abbrev definition_7_2_2_divergent (a : Stream) := ¬ SeriesConverges a
abbrev SeriesDiverges := definition_7_2_2_divergent

variable {a b : Stream} {x y : ℝ}

theorem valueSums (h : SeriesConverges a) : SumsTo a (SeriesValue a h) := Classical.choose_spec h

-- 182:20-23 No two distinct limits of the partial sums are possible.
theorem remark_7_2_3 (h : SumsTo a x) (k : SumsTo a y) : x = y := by
  by_contra ne
  exact NoDistinctLimits (Prefix a) x y ne ⟨h,k⟩
abbrev UniqueOrderedSum := @remark_7_2_3

@[simp] theorem prefix_zero (a : Stream) : Prefix a 0 = 0 := by simp [Prefix,definition_7_2_2_prefix]
theorem prefix_succ (a : Stream) (n : ℕ) : Prefix a (n+1) = Prefix a n + a n :=
  sum_range_succ a n

-- 182:24-35 The first N negative powers of two, starting with one half.
theorem examples_7_2_4_half (N : ℕ) :
    Prefix (fun i => ((2:ℝ)⁻¹)^(i+1)) N = 1 - ((2:ℝ)⁻¹)^N := by
  induction N with
  | zero => simp
  | succ n ih => rw [prefix_succ,ih,pow_succ]; ring
abbrev NegativePowerPrefixes := examples_7_2_4_half

-- 182:35-41 These partial sums tend to one.
theorem examples_7_2_4 : SumsTo (fun i => ((2:ℝ)⁻¹)^(i+1)) 1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  have t : Approaches (fun n => 1 - ((2:ℝ)⁻¹)^n) 1 := by
    simpa using h.const_sub 1
  exact t.congr fun n => (examples_7_2_4_half n).symm
abbrev HalvesFromOne := examples_7_2_4

-- 182:41-52 The first N positive powers of two, starting with two.
theorem examples_7_2_4_double (N : ℕ) :
    Prefix (fun i => (2:ℝ)^(i+1)) N = 2^(N+1)-2 := by
  induction N with
  | zero => norm_num
  | succ n ih => rw [prefix_succ,ih,pow_succ _ (n+1)]; ring
abbrev PositivePowerPrefixes := examples_7_2_4_double

-- 182:53-55 The partial sums escape every real bound, so there is no sum.
theorem examples_7_2_4_unbounded :
    Tendsto (Prefix (fun i => (2:ℝ)^(i+1))) atTop atTop ∧
    SeriesDiverges (fun i => (2:ℝ)^(i+1)) := by
  have t := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp
    (tendsto_add_atTop_nat 1)
  have k : Tendsto (Prefix (fun i => (2:ℝ)^(i+1))) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-2 : ℝ) t).congr fun i => by
      simpa only [Function.comp_apply,sub_eq_add_neg] using (examples_7_2_4_double i).symm
  exact ⟨k,fun ⟨L,h⟩ => not_tendsto_nhds_of_tendsto_atTop k L h⟩
abbrev PositivePowerDivergence := examples_7_2_4_unbounded

-- 186:45-47 Convergence and the Cauchy condition on the prefixes imply one another.
theorem exercise_7_2_2_hint (a : Stream) : SeriesConverges a ↔ RealCauchy (Prefix a) :=
  ⟨ConvergentCauchy _,(theorem_6_4_18 _).mp⟩
abbrev PrefixCauchyCriterion := exercise_7_2_2_hint

def window (a : Stream) (p q : ℕ) := ∑ i ∈ Ico p (q+1), a i

theorem window_sub (a : Stream) {p q : ℕ} (h : p ≤ q+1) :
    window a p q = Prefix a (q+1) - Prefix a p := by
  have H : Prefix a p + window a p q = Prefix a (q+1) := sum_range_add_sum_Ico a h
  linarith

-- 186:45-47 Inclusive windows on an offset tail control every pair of partial sums, in either order.
theorem exercise_7_2_2 (a : Stream) :
    SeriesConverges a ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ p ≥ N, ∀ q ≥ N, |window a p q| ≤ ε := by
  rw [PrefixCauchyCriterion,WeakPairCriterion]
  constructor
  · intro H ε he
    obtain ⟨N,h⟩ := (H ε he).2
    refine ⟨N,fun p hp q hq => ?_⟩
    by_cases k : p ≤ q+1
    · rw [window_sub a k]; exact h _ (by omega) _ hp
    · simp [window,Ico_eq_empty_of_le (le_of_not_ge k),he.le]
  · intro H ε he
    obtain ⟨N,h⟩ := H ε he
    have aux (i j : ℕ) (hi : N ≤ i) (hij : i < j) :
        |Prefix a j - Prefix a i| ≤ ε := by
      have b := h i hi (j-1) (by omega)
      rw [window_sub a (by omega : i ≤ j-1+1),Nat.sub_add_cancel (by omega : 1 ≤ j)] at b
      exact b
    refine ⟨he,N,fun i hi j hj => ?_⟩
    rcases lt_trichotomy i j with k|rfl|k
    · rw [abs_sub_comm]; exact aux _ _ hi k
    · simpa using he.le
    · exact aux _ _ hj k
abbrev SmallTailCriterion := exercise_7_2_2

theorem integerWindow (m : ℤ) (a : ℤ → ℝ) (i j : ℕ) :
    window (fun k => a (m+k)) i j = IntervalTotal (m+i) (m+j) a := by
  unfold window IntervalTotal definition_7_1_1
  rw [sum_Ico_eq_sum_range,show (m+j+1-(m+i)).toNat = j+1-i by omega]
  simp [add_assoc]

-- 183:7-18 The cutoff is an integer at least m; the test includes reversed and singleton intervals.
theorem proposition_7_2_5 (m : ℤ) (a : ℤ → ℝ) :
    SeriesConverges (fun k => a (m+k)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℤ, m ≤ N ∧ ∀ p ≥ N, ∀ q ≥ N, |IntervalTotal p q a| ≤ ε := by
  rw [SmallTailCriterion]
  simp_rw [integerWindow m a]
  constructor
  · intro h ε he
    obtain ⟨N,H⟩ := h ε he
    refine ⟨m+N,by omega,fun p hp q hq => ?_⟩
    simpa only [show m+((p-m).toNat:ℤ) = p by omega,show m+((q-m).toNat:ℤ) = q by omega]
      using H (p-m).toNat (by omega) (q-m).toNat (by omega)
  · intro h ε he
    obtain ⟨N,hn,H⟩ := h ε he
    exact ⟨(N-m).toNat,fun p hp q hq => H _ (by omega) _ (by omega)⟩
abbrev IntegerTailCriterion := proposition_7_2_5

-- 186:48-48 Apply the tail estimate to the interval with both endpoints equal.
theorem exercise_7_2_3 (h : SeriesConverges a) : Approaches a 0 := by
  apply (WeakLimitCriterion ..).mpr
  intro ε he
  obtain ⟨N,H⟩ := (SmallTailCriterion a).mp h ε he
  refine ⟨N,fun n hn => ?_⟩
  simpa [window_sub a (Nat.le_succ n),prefix_succ] using H n hn n hn
abbrev SingletonTailTest := @exercise_7_2_3

-- 183:23-29 Terms must tend to zero; either divergence or a different limit precludes convergence.
theorem corollary_7_2_6 (a : Stream) :
    (SeriesConverges a → Approaches a 0) ∧
    (Diverges a ∨ (∃ L, L ≠ 0 ∧ Approaches a L) → SeriesDiverges a) := by
  refine ⟨exercise_7_2_3,fun H h => ?_⟩
  rcases H with d|⟨L,ne,k⟩
  · exact d ⟨_,exercise_7_2_3 h⟩
  · exact NoDistinctLimits a L 0 ne ⟨k,exercise_7_2_3 h⟩
abbrev SeriesTermTest := corollary_7_2_6

-- 183:30-37 The constant ones converge as terms, unlike alternating signs from one; both series diverge.
theorem example_7_2_7 :
    Approaches (fun _ => 1) 1 ∧ SeriesDiverges (fun _ => 1) ∧
    Diverges (fun i => (-1:ℝ)^(i+1)) ∧ SeriesDiverges (fun i => (-1:ℝ)^(i+1)) := by
  have d : Diverges (fun i => (-1:ℝ)^(i+1)) :=
    fun ⟨L,h⟩ => OscillationObstruction.2.2 ⟨L,(ShiftLimit alternating L 1).mpr h⟩
  exact ⟨tendsto_const_nhds,(SeriesTermTest _).2 (.inr ⟨1,one_ne_zero,tendsto_const_nhds⟩),
    d,(SeriesTermTest _).2 (.inl d)⟩
abbrev TwoDivergentUnitSeries := example_7_2_7

-- 186:42-44 Neither start gives a sum for alternating units; solving the formal equation cannot assign one.
theorem exercise_7_2_1 :
    SeriesDiverges (fun i => (-1:ℝ)^(i+1)) ∧ SeriesDiverges alternating ∧
    (∀ S : ℝ, S = 1-S → S = 1/2) ∧ ¬SumsTo alternating (1/2) :=
  ⟨example_7_2_7.2.2.2,(SeriesTermTest _).2 (.inl OscillationObstruction.2.2),
    Chapter01.example_1_2_2_alternating.1,Chapter01.example_1_2_2_alternating.2 _⟩
abbrev FormalHalfNotASum := exercise_7_2_1

end Tao.Analysis1.Chapter07
