import Zorich.MathematicalAnalysis1.Chapter02.Errors
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.LiminfLimsup

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set

-- 100:27-101:11 definition Sequence | Slot zero contains term one.
abbrev definition_3_1_1 (X : Type*) := ℕ → X

variable {x y z : ℕ → ℝ} {a b : ℝ}

lemma after {P : ℕ → Prop} : (∀ᶠ n in atTop, P n) ↔ ∃ N, ∀ n > N, P n := by
  rw [eventually_atTop]
  exact ⟨fun ⟨N,h⟩ => ⟨N,fun n hn => h n hn.le⟩,
    fun ⟨N,h⟩ => ⟨N+1,fun n hn => h n hn⟩⟩

-- 101:12-36 definition SequenceLimit | Neighborhood formulation with a strict tail.
theorem definition_3_1_2 : Tendsto x atTop (𝓝 a) ↔
    ∀ V ∈ 𝓝 a, ∃ N, ∀ n > N, x n ∈ V := by
  simp only [tendsto_iff_forall_eventually_mem, after]

-- 101:18-46 claim SequencePrecision | Equivalently every positive absolute error is eventually beaten.
theorem p101_l18 : Tendsto x atTop (𝓝 a) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n > N, |x n-a| < ε := by
  simp only [Metric.tendsto_nhds, Real.dist_eq, after]

-- 101:47-50 definition Converges | Divergence means the negation of existence of a finite limit.
abbrev definition_3_1_3 (u : ℕ → ℝ) := ∃ A, Tendsto u atTop (𝓝 A)

abbrev rank (n : ℕ) : ℝ := (n : ℝ) + 1

lemma rank_pos (n : ℕ) : 0 < rank n := by unfold rank; positivity

lemma floorBound {ε : ℝ} (he : 0 < ε) (n : ℕ) (hn : ⌊1/ε⌋₊ < n+1) :
    1/rank n < ε := by
  have h := Nat.lt_of_floor_lt hn
  rw [Nat.cast_add, Nat.cast_one] at h
  rw [div_lt_iff₀ (rank_pos n), mul_comm]
  exact (div_lt_iff₀ he).mp h

lemma unitEnvelope (h : ∀ n, |x n-a| ≤ 1/rank n) :
    Tendsto x atTop (𝓝 a) ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ⌊1/ε⌋₊ < n+1 → |x n-a| < ε := by
  have k := fun ε (e : 0 < ε) n hn => (h n).trans_lt (floorBound e n hn)
  exact ⟨p101_l18.mpr fun ε e => ⟨⌊1/ε⌋₊,fun n hn => k ε e n (by omega)⟩,k⟩

-- 101:52-57 example ReciprocalLimit | The integer part of reciprocal precision suffices.
theorem example_3_1_1 : Tendsto (fun n => 1/rank n) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ⌊1/ε⌋₊ < n+1 → 1/rank n < ε :=
  ⟨tendsto_one_div_add_atTop_nhds_zero_nat,fun _ => floorBound⟩

-- 102:4-9 example SuccessorRatio | The error is exactly the reciprocal rank.
theorem example_3_1_2 : Tendsto (fun n => (rank n+1)/rank n) atTop (𝓝 1) ∧
    ∀ n, |(rank n+1)/rank n-1| = 1/rank n := by
  have h (n) : |(rank n+1)/rank n-1| = 1/rank n := by
    have p := rank_pos n
    rw [add_div, div_self p.ne', add_sub_cancel_left, abs_of_pos (by positivity)]
  exact ⟨(unitEnvelope fun n => (h n).le).1,h⟩

-- 102:10-16 example AlternatingError | Oscillation of reciprocal size does not affect the limit.
theorem example_3_1_3 : Tendsto (fun n => 1+(-1:ℝ)^(n+1)/rank n) atTop (𝓝 1) ∧
    ∀ n, |1+(-1:ℝ)^(n+1)/rank n-1| = 1/rank n := by
  have h (n) : |1+(-1:ℝ)^(n+1)/rank n-1| = 1/rank n := by
    simp [abs_div, abs_pow, abs_of_pos (rank_pos n)]
  exact ⟨(unitEnvelope fun n => (h n).le).1,h⟩

-- 102:17-23 example SineOverIndex | Sine is bounded by one in absolute value.
theorem example_3_1_4 : Tendsto (fun n => Real.sin (rank n)/rank n) atTop (𝓝 0) ∧
    ∀ n, |Real.sin (rank n)/rank n| ≤ 1/rank n := by
  have h (n) : |Real.sin (rank n)/rank n| ≤ 1/rank n := by
    rw [abs_div, abs_of_pos (rank_pos n)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (rank_pos n).le
  exact ⟨(unitEnvelope fun n => by simpa using h n).1,h⟩

-- 102:24-36 example InverseGeometric | For either sign of the ratio use its reciprocal.
theorem example_3_1_5 (q : ℝ) (h : 1 < |q|) :
    Tendsto (fun n : ℕ => 1/q^(n+1)) atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := q⁻¹)
    (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h)
  simpa [pow_succ, inv_pow, one_div, mul_comm] using t.mul_const q⁻¹

-- 102:30-35 counterexample GeometricEquality | The first comparison is attained, even at base two.
theorem p102_l30_obstruction : ¬ |1/(2:ℝ)^2-0| < 1/|(2:ℝ)|^2 := by norm_num

-- 102:30-35 correction GeometricMagnitude | Strict decay starts only when comparing different ranks.
theorem p102_l30_corrected (q : ℝ) (h : 1 < |q|) {m n : ℕ} (hm : m < n) :
    |1/q^n-0| = 1/|q|^n ∧ 1/|q|^n < 1/|q|^m := by
  have p := zero_lt_one.trans h
  exact ⟨by simp [abs_div,abs_pow], one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ h hm)⟩

-- 102:37-56 example AlternateRanks | Reciprocal odd and unchanged even ranks cannot converge.
theorem example_3_1_6 : ¬ definition_3_1_3
    (fun n => if Even (n+1) then rank n else 1/rank n) := by
  rintro ⟨A,h⟩
  obtain ⟨M,k⟩ := h.bddAbove_range
  obtain ⟨n,hn⟩ := exists_nat_gt M
  have r := k (mem_range_self (f := fun n => if Even (n+1) then rank n else 1/rank n) (2*n+1))
  rw [if_pos (show Even (2*n+1+1) from ⟨n+1,by omega⟩)] at r
  unfold rank at r
  push_cast at r
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma twoSigns : ¬ definition_3_1_3 (fun n => (-1:ℝ)^n) := by
  rintro ⟨A,h⟩
  obtain ⟨N,k⟩ := p101_l18.mp h 1 one_pos
  have u := k (2*(N+1)) (by omega)
  have v := k (2*(N+1)+1) (by omega)
  rw [pow_succ, pow_mul] at v
  rw [pow_mul] at u
  norm_num [abs_lt] at u v
  linarith

-- 102:57-58 counterexample SignOrigin | At rank one the printed formula gives minus one.
theorem example_3_1_7_obstruction : (-1:ℝ)^1 ≠ 1 := by norm_num

-- 102:57-58 correction AlternatingDivergence | Both choices of starting sign diverge.
theorem example_3_1_7_corrected : ¬ definition_3_1_3 (fun n => (-1:ℝ)^n) ∧
    ¬ definition_3_1_3 (fun n => (-1:ℝ)^(n+1)) := by
  refine ⟨twoSigns,?_⟩
  rintro ⟨A,h⟩
  exact twoSigns ⟨-A,by simpa [pow_succ] using h.neg⟩

-- 102:64-64 definition ConstantSequence | Every slot has the same value.
abbrev p102_l64 (u : ℕ → ℝ) := ∃ A, ∀ n, u n = A

-- 102:65-66 definition UltimatelyConstant | Equality on a tail.
theorem definition_3_1_4 : (∃ A, x =ᶠ[atTop] fun _ => A) ↔ ∃ A N, ∀ n > N, x n = A := by
  simp only [EventuallyEq,after]

-- 102:67-68 definition StrictBound | Strict uniform magnitude bound.
def definition_3_1_5 (u : ℕ → ℝ) := ∃ M, ∀ n, |u n| < M

-- 103:4-10 theorem ConstantTailLimit | Changing a finite initial segment is immaterial.
theorem theorem_3_1_1_a (h : x =ᶠ[atTop] fun _ => a) : Tendsto x atTop (𝓝 a) :=
  tendsto_const_nhds.congr' h.symm

-- 103:5-12 theorem FiniteExceptions | Count exceptional indices, not just different values.
theorem theorem_3_1_1_b (h : Tendsto x atTop (𝓝 a)) (V : Set ℝ) (v : V ∈ 𝓝 a) :
    {n | x n ∉ V}.Finite := by
  obtain ⟨N,k⟩ := definition_3_1_2.mp h V v
  exact (finite_Iic N).subset fun n hn => le_of_not_gt fun t => hn (k n t)

-- 103:7-20 theorem UniqueLimit | Approximations cannot specify two different real limits.
theorem theorem_3_1_1_c (h : Tendsto x atTop (𝓝 a)) (k : Tendsto x atTop (𝓝 b)) :
    a = b := tendsto_nhds_unique h k

-- 103:8-24 theorem ConvergenceBound | Increase a weak upper bound on the absolute values by one.
theorem theorem_3_1_1_d (h : definition_3_1_3 x) : definition_3_1_5 x := by
  obtain ⟨a,t⟩ := h
  obtain ⟨M,k⟩ := t.abs.bddAbove_range
  exact ⟨M+1,fun n => lt_of_le_of_lt (k (mem_range_self n)) (lt_add_one _)⟩

-- 103:26-43 definition SequenceOperations | Pointwise sum and product; no quotient at a zero divisor.
def definition_3_1_6 (u v : ℕ → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) × Option (ℕ → ℝ) := by
  classical
  exact (u+v,u*v,if ∀ n, v n ≠ 0 then some (u/v) else none)

-- 103:44-104:9 theorem AdditionLimit | Allocate half of the precision to each input.
theorem theorem_3_1_2_a (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (x+y) atTop (𝓝 (a+b)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos he),
    Metric.tendsto_nhds.mp hy _ (half_pos he)] with n u v
  rw [Real.dist_eq, abs_sub_comm] at u v ⊢
  exact (Chapter02.formula_2_1 a b (x n) (y n)).trans_lt (by linarith)

-- 104:35-65 counterexample ExactErrors | Both triangle and cancellation estimates can be equalities.
theorem p104_l35_obstruction : ¬ (|(1:ℝ)| < |1|+|1-1|) ∧
    ¬ ((|(1:ℝ)|+1)*(3/(3*(|1|+1))) < 3/3) := by norm_num

-- 104:10-68 correction ThirdsAllocation | Strict input budgets yield strict output estimates despite internal equalities.
theorem p104_l35_corrected {u v ε : ℝ} (he : 0 < ε)
    (h : |a-u| < min 1 (ε/(3*(|b|+1)))) (k : |b-v| < min 1 (ε/(3*(|a|+1)))) :
    |a*b-u*v| < ε := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨k₁,k₂⟩ := lt_min_iff.mp k
  have p : |u| < |a|+1 := by linarith [abs_sub_abs_le_abs_sub u a,abs_sub_comm a u]
  have q : |v| < |b|+1 := by linarith [abs_sub_abs_le_abs_sub v b,abs_sub_comm b v]
  rw [lt_div_iff₀ (by positivity)] at h₂ k₂
  refine (Chapter02.formula_2_2 a b u v).trans_lt ?_
  nlinarith [mul_le_mul_of_nonneg_right p.le (abs_nonneg (b-v)),
    mul_le_mul_of_nonneg_right q.le (abs_nonneg (a-u)),
    mul_le_mul_of_nonneg_right h₁.le (abs_nonneg (b-v)), mul_nonneg (abs_nonneg (b-v)) (abs_nonneg a)]

-- 103:44-104:68 theorem ProductLimit | Apply the product error estimate on the common tail.
theorem theorem_3_1_2_b (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (x*y) atTop (𝓝 (a*b)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hx (min 1 (ε/(3*(|b|+1)))) (by positivity),
    Metric.tendsto_nhds.mp hy (min 1 (ε/(3*(|a|+1)))) (by positivity)] with n h k
  rw [Real.dist_eq, abs_sub_comm] at h k ⊢
  exact p104_l35_corrected he h k

-- 105:15-26 counterexample ZeroRelativeError | Exact readings also attain both triangle bounds.
theorem p105_l15_obstruction : ¬ (|(1:ℝ)| > |1|-|1-1|) ∧ ¬ (0 < |(1:ℝ)-1|/|1|) := by norm_num

-- 104:69-105:59 correction QuotientBudget | Keep weak triangle bounds and allow zero relative error.
theorem p105_l15_corrected {u v ε : ℝ} (he : 0 < ε) (hb : b ≠ 0)
    (h : |a-u| < min 1 (ε*|b|/8)) (k : |b-v| < min (|b|/4) (ε*b^2/(16*(|a|+1)))) :
    |a/b-u/v| < ε := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨k₁,k₂⟩ := lt_min_iff.mp k
  have bp := abs_pos.mpr hb
  have p : |u| < |a|+1 := by linarith [abs_sub_abs_le_abs_sub u a,abs_sub_comm a u]
  have q : |b|/2 < |v| := by linarith [abs_sub_abs_le_abs_sub b v]
  have vp := (half_pos bp).trans q
  have r : |b-v|/|v| < 1/2 := (div_lt_iff₀ vp).mpr (by linarith)
  have l := Chapter02.formula_2_3 a b u v hb (abs_pos.mp vp) (by linarith)
  have w : b^2 < 4*v^2 := by nlinarith [sq_abs b,sq_abs v]
  have i : |u| * |b-v| < ε/4*v^2 := by
    rw [lt_div_iff₀ (by positivity)] at k₂
    nlinarith [mul_le_mul_of_nonneg_right p.le (abs_nonneg (b-v)),mul_lt_mul_of_pos_left w he]
  have j : |v| * |a-u| < ε/4*v^2 := by
    have d : |a-u| < ε/4*|v| := by nlinarith
    rw [← sq_abs v]; nlinarith [mul_lt_mul_of_pos_left d vp]
  have s : 0 < v^2 := sq_pos_of_ne_zero (abs_pos.mp vp)
  refine l.trans_lt ?_
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by linarith : 0 < 1-|b-v|/|v|)]
  exact lt_trans ((div_lt_iff₀ s).mpr (show _ < ε/2*v^2 by linarith)) (by nlinarith)

-- 103:44-105:66 theorem QuotientLimit | Require the quotient to exist at every rank and at the limit.
theorem theorem_3_1_2_c (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (_ : ∀ n, y n ≠ 0) (hb : b ≠ 0) : Tendsto (x/y) atTop (𝓝 (a/b)) := by
  have bp := abs_pos.mpr hb
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hx (min 1 (ε*|b|/8)) (by positivity),
    Metric.tendsto_nhds.mp hy (min (|b|/4) (ε*b^2/(16*(|a|+1)))) (by positivity)] with n h k
  rw [Real.dist_eq, abs_sub_comm] at h k ⊢
  exact p105_l15_corrected he hb h k

-- 105:68-106:10 theorem TailOrder | Separate two limits by a fixed intermediate number.
theorem theorem_3_1_3_a (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : a < b) : ∃ N, ∀ n > N, x n < y n := by
  obtain ⟨c,u,v⟩ := exists_between h
  exact after.mp ((hx.eventually (gt_mem_nhds u)).and
    (hy.eventually (lt_mem_nhds v)) |>.mono fun _ t => t.1.trans t.2)

-- 106:4-15 theorem Squeeze | Comparison need only hold eventually.
theorem theorem_3_1_3_b (hx : Tendsto x atTop (𝓝 a)) (hz : Tendsto z atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, x n ≤ y n ∧ y n ≤ z n) : Tendsto y atTop (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hz (h.mono fun _ t => t.1) (h.mono fun _ t => t.2)

-- 106:16-25 corollary TailLowerBounds | (a–d) Strict or weak comparisons with a sequence or a constant give weak limit bounds.
theorem corollary_3_1_3 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    ((∀ᶠ n in atTop, y n < x n) → b ≤ a) ∧ ((∀ᶠ n in atTop, y n ≤ x n) → b ≤ a) ∧
    ((∀ᶠ n in atTop, b < x n) → b ≤ a) ∧ ((∀ᶠ n in atTop, b ≤ x n) → b ≤ a) :=
  ⟨fun k => le_of_tendsto_of_tendsto hy hx (k.mono fun _ h => h.le),
    le_of_tendsto_of_tendsto hy hx,fun k => ge_of_tendsto hx (k.mono fun _ h => h.le),
    ge_of_tendsto hx⟩

-- 106:26-29 counterexample VanishingStrictness | Positive terms can tend to zero.
theorem p106_l26 : (∀ n, 0 < 1/rank n) ∧ Tendsto (fun n => 1/rank n) atTop (𝓝 0) :=
  ⟨fun n => one_div_pos.mpr (rank_pos n),example_3_1_1.1⟩

abbrev Sequence := @definition_3_1_1
abbrev SequenceLimit := @definition_3_1_2
abbrev SequencePrecision := @p101_l18
abbrev Converges := @definition_3_1_3
abbrev ReciprocalLimit := @example_3_1_1
abbrev SuccessorRatio := @example_3_1_2
abbrev AlternatingError := @example_3_1_3
abbrev SineOverIndex := @example_3_1_4
abbrev InverseGeometric := @example_3_1_5
abbrev GeometricEquality := @p102_l30_obstruction
abbrev GeometricMagnitude := @p102_l30_corrected
abbrev AlternateRanks := @example_3_1_6
abbrev SignOrigin := @example_3_1_7_obstruction
abbrev AlternatingDivergence := @example_3_1_7_corrected
abbrev ConstantSequence := @p102_l64
abbrev UltimatelyConstant := @definition_3_1_4
abbrev StrictBound := @definition_3_1_5
abbrev ConstantTailLimit := @theorem_3_1_1_a
abbrev FiniteExceptions := @theorem_3_1_1_b
abbrev UniqueLimit := @theorem_3_1_1_c
abbrev ConvergenceBound := @theorem_3_1_1_d
abbrev SequenceOperations := @definition_3_1_6
abbrev AdditionLimit := @theorem_3_1_2_a
abbrev ExactErrors := @p104_l35_obstruction
abbrev ThirdsAllocation := @p104_l35_corrected
abbrev ProductLimit := @theorem_3_1_2_b
abbrev ZeroRelativeError := @p105_l15_obstruction
abbrev QuotientBudget := @p105_l15_corrected
abbrev QuotientLimit := @theorem_3_1_2_c
abbrev TailOrder := @theorem_3_1_3_a
abbrev Squeeze := @theorem_3_1_3_b
abbrev TailLowerBounds := @corollary_3_1_3
abbrev VanishingStrictness := @p106_l26

end
end Zorich.MathematicalAnalysis1.Chapter03
