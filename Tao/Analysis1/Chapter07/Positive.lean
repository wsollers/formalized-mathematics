import Tao.Analysis1.Chapter07.SeriesLaws
import Tao.Analysis1.Chapter06.StandardLimits
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Finset Filter
variable {a b : Stream} {x y : ℝ}

-- 187:11-17 Nonnegative terms make the two convergence tests identical.
theorem p187_l11 (p : ∀ i, 0 ≤ a i) : Absolute a ↔ Conditional a := by
  simp only [Absolute,definition_7_2_8,Conditional,p183_l50,fun i => abs_of_nonneg (p i)]
abbrev NonnegativeConvergence := @p187_l11

-- 187:11-17 For nonnegative terms only, ordered limits are equivalent to unordered sums.
theorem p187_l11_bridge (p : ∀ i, 0 ≤ a i) (x : ℝ) : SumsTo a x ↔ HasSum a x :=
  (hasSum_iff_tendsto_nat_of_nonneg p x).symm
abbrev PositiveSumBridge := @p187_l11_bridge

-- 187:18-23 Each added term is nonnegative, so all partial sums are nondecreasing.
theorem p187_l18 (p : ∀ i, 0 ≤ a i) : Monotone (Prefix a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefix_succ]
  exact le_add_of_nonneg_right (p n)
abbrev IncreasingPrefixes := @p187_l18

-- 187:23-34 The partial sums starting with the first term need only an upper bound.
theorem proposition_7_3_1 (p : ∀ i, 0 ≤ a i) :
    SeriesConverges a ↔ ∃ M : ℝ, ∀ n : ℕ, Prefix a (n+1) ≤ M := by
  constructor
  · intro h
    obtain ⟨M,_,hm⟩ := ConvergentMajorant _ h
    exact ⟨M,fun n => (le_abs_self _).trans (hm _)⟩
  · rintro ⟨M,H⟩
    have b (n : ℕ) := (p187_l18 p (Nat.le_succ n)).trans (H n)
    obtain ⟨L,h,_,_⟩ := IncreasingLimit (Prefix a) M b (fun i => p187_l18 p (Nat.le_succ i))
    exact ⟨L,h⟩
abbrev BoundedPrefixCriterion := @proposition_7_3_1

theorem prefix_le_limit (p : ∀ i, 0 ≤ a i) (h : SumsTo a x) (n : ℕ) : Prefix a n ≤ x :=
  le_of_tendsto_of_tendsto tendsto_const_nhds h
    ((eventually_ge_atTop n).mono fun _ hn => p187_l18 p hn)

-- 191:5-5 Use the upper bound on dominant partial sums to obtain both convergence and the two bounds.
theorem exercise_7_3_1 (h : ∀ i, |a i| ≤ b i) (t : SumsTo b y) :
    ∃ L M, SumsTo a L ∧ SumsTo (fun i => |a i|) M ∧ |L| ≤ M ∧ M ≤ y := by
  have p (i) := (abs_nonneg _).trans (h i)
  have bnd (n) : Prefix (fun i => |a i|) n ≤ Prefix b n := sum_le_sum fun i _ => h i
  have conv := (proposition_7_3_1 (a := fun i => |a i|) (fun _ => abs_nonneg _)).mpr
    ⟨y,fun n => (bnd _).trans (prefix_le_limit p t _)⟩
  obtain ⟨M,u⟩ := conv
  obtain ⟨L,v,le⟩ := exercise_7_2_4 (a := a) u
  exact ⟨L,M,v,u,le,le_of_tendsto_of_tendsto' u t bnd⟩
abbrev ComparisonFromBoundedPrefixes := @exercise_7_3_1

-- 187:36-58 Domination by a convergent series gives absolute convergence and the full chain of inequalities.
theorem corollary_7_3_2 (h : ∀ i, |a i| ≤ b i) (t : SeriesConverges b) :
    ∃ (k : SeriesConverges a) (u : Absolute a),
      |SeriesValue a k| ≤ SeriesValue (fun i => |a i|) u ∧
      SeriesValue (fun i => |a i|) u ≤ SeriesValue b t := by
  obtain ⟨L,M,v,w,l,r⟩ := exercise_7_3_1 h (valueSums t)
  have k : SeriesConverges a := ⟨L,v⟩
  have u : Absolute a := ⟨M,w⟩
  refine ⟨k,u,?_⟩
  rw [remark_7_2_3 (valueSums k) v,remark_7_2_3 (valueSums u) w]
  exact ⟨l,r⟩
abbrev DominatedAbsoluteSum := @corollary_7_3_2

-- 187:59-64 Failure of absolute convergence below forces divergence above.
theorem p187_l59 (h : ∀ i, |a i| ≤ b i) (d : ¬Absolute a) : SeriesDiverges b :=
  fun hb => d (corollary_7_3_2 h hb).choose_spec.choose
abbrev ComparisonContrapositive := @p187_l59

-- 191:7-8 With magnitude at least one the powers violate the term test.
theorem exercise_7_3_2_hint_zero (h : 1 ≤ |x|) : SeriesDiverges (fun i => x^i) := by
  intro c
  obtain ⟨N,H⟩ := (WeakLimitCriterion _ _).mp (exercise_7_2_3 c) (1/2) (by norm_num)
  have b := H N le_rfl
  rw [sub_zero,abs_pow] at b
  linarith [one_le_pow₀ h (n := N)]
abbrev GeometricTermObstruction := @exercise_7_3_2_hint_zero

-- 191:8-14 Induct on the number of terms before dividing by the nonzero denominator.
theorem exercise_7_3_2_hint (x : ℝ) (h : x ≠ 1) (N : ℕ) :
    Prefix (fun i => x^i) (N+1) = (1-x^(N+1))/(1-x) := by
  have aux (k : ℕ) : Prefix (fun i => x^i) k * (1-x) = 1-x^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [prefix_succ,add_mul,ih,pow_succ]; ring
  exact (eq_div_iff (sub_ne_zero.mpr (Ne.symm h))).mpr (aux _)
abbrev GeometricInduction := exercise_7_3_2_hint

-- 191:14-14 The geometric remainder tends to zero by the small-base limit.
theorem exercise_7_3_2_hint_limit (h : |x| < 1) : SumsTo (fun i => x^i) (1/(1-x)) := by
  have ne : x ≠ 1 := ne_of_lt ((le_abs_self x).trans_lt h)
  have t := ((SmallBaseLimit x h).const_sub 1).div_const (1-x)
  rw [sub_zero] at t
  exact (ShiftLimit _ _ 1).mpr (t.congr fun i => (GeometricInduction x ne i).symm)
abbrev OrderedGeometricValue := @exercise_7_3_2_hint_limit

-- 191:6-14 Apply the same formula to the magnitude to obtain absolute convergence.
theorem exercise_7_3_2 (x : ℝ) :
    (1 ≤ |x| → SeriesDiverges (fun i => x^i)) ∧
    (|x| < 1 → Absolute (fun i => x^i) ∧ SumsTo (fun i => x^i) (1/(1-x))) := by
  refine ⟨exercise_7_3_2_hint_zero,fun h => ⟨?_,exercise_7_3_2_hint_limit h⟩⟩
  unfold Absolute definition_7_2_8
  simp_rw [abs_pow]
  exact ⟨_,exercise_7_3_2_hint_limit (x := |x|) (by simpa using h)⟩
abbrev GeometricBothCases := exercise_7_3_2

-- 188:10-18 The geometric series from zero, including divergence at both endpoints.
theorem lemma_7_3_3 (x : ℝ) :
    (1 ≤ |x| → SeriesDiverges (fun i => x^i)) ∧
    (|x| < 1 → Absolute (fun i => x^i) ∧ SumsTo (fun i => x^i) (1/(1-x))) :=
  exercise_7_3_2 x
abbrev GeometricSeries := lemma_7_3_3

-- 190:35-37 Convergence is equivalent to strict membership in the interval of geometric ratios.
theorem p190_l35 (x : ℝ) : SeriesConverges (fun i => x^i) ↔ |x| < 1 :=
  ⟨fun c => lt_of_not_ge fun h => (GeometricSeries x).1 h c,
    fun h => ⟨_,((GeometricSeries x).2 h).2⟩⟩
abbrev GeometricRadius := p190_l35

-- 191:15-18 A zero absolute sum forces each individual magnitude to vanish.
theorem exercise_7_3_3 (h : SumsTo (fun i => |a i|) 0) (n : ℕ) : a n = 0 := by
  have H := prefix_le_limit (fun i => abs_nonneg (a i)) h (n+1)
  rw [prefix_succ] at H
  have b : 0 ≤ Prefix (fun i => |a i|) n := sum_nonneg fun _ _ => abs_nonneg _
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
abbrev ZeroAbsoluteTotal := @exercise_7_3_3

end Tao.Analysis1.Chapter07
