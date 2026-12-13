import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! §7.10, Exercise 13 and Note 210. The displayed series need not
converge. Subtracting the value of each term at zero removes precisely
this obstruction and leaves all difference quotients unchanged. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology
noncomputable section

theorem exercise_7_10_13_counterexample :
    ∃ a : ℕ → ℝ, (range a).Countable ∧
      ¬ Summable (fun k => |0 - a k| / 10 ^ (k + 1)) := by
  refine ⟨fun k => 10 ^ (k + 1), countable_range _, ?_⟩
  intro h
  have he : (fun k : ℕ => |(0 : ℝ) - 10 ^ (k + 1)| / 10 ^ (k + 1)) = fun _ => 1 := by
    funext k
    have hp : 0 < (10 : ℝ) ^ (k + 1) := by positivity
    rw [zero_sub, abs_neg, abs_of_pos hp, div_self hp.ne']
  rw [he] at h
  haveI : Finite ℕ := Finite.of_summable_const zero_lt_one h
  exact not_finite ℕ

abbrev ExponentialEnumerationMakesEveryTermOneAtZero := exercise_7_10_13_counterexample

private def weight (k : ℕ) : ℝ := 1 / 10 ^ (k + 1)

private theorem weightPos (k : ℕ) : 0 < weight k := by unfold weight; positivity

private theorem weightsSummable : Summable weight := by
  have h := (summable_geometric_of_lt_one (r := (1 / 10 : ℝ))
    (by norm_num) (by norm_num)).mul_right (1 / 10)
  change Summable (fun k : ℕ => 1 / (10 : ℝ) ^ (k + 1))
  simp only [← pow_succ] at h
  simpa only [one_div_pow] using h

private def vertexTerm (a c : ℕ → ℝ) (x : ℝ) (k : ℕ) :=
  (|x - a k| - c k) * weight k

private def vertexSum (a c : ℕ → ℝ) (x : ℝ) := ∑' k, vertexTerm a c x k

private theorem termDifference (a c : ℕ → ℝ) (x y : ℝ) (k : ℕ) :
    |vertexTerm a c y k - vertexTerm a c x k| ≤ |y - x| * weight k := by
  unfold vertexTerm
  rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (weightPos k)]
  apply mul_le_mul_of_nonneg_right _ (weightPos k).le
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (y - a k) (x - a k)

private theorem allTermsSummable {a c : ℕ → ℝ} (h : Summable (vertexTerm a c 0))
    (x : ℝ) : Summable (vertexTerm a c x) := by
  have hd : Summable (fun k => vertexTerm a c x k - vertexTerm a c 0 k) :=
    (weightsSummable.mul_left |x - 0|).of_norm_bounded fun k => by
      rw [Real.norm_eq_abs]
      exact termDifference a c 0 x k
  simpa only [sub_add_cancel] using hd.add h

private theorem vertexConvex {a c : ℕ → ℝ} (h : ∀ x, Summable (vertexTerm a c x)) :
    ConvexOn ℝ univ (vertexSum a c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  simp only [smul_eq_mul, vertexSum]
  rw [← (h x).tsum_mul_left r, ← (h y).tsum_mul_left s,
    ← ((h x).mul_left r).tsum_add ((h y).mul_left s)]
  refine (h _).tsum_le_tsum (fun k => ?_) (((h x).mul_left r).add ((h y).mul_left s))
  have he : r * x + s * y - a k = r * (x - a k) + s * (y - a k) := by
    linear_combination (a k) * hrs
  have hle := abs_add_le (r * (x - a k)) (s * (y - a k))
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs] at hle
  unfold vertexTerm
  rw [he, ← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (weightPos k).le
  linarith [congrArg (· * c k) hrs]

private theorem sumOfSlopes {a c : ℕ → ℝ} (h : ∀ x, Summable (vertexTerm a c x))
    (x : ℝ) (L : Filter ℝ) [L.NeBot] (d : ℕ → ℝ)
    (hd : ∀ k, ∀ᶠ y in L, d k = slope (fun z => vertexTerm a c z k) x y) :
    Tendsto (slope (vertexSum a c) x) L (𝓝 (∑' k, d k)) := by
  let q := fun y k => slope (fun z => vertexTerm a c z k) x y
  have hb (y : ℝ) (k : ℕ) : ‖q y k‖ ≤ weight k := by
    unfold q
    rw [Real.norm_eq_abs, slope_def_field, abs_div]
    rcases eq_or_ne y x with rfl | hne
    · simpa using (weightPos k).le
    · rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne)), mul_comm (weight k)]
      exact termDifference a c x y k
  have hdb (k : ℕ) : ‖d k‖ ≤ weight k := by
    obtain ⟨y, hy⟩ := (hd k).exists
    rw [hy]
    exact hb y k
  have hw : Summable (fun k => 2 * weight k) := weightsSummable.mul_left 2
  have hwlim : Tendsto (fun S : Finset ℕ => ∑ k ∈ S, 2 * weight k) atTop
      (𝓝 (∑' k, 2 * weight k)) := hw.hasSum
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp hwlim ε hε).exists
  have htail : (∑' k : (Sᶜ : Set ℕ), 2 * weight k) < ε := by
    rw [Real.dist_eq] at hS
    linarith [(abs_lt.mp hS).1, hw.sum_add_tsum_compl (s := S)]
  -- Finitely many quotients are already exact; only the geometric tail remains.
  have head : ∀ᶠ y in L, ∀ k ∈ S, d k = q y k :=
    (eventually_all_finset S).mpr fun k _ => hd k
  filter_upwards [head] with y hy
  have hq := weightsSummable.of_norm_bounded (hb y)
  have hds := weightsSummable.of_norm_bounded hdb
  have he : slope (vertexSum a c) x y = ∑' k, q y k := by
    simp only [q, slope_def_field, vertexSum, tsum_div_const, (h y).tsum_sub (h x)]
  have hz : ∑ k ∈ S, (q y k - d k) = 0 :=
    Finset.sum_eq_zero fun k hk => sub_eq_zero.mpr (hy k hk).symm
  rw [dist_eq_norm, he, ← hq.tsum_sub hds, ← (hq.sub hds).sum_add_tsum_compl (s := S),
    hz, zero_add]
  refine lt_of_le_of_lt (tsum_of_norm_bounded (hw.subtype (Sᶜ : Set ℕ)).hasSum ?_) htail
  intro k
  exact (norm_sub_le _ _).trans ((add_le_add (hb y k) (hdb k)).trans_eq (two_mul _).symm)

private def leftWeight (a : ℕ → ℝ) (x : ℝ) (k : ℕ) :=
  if a k < x then weight k else -weight k

private def rightWeight (a : ℕ → ℝ) (x : ℝ) (k : ℕ) :=
  if a k ≤ x then weight k else -weight k

private theorem vertexSides {a c : ℕ → ℝ} (h : ∀ x, Summable (vertexTerm a c x)) (x : ℝ) :
    HasDerivWithinAt (vertexSum a c) (∑' k, leftWeight a x k) (Iio x) x ∧
    HasDerivWithinAt (vertexSum a c) (∑' k, rightWeight a x k) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio,
    hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hpos (k : ℕ) (hx : a k ≤ x) {y : ℝ} (hy : a k ≤ y) (hne : y ≠ x) :
      weight k = slope (fun z => vertexTerm a c z k) x y := by
    rw [slope_def_field, eq_div_iff (sub_ne_zero.mpr hne)]
    unfold vertexTerm
    rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy)]
    ring
  have hneg (k : ℕ) (hx : x ≤ a k) {y : ℝ} (hy : y ≤ a k) (hne : y ≠ x) :
      -weight k = slope (fun z => vertexTerm a c z k) x y := by
    rw [slope_def_field, eq_div_iff (sub_ne_zero.mpr hne)]
    unfold vertexTerm
    rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy)]
    ring
  constructor
  · refine sumOfSlopes h x (𝓝[<] x) (leftWeight a x) fun k => ?_
    unfold leftWeight
    split
    · rename_i hk
      filter_upwards [Ioo_mem_nhdsLT hk] with y hy using hpos k hk.le hy.1.le hy.2.ne
    · rename_i hk
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hneg k (le_of_not_gt hk) ((show y < x from hy).le.trans (le_of_not_gt hk))
        (show y < x from hy).ne
  · refine sumOfSlopes h x (𝓝[>] x) (rightWeight a x) fun k => ?_
    unfold rightWeight
    split
    · rename_i hk
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hpos k hk (hk.trans (show x < y from hy).le) (show x < y from hy).ne'
    · rename_i hk
      filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge hk)] with y hy
      exact hneg k (lt_of_not_ge hk).le hy.2.le hy.1.ne'

private theorem vertexResult {a c : ℕ → ℝ} (h : Summable (vertexTerm a c 0)) :
    ConvexOn ℝ univ (vertexSum a c) ∧
      ∀ x, DifferentiableAt ℝ (vertexSum a c) x ↔ x ∉ range a := by
  have hs := allTermsSummable h
  refine ⟨vertexConvex hs, fun x => ?_⟩
  obtain ⟨hl, hr⟩ := vertexSides hs x
  constructor
  · rintro hd ⟨i, hi⟩
    have hsl : Summable (leftWeight a x) := weightsSummable.of_norm_bounded fun k => by
      unfold leftWeight
      split <;> simp [Real.norm_eq_abs, abs_of_pos (weightPos k)]
    have hsr : Summable (rightWeight a x) := weightsSummable.of_norm_bounded fun k => by
      unfold rightWeight
      split <;> simp [Real.norm_eq_abs, abs_of_pos (weightPos k)]
    have hlt : (∑' k, leftWeight a x k) < ∑' k, rightWeight a x k := by
      refine hsl.tsum_lt_tsum (i := i) (fun k => ?_) ?_ hsr
      · unfold leftWeight rightWeight
        split_ifs <;> linarith [weightPos k]
      · simp only [leftWeight, rightWeight, hi, lt_self_iff_false, le_refl, if_true, if_false]
        linarith [weightPos i]
    have he₁ := (uniqueDiffWithinAt_Iio x).eq_deriv _ hl hd.hasDerivAt.hasDerivWithinAt
    have he₂ := (uniqueDiffWithinAt_Ioi x).eq_deriv _ hr hd.hasDerivAt.hasDerivWithinAt
    exact hlt.ne (he₁.trans he₂.symm)
  · intro hx
    have he : leftWeight a x = rightWeight a x := by
      funext k
      have hn : a k ≠ x := fun h' => hx ⟨k, h'⟩
      by_cases hle : a k ≤ x
      · simp [leftWeight, rightWeight, hle, lt_of_le_of_ne hle hn]
      · simp [leftWeight, rightWeight, hle, not_lt_of_ge (le_of_not_ge hle)]
    rw [← he] at hr
    exact (hasDerivAt_iff_tendsto_slope_left_right.mpr
      ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hl,
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hr⟩).differentiableAt

theorem exercise_7_10_13_corrected (a : ℕ → ℝ)
    (ha : Summable (fun k => |a k| / 10 ^ (k + 1))) :
    let F := fun x => ∑' k, |x - a k| / 10 ^ (k + 1)
    (∀ x : ℝ, Summable (fun k => |x - a k| / 10 ^ (k + 1))) ∧
      ConvexOn ℝ univ F ∧ ∀ x, DifferentiableAt ℝ F x ↔ x ∉ range a := by
  have h : Summable (vertexTerm a (fun _ => 0) 0) := by
    unfold vertexTerm weight
    simpa only [zero_sub, abs_neg, sub_zero, mul_one_div] using ha
  have hres := And.intro (allTermsSummable h) (vertexResult h)
  unfold vertexSum vertexTerm weight at hres
  simpa only [sub_zero, mul_one_div] using hres

abbrev ConvexDistanceSeriesWhenConvergentAtZero := exercise_7_10_13_corrected

theorem note_210 (a : ℕ → ℝ) :
    let F := fun x => ∑' k, (|x - a k| - |a k|) / 10 ^ (k + 1)
    (∀ x : ℝ, Summable (fun k => (|x - a k| - |a k|) / 10 ^ (k + 1))) ∧
      ConvexOn ℝ univ F ∧ ∀ x, DifferentiableAt ℝ F x ↔ x ∉ range a := by
  have h : Summable (vertexTerm a (fun k => |a k|) 0) := by
    unfold vertexTerm
    simp
  have hres := And.intro (allTermsSummable h) (vertexResult h)
  unfold vertexSum vertexTerm weight at hres
  simpa only [mul_one_div] using hres

abbrev CenteredDistanceSeriesHasExactlyThePrescribedCorners := note_210

theorem exercise_7_10_13_normalized (A : Set ℝ) (hA : A.Countable) :
    ∃ F : ℝ → ℝ, ConvexOn ℝ univ F ∧ ∀ x, DifferentiableAt ℝ F x ↔ x ∉ A := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst A
    exact ⟨fun _ => 0, convexOn_const _ convex_univ, fun x =>
      ⟨fun _ => notMem_empty _, fun _ => differentiableAt_const _⟩⟩
  obtain ⟨a, rfl⟩ := hA.exists_eq_range h
  exact ⟨_, (note_210 a).2⟩

abbrev EveryCountableSetIsTheCornerSetOfAConvexFunction := exercise_7_10_13_normalized

end

end Bruckner.ElementaryRealAnalysis.Chapter07
