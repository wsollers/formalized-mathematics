import Lebl.BasicAnalysis1.Chapter07.Sequences
import Mathlib.Data.EReal.Basic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric
open scoped Topology ENNReal

def cap (x y : ℝ) := min 1 |x-y|

theorem exercise_7_3_2_a : definition_7_1_1 cap := by
  have h := exercise_7_1_5 (X := ℝ) (φ := min 1)
    (fun _ _ _ _ k => min_le_min le_rfl k) (fun _ t => le_min zero_le_one t)
    (fun a t => by
      rcases le_total a 1 with i|i
      · rw [min_eq_right i]
      · simp [min_eq_left i,show a ≠ 0 by linarith])
    (fun a p b q => by simp only [min_def]; split_ifs <;> linarith)
  convert h using 1
  exact funext fun x => funext fun y => by simp [cap,Real.dist_eq]
abbrev CappedLineMetric := exercise_7_3_2_a -- 277:31-36 Truncate the usual line distance at one.

theorem exercise_7_3_2_b {u : ℕ → ℝ} {p : ℝ} : LimBy cap u p ↔ SeqLim u p := by
  rw [definition_7_3_2]
  constructor
  · intro h ε t
    obtain ⟨N,k⟩ := h (min 1 ε) (lt_min zero_lt_one t)
    refine ⟨N,fun n hn => ?_⟩
    have a := k n hn
    rw [Real.dist_eq]; unfold cap at a
    exact lt_of_not_ge fun l => a.not_ge (min_le_min le_rfl l)
  · intro h ε t
    obtain ⟨N,k⟩ := h ε t
    exact ⟨N,fun n hn => lt_of_le_of_lt (min_le_right ..) (by simpa [Real.dist_eq] using k n hn)⟩
abbrev CappingPreservesLimits := @exercise_7_3_2_b -- 277:37-37 Capped and ordinary limits agree at each real point.

theorem exercise_7_3_2_c : ∃ u : ℕ → ℝ, (∀ n, cap 0 (u n) ≤ 1) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p, ¬LimBy cap (u ∘ φ) p := by
  refine ⟨Nat.cast,fun _ => min_le_left ..,fun φ m p h => ?_⟩
  have t := (tendsto_natCast_atTop_atTop (R := ℝ)).comp m.tendsto_atTop
  obtain ⟨k,i,j⟩ := ((t.eventually (eventually_gt_atTop (p+1))).and
    ((exercise_7_3_2_b.mp h).eventually (gt_mem_nhds (lt_add_one p)))).exists
  exact i.not_ge j.le
abbrev BoundedWithoutConvergingSubsequence := exercise_7_3_2_c -- 277:38-38 The counting sequence stays bounded after capping but every subsequence escapes.

def chart (x : ℝ) := x / (1+|x|)
def unchart (y : ℝ) := y / (1-|y|)

theorem chartProps (x : ℝ) : |chart x| < 1 ∧ unchart (chart x) = x := by
  have p : 0 < 1+|x| := by positivity
  have e : |chart x| = |x| / (1+|x|) := by rw [chart,abs_div,abs_of_pos p]
  have l : |chart x| < 1 := by rw [e]; exact (div_lt_one p).2 (by linarith)
  refine ⟨l,?_⟩
  unfold unchart
  rw [div_eq_iff (sub_pos.mpr l).ne',e,chart]
  field_simp; ring

def mark : EReal → ℝ := EReal.rec (motive := fun _ => ℝ) (-1) chart 1
def extendedDist (x y : EReal) := |mark x - mark y|

theorem p278_l03 (x y : ℝ) :
    extendedDist x y = |chart x-chart y| ∧ extendedDist ⊤ x = |1-chart x| ∧
    extendedDist ⊥ x = |1+chart x| ∧ extendedDist ⊤ ⊥ = 2 := by
  simp [extendedDist,mark,show -1-chart x = -(1+chart x) by ring]
  <;> norm_num
  rw [show -chart x + -1 = -(1+chart x) by ring,abs_neg]
abbrev ExtendedDistanceCases := p278_l03 -- 278:3-30 Finite, mixed, and opposite-infinity cases of the signed compression distance.

theorem exercise_7_3_10_a : definition_7_1_1 extendedDist := by
  apply pull example_7_1_2 (f := mark)
  have bot (x : ℝ) : chart x ≠ -1 := (abs_lt.mp (chartProps x).1).1.ne'
  have top (x : ℝ) : chart x ≠ 1 := (abs_lt.mp (chartProps x).1).2.ne
  have i : Function.Injective chart := Function.LeftInverse.injective
    (show Function.LeftInverse unchart chart from fun x => (chartProps x).2)
  intro x y
  cases x <;> cases y <;> norm_num [mark,i.eq_iff,bot,top,Ne.symm (bot _),Ne.symm (top _)]
abbrev ExtendedRealMetric := exercise_7_3_10_a -- 278:31-31 Pull back the line metric along the injective chart with endpoints.

theorem chartLimit {u : ℕ → ℝ} {p : EReal} :
    LimBy extendedDist (fun n => (u n : EReal)) p ↔ SeqLim (chart ∘ u) (mark p) := by
  rw [definition_7_3_2]
  simp [LimBy,extendedDist,Real.dist_eq,mark]

theorem exercise_7_3_10_b (u : ℕ → ℝ) (h : ∀ M, ∃ N, ∀ n ≥ N, M ≤ u n) :
    LimBy extendedDist (fun n => (u n : EReal)) ⊤ := by
  have t := tendsto_atTop.2 (fun M => eventually_atTop.2 (h M))
  apply chartLimit.mpr
  change SeqLim (chart ∘ u) 1
  refine (p256_l39.2.2.comp t).congr' ?_
  filter_upwards [t.eventually (eventually_ge_atTop 0)] with n hn
  simp [chart,shrink,abs_of_nonneg hn,add_comm]
abbrev PositiveEscapeAsLimit := exercise_7_3_10_b -- 278:32-35 Every real sequence eventually above each threshold tends to the upper endpoint.

theorem exercise_7_3_10_c (u : ℕ → ℝ) (p : ℝ) :
    LimBy extendedDist (fun n => (u n : EReal)) p ↔ SeqLim u p := by
  rw [chartLimit]
  change SeqLim (chart ∘ u) (chart p) ↔ _
  constructor
  · intro h
    have t := h.div (tendsto_const_nhds.sub h.abs) (sub_pos.mpr (chartProps p).1).ne'
    change SeqLim (fun n => unchart (chart (u n))) (unchart (chart p)) at t
    simpa only [(chartProps _).2] using t
  · exact fun h => h.div (tendsto_const_nhds.add h.abs) (by positivity)
abbrev FiniteChartLimits := exercise_7_3_10_c -- 278:36-37 The inverse chart is continuous at every finite image.

abbrev Rows (n : ℕ) := Fin n → ℝ
abbrev rowSum {n} (x y : Rows n) := ∑ i, |x i-y i|
abbrev rowMax {n} (x y : Rows n) := dist x y

theorem p278_l52 {n : ℕ} [NeZero n] (x y : Rows n) :
    IsGreatest (range (fun i => |x i-y i|)) (rowMax x y) := by
  have e : rowMax x y = ⨆ i, |x i-y i| := by
    have b := (finite_range (fun i => |x i-y i|)).bddAbove
    apply le_antisymm
    · apply (dist_pi_le_iff ((abs_nonneg _).trans (le_ciSup b (Classical.arbitrary (Fin n))))).mpr
      intro i
      rw [Real.dist_eq]
      exact le_ciSup b i
    apply ciSup_le
    intro i
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff dist_nonneg).mp le_rfl i
  rw [e]
  exact (finite_range _).isClosed.isGreatest_csSup (range_nonempty _) (finite_range _).bddAbove
abbrev MaximumCoordinateDifference := @p278_l52 -- 278:52-58 In positive finite dimension the uniform distance is an attained maximum.

theorem exercise_7_3_14_a (n : ℕ) :
    definition_7_1_1 (@rowSum n) ∧ definition_7_1_1 (@rowMax n) := by
  induction n with
  | zero =>
    refine ⟨?_,laws _⟩
    constructor <;> intros <;> simp [rowSum] <;> exact Subsingleton.elim _ _
  | succ n ih =>
    let f : Rows (n+1) → ℝ × Rows n := fun x => (x 0,fun i => x i.succ)
    have i : Function.Injective f := by
      intro x y e; funext j
      exact Fin.cases (congrArg Prod.fst e) (fun k => congrFun (congrArg Prod.snd e) k) j
    constructor
    · letI := install ih.1
      have t := pull (exercise_7_1_6_a ℝ (Rows n)) i
      change definition_7_1_1 (fun x y : Rows (n+1) => dist (x 0) (y 0) +
        rowSum (fun j : Fin n => x j.succ) (fun j => y j.succ)) at t
      unfold rowSum
      simpa only [rowSum,Fin.sum_univ_succ,Real.dist_eq] using t
    · have t := pull (exercise_7_1_6_b ℝ (Rows n)) i
      have eq (x y : Rows (n+1)) : rowMax x y =
          max (dist (f x).1 (f y).1) (dist (f x).2 (f y).2) := by
        apply le_antisymm
        · rw [rowMax,dist_pi_le_iff (by positivity)]
          intro j
          exact Fin.cases (le_max_left ..) (fun k =>
            ((dist_pi_le_iff dist_nonneg).mp (le_refl (dist (f x).2 (f y).2)) k).trans
              (le_max_right ..)) j
        · have k := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y))
          exact max_le (k 0) ((dist_pi_le_iff dist_nonneg).mpr fun j => k j.succ)
      exact (show @rowMax (n+1) = _ from funext fun x => funext (eq x)).symm ▸ t
abbrev IteratedProductMetrics := exercise_7_3_14_a -- 278:59-60 Iterate both two-factor product constructions, splitting off the first coordinate.

theorem exercise_7_3_14_b {n} (u : ℕ → E n) (p : E n) :
    (SeqLim u p ↔ LimBy rowSum (fun j i => u j i) (fun i => p i)) ∧
    (SeqLim u p ↔ LimBy rowMax (fun j i => u j i) (fun i => p i)) := by
  have m := @proposition_7_3_9 n u p
  refine ⟨?_,m.trans (tendsto_pi_nhds.symm.trans definition_7_3_2)⟩
  let e := PiLp.homeomorph 1 (fun _ : Fin n => ℝ)
  have t : SeqLim u p ↔ SeqLim (fun j => e.symm (fun i => u j i)) (e.symm (fun i => p i)) := by
    rw [SeqLim,SeqLim,e.isInducing.tendsto_nhds_iff]
    simpa [Function.comp_def,tendsto_pi_nhds] using m
  rw [t,definition_7_3_2]
  simp only [LimBy,PiLp.dist_eq_of_L1,Real.dist_eq,rowSum]
  <;> rfl
abbrev ThreeEquivalentTupleLimits := @exercise_7_3_14_b -- 278:61-68 Sum, maximum and Euclidean distances detect the same limits.

end Lebl.BasicAnalysis1.Chapter07
