import Bruckner.ElementaryRealAnalysis.Chapter13.TotalBounded
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IsLUB

/-! Exercise 13.12.44. As in §13.5, the radius is positive. The interval
is nondegenerate. `M[a,b]` is the sup norm on *all* bounded functions,
represented by `lp` at infinity with index type `Icc a b`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Metric
open scoped ENNReal

variable {a b r : ℝ}

private theorem separatedTranslates13 {V : Type*} [NormedAddCommGroup V]
    (c : V) (hr : 0 < r) (f : ℕ → V) (hf : ∀ n, ‖f n‖ ≤ r)
    (hsep : ∀ m n, m < n → r ≤ dist (f n) (f m)) :
    ¬ TotallyBounded (closedBall c r) ∧ ¬ IsCompact (closedBall c r) := by
  let v : ℕ → closedBall c r := fun n => ⟨f n + c, by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hf n⟩
  have hfar (m n : ℕ) (hmn : m < n) : r ≤ dist (v n) (v m) := by
    change r ≤ dist (f n + c) (f m + c)
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact hsep m n hmn
  have noNet : ¬ TotallyBounded (Set.univ : Set (closedBall c r)) := by
    intro ht
    obtain ⟨φ, hφ, hc⟩ := theorem_13_96.mp ht v
    exact p915_l10 hr (u := v) hfar hφ hc
  refine ⟨fun ht => noNet ?_, fun hc =>
    noNet (theorem_13_97.mp (isCompact_iff_isCompact_univ.mp hc)).2⟩
  have hi : Isometry ((↑) : closedBall c r → V) := isometry_subtype_coe
  apply (totallyBounded_image_iff hi.isUniformInducing).mp
  rwa [image_univ, Subtype.range_coe]

theorem exercise_13_12_44_c (hab : a < b) (c : C(Icc a b, ℝ)) (hr : 0 < r) :
    ¬ TotallyBounded (closedBall c r) ∧ ¬ IsCompact (closedBall c r) := by
  obtain ⟨t, ht, hin, _⟩ := exists_seq_strictMono_tendsto' hab
  let f : ℕ → C(Icc a b, ℝ) := fun n =>
    ⟨fun x => r * min 1 (max 0 ((x.val - t n) / (t (n + 1) - t n))),
      continuous_const.mul (continuous_const.min (continuous_const.max
        ((continuous_subtype_val.sub continuous_const).div_const _)))⟩
  apply separatedTranslates13 c hr f
  · intro n
    rw [← dist_zero_right]
    apply (ContinuousMap.dist_le hr.le).mpr
    intro x
    change dist (r * min 1 (max 0 ((x.val - t n) / (t (n + 1) - t n)))) (0 : ℝ) ≤ r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le
      (le_min zero_le_one (le_max_left _ _)))]
    exact mul_le_of_le_one_right hr.le (min_le_left _ _)
  · intro m n hmn
    let x : Icc a b := ⟨t (m + 1), Ioo_subset_Icc_self (hin _)⟩
    have hm : f m x = r := by
      have hd := sub_pos.mpr (ht (Nat.lt_succ_self m))
      simp [f, x, div_self hd.ne']
    have hn : f n x = 0 := by
      have hle : x.val ≤ t n := ht.monotone (Nat.succ_le_of_lt hmn)
      have hd := sub_pos.mpr (ht (Nat.lt_succ_self n))
      have hq := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hd.le
      change r * min 1 (max 0 ((x.val - t n) / (t (n + 1) - t n))) = 0
      rw [max_eq_left hq, min_eq_right zero_le_one, mul_zero]
    refine le_trans ?_ (ContinuousMap.dist_apply_le_dist (f := f n) (g := f m) x)
    apply le_of_eq
    rw [hn, hm, dist_zero_left, Real.norm_eq_abs, abs_of_pos hr]

abbrev ContinuousFunctionBallsContainSeparatedRamps := @exercise_13_12_44_c

private theorem supBall13 {ι : Type*} (i : ℕ → ι) (hi : Function.Injective i)
    (c : lp (fun _ : ι => ℝ) ∞) (hr : 0 < r) :
    ¬ TotallyBounded (closedBall c r) ∧ ¬ IsCompact (closedBall c r) := by
  classical
  let f : ℕ → lp (fun _ : ι => ℝ) ∞ :=
    fun n => lp.single (E := fun _ : ι => ℝ) ∞ (i n) r
  apply separatedTranslates13 c hr f
  · intro n
    exact le_of_eq ((lp.norm_single (E := fun _ : ι => ℝ) (p := ∞) (by simp) (i n) r).trans
      ((Real.norm_eq_abs r).trans (abs_of_pos hr)))
  · intro m n hmn
    rw [dist_eq_norm]
    refine le_trans ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero (f n - f m) (i n))
    have hne : i n ≠ i m := hi.ne hmn.ne'
    rw [lp.coeFn_sub, Pi.sub_apply]
    unfold f
    apply le_of_eq
    rw [lp.single_apply_self, lp.single_apply_ne (E := fun _ : ι => ℝ) ∞ (i m) r hne,
      sub_zero, Real.norm_eq_abs, abs_of_pos hr]

theorem exercise_13_12_44_m (hab : a < b) (c : lp (fun _ : Icc a b => ℝ) ∞) (hr : 0 < r) :
    ¬ TotallyBounded (closedBall c r) ∧ ¬ IsCompact (closedBall c r) := by
  obtain ⟨t, ht, hin, _⟩ := exists_seq_strictMono_tendsto' hab
  let i : ℕ → Icc a b := fun n => ⟨t n, Ioo_subset_Icc_self (hin n)⟩
  exact supBall13 i (fun _ _ h => ht.injective (congrArg Subtype.val h)) c hr

abbrev BoundedFunctionBallsContainSeparatedSpikes := @exercise_13_12_44_m

theorem exercise_13_12_44_infty (c : lp (fun _ : ℕ => ℝ) ∞) (hr : 0 < r) :
    ¬ TotallyBounded (closedBall c r) ∧ ¬ IsCompact (closedBall c r) :=
  supBall13 id Function.injective_id c hr

abbrev BoundedSequenceBallsContainSeparatedSpikes := @exercise_13_12_44_infty

theorem exercise_13_12_44 (hab : a < b) (hr : 0 < r) :
    (∀ c : C(Icc a b, ℝ), ¬ IsCompact (closedBall c r)) ∧
    (∀ c : lp (fun _ : Icc a b => ℝ) ∞, ¬ IsCompact (closedBall c r)) ∧
    (∀ c : lp (fun _ : ℕ => ℝ) ∞, ¬ IsCompact (closedBall c r)) :=
  ⟨fun c => (exercise_13_12_44_c hab c hr).2, fun c => (exercise_13_12_44_m hab c hr).2,
    fun c => (exercise_13_12_44_infty c hr).2⟩

abbrev NoncompactClosedBallsInThreeSupSpaces := @exercise_13_12_44

theorem exercise_13_12_44_degenerate (a r : ℝ) (c : C(Icc a a, ℝ))
    (d : lp (fun _ : Icc a a => ℝ) ∞) :
    IsCompact (closedBall c r) ∧ IsCompact (closedBall d r) := by
  classical
  let t : Icc a a := ⟨a, le_rfl, le_rfl⟩
  have hu (x : Icc a a) : x = t := Subtype.ext (le_antisymm x.property.2 x.property.1)
  constructor
  · have hc : LipschitzWith 1 (ContinuousMap.const (Icc a a) : ℝ → C(Icc a a, ℝ)) :=
      LipschitzWith.mk_one fun _ _ => (ContinuousMap.dist_le dist_nonneg).mpr fun _ => le_rfl
    refine ((isCompact_closedBall (c t) r).image hc.continuous).of_isClosed_subset
      isClosed_closedBall ?_
    intro f hf
    refine ⟨f t, mem_closedBall.mpr ((ContinuousMap.dist_apply_le_dist t).trans
      (mem_closedBall.mp hf)), ?_⟩
    apply ContinuousMap.ext
    intro x
    rw [hu x, ContinuousMap.const_apply]
  · have h := lp.isometry_single (E := fun _ : Icc a a => ℝ) (p := ∞) t
    refine ((isCompact_closedBall (d t) r).image h.continuous).of_isClosed_subset
      isClosed_closedBall ?_
    intro f hf
    refine ⟨f t, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hf ⊢
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (f - d) t).trans hf
    · apply lp.ext
      funext x
      rw [hu x, lp.single_apply_self]

abbrev SingletonIntervalFunctionBallsAreCompact := exercise_13_12_44_degenerate

end Bruckner.ElementaryRealAnalysis.Chapter13
