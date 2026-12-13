import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceUniform
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! Exercises 13.14.4–5 and Problem 13.15.11. `IntervalBounded13 a b` is
Mathlib's ℓ∞ indexed by the points of `[a,b]` (see `p833_l29`). Its members
are actual bounded maps, with no continuity requirement or a.e. quotient. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped ENNReal

variable {a b : ℝ}

private theorem staggeredGridGap (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (m n : ℤ) :
    δ / 2 ≤ dist (c + (m : ℝ) * δ) (c + (n : ℝ) * δ + δ / 2) := by
  rw [Real.dist_eq]
  rcases le_or_gt m n with h | h
  · have hm : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr h
    refine le_trans ?_ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right hm hδ.le]
  · have hn : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
    have hh := mul_le_mul_of_nonneg_right hn hδ.le
    rw [add_mul, one_mul] at hh
    refine le_trans ?_ (le_abs_self _)
    linarith

/- Round down on `I` and to the midpoint of the same cell off `I`.
The two grids stay separated, and the first grid contains `c`. -/
private theorem staggeredApproximation (f : IntervalBounded13 a b)
    (I : Set (Icc a b)) (c δ : ℝ) (hδ : 0 < δ) :
    ∃ g : IntervalBounded13 a b, dist g f ≤ δ ∧
      (∀ x ∈ I, ∀ y ∉ I, δ / 2 ≤ dist (g x) (g y)) ∧
      ∀ y ∉ I, δ / 2 ≤ dist c (g y) := by
  classical
  let n (x : Icc a b) := ⌊(f x - c) / δ⌋
  let v (x : Icc a b) := c + (n x : ℝ) * δ + (if x ∈ I then 0 else δ / 2)
  have hv (x : Icc a b) : ‖v x - f x‖ ≤ δ := by
    have hl : (n x : ℝ) * δ ≤ f x - c :=
      (le_div_iff₀ hδ).mp (Int.floor_le ((f x - c) / δ))
    have hu : f x - c < ((n x : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one ((f x - c) / δ))
    rw [add_mul, one_mul] at hu
    rw [Real.norm_eq_abs, abs_le]
    unfold v
    split <;> constructor <;> linarith
  have hb : Memℓp v ∞ := by
    refine memℓp_infty ⟨δ + ‖f‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      ‖v x‖ = ‖v x - f x + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖v x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ δ + ‖f‖ := add_le_add (hv x) (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
  let g : IntervalBounded13 a b := ⟨v, hb⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact lp.norm_le_of_forall_le (f := g - f) hδ.le hv
  · intro x hx y hy
    change δ / 2 ≤ dist (v x) (v y)
    simpa only [v, if_pos hx, if_neg hy, add_zero] using staggeredGridGap c hδ (n x) (n y)
  · intro y hy
    change δ / 2 ≤ dist c (v y)
    simpa only [v, if_neg hy, Int.cast_zero, zero_mul, add_zero] using staggeredGridGap c hδ 0 (n y)

private theorem nowhereDenseByPerturbation {X : Type*} [MetricSpace X] {S : Set X}
    (h : ∀ f : X, ∀ δ > (0 : ℝ), ∃ g : X, dist g f ≤ δ ∧
      ∀ k : X, dist g k < δ / 4 → k ∉ S) : IsNowhereDense S := by
  apply isNowhereDense_iff_forall_notMem_nhds.mpr
  intro f _ hf
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hf
  obtain ⟨g, hg, hgap⟩ := h f (ε / 2) (half_pos hε)
  have hcl : g ∈ closure S := hsub (Metric.mem_ball.mpr (hg.trans_lt (half_lt_self hε)))
  obtain ⟨k, hk, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2 / 4) (by positivity)
  exact hgap k hdist hk

private theorem nearAtPoint {g k : IntervalBounded13 a b} {r : ℝ}
    (h : dist g k < r) (x : Icc a b) : dist (g x) (k x) < r := by
  rw [dist_eq_norm] at h ⊢
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (g - k) x).trans_lt h

private theorem noCommonValue {u v w δ : ℝ} (hgap : δ / 2 ≤ dist u v)
    (hu : dist u w < δ / 4) (hv : dist v w < δ / 4) : False := by
  linarith [dist_triangle_right u v w]

/-- Note 376, PDF 961–962. The collision obstruction works for any two
disjoint parts of the interval, in particular for rational open intervals. -/
theorem note_376 (I J : Set (Icc a b)) (hIJ : Disjoint I J) :
    IsNowhereDense {f : IntervalBounded13 a b | ∃ x ∈ I, ∃ y ∈ J, f x = f y} := by
  apply nowhereDenseByPerturbation
  intro f δ hδ
  obtain ⟨g, hg, hsep, _⟩ := staggeredApproximation f I 0 δ hδ
  refine ⟨g, hg, ?_⟩
  rintro k hk ⟨x, hx, y, hy, he⟩
  have hy' : y ∉ I := fun h => Set.disjoint_left.mp hIJ h hy
  have hx' := nearAtPoint hk x
  rw [he] at hx'
  exact noCommonValue (hsep x hx y hy') hx' (nearAtPoint hk y)

abbrev DisjointDomainCollisionsAreNowhereDense := @note_376

/-- Rational cuts separate every two points, including the endpoints. -/
theorem exercise_13_14_4 (a b : ℝ) :
    {f : IntervalBounded13 a b | Function.Injective ⇑f} ∈ residual (IntervalBounded13 a b) := by
  let A (q : ℚ) : Set (IntervalBounded13 a b) :=
    {f | ∃ x : Icc a b, x.val < (q : ℝ) ∧ ∃ y : Icc a b, (q : ℝ) < y.val ∧ f x = f y}
  have hA (q : ℚ) : IsNowhereDense (A q) := by
    refine note_376 {x : Icc a b | x.val < (q : ℝ)} {y : Icc a b | (q : ℝ) < y.val} ?_
    exact Set.disjoint_left.mpr fun x hx hy => lt_asymm (show x.val < (q : ℝ) from hx) hy
  have hm : IsMeagre (⋃ q, A q) := isMeagre_iUnion fun q => (hA q).isMeagre
  refine mem_of_superset (show (⋃ q, A q)ᶜ ∈ residual _ from hm) ?_
  intro f hf x y he
  have hn (s t : Icc a b) (hst : f s = f t) : ¬ s.val < t.val := by
    intro hlt
    obtain ⟨q, hs, ht⟩ := exists_rat_btwn hlt
    exact hf (mem_iUnion.mpr ⟨q, s, hs, t, ht, hst⟩)
  exact Subtype.ext (le_antisymm (not_lt.mp (hn y x he.symm)) (not_lt.mp (hn x y he)))

abbrev TypicalBoundedIntervalFunctionIsInjective := exercise_13_14_4

private theorem closureHitsPoint (a b c : ℝ) :
    IsNowhereDense {f : IntervalBounded13 a b | c ∈ closure (range ⇑f)} := by
  apply nowhereDenseByPerturbation
  intro f δ hδ
  obtain ⟨g, hg, _, hsep⟩ := staggeredApproximation f ∅ c δ hδ
  refine ⟨g, hg, ?_⟩
  intro k hk hc
  change c ∈ closure (range ⇑k) at hc
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hc (δ / 4) (by positivity)
  exact noCommonValue (hsep x (by simp)) hx (nearAtPoint hk x)

theorem exercise_13_14_5 (a b : ℝ) :
    {f : IntervalBounded13 a b | IsNowhereDense (range ⇑f)} ∈ residual (IntervalBounded13 a b) := by
  let B (q : ℚ) := {f : IntervalBounded13 a b | (q : ℝ) ∈ closure (range ⇑f)}
  have hm : IsMeagre (⋃ q, B q) := isMeagre_iUnion fun q => (closureHitsPoint a b q).isMeagre
  refine mem_of_superset (show (⋃ q, B q)ᶜ ∈ residual _ from hm) ?_
  intro f hf
  change interior (closure (range ⇑f)) = ∅
  by_contra h
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open isOpen_interior
    (Set.nonempty_iff_ne_empty.mpr h)
  exact hf (mem_iUnion.mpr ⟨q, show (q : ℝ) ∈ closure (range ⇑f) from interior_subset hq⟩)

abbrev TypicalBoundedIntervalFunctionHasNowhereDenseRange := exercise_13_14_5

/-- Note 384, PDF 963. Reflection about `h / 2` preserves residuality. -/
theorem note_384 (h : IntervalBounded13 a b) :
    let Y := {g : IntervalBounded13 a b | Function.Injective ⇑g}
    let H := (fun g => h - g) '' Y
    H ∈ residual (IntervalBounded13 a b) ∧ (Y ∩ H).Nonempty := by
  intro Y H
  have hY : Y ∈ residual (IntervalBounded13 a b) := exercise_13_14_4 a b
  have ht := tendsto_residual_of_isOpenMap (Homeomorph.subLeft h).continuous
    (Homeomorph.subLeft h).isOpenMap
  have hp : (fun g => h - g) ⁻¹' Y ∈ residual (IntervalBounded13 a b) := ht hY
  have hH : H ∈ residual (IntervalBounded13 a b) :=
    mem_of_superset hp fun f hf => ⟨h - f, hf, sub_sub_cancel h f⟩
  exact ⟨hH, (dense_of_mem_residual (inter_mem hY hH)).nonempty⟩

abbrev ReflectedInjectivesAreResidualAndMeetInjectives := @note_384

theorem exercise_13_15_11 (h : IntervalBounded13 a b) :
    ∃ f g : IntervalBounded13 a b, Function.Injective ⇑f ∧ Function.Injective ⇑g ∧ h = f + g := by
  obtain ⟨f, hf, g, hg, he⟩ := (note_384 h).2
  change h - g = f at he
  refine ⟨f, h - f, hf, ?_, ?_⟩
  · rw [← he, sub_sub_cancel]
    exact hg
  · rw [add_comm, sub_add_cancel]

abbrev BoundedIntervalFunctionIsSumOfTwoInjectives := @exercise_13_15_11

end Bruckner.ElementaryRealAnalysis.Chapter13
