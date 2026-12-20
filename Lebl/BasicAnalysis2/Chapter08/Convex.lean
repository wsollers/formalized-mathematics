import Lebl.BasicAnalysis2.Chapter08.Functions
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Metric Module
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {n : ℕ}

abbrev p016_l52 := @convex_iff_segment_subset
abbrev SegmentCriterion := @p016_l52 -- 16:52-54 Convexity is containment of every joining segment.

theorem p016_l55 {s : Set ℝ} : Convex ℝ s ↔ IsPreconnected s :=
  convex_iff_ordConnected.trans isPreconnected_iff_ordConnected.symm
abbrev RealIntervals := @p016_l55 -- 16:55-56 On the line convexity and connectedness without a nonemptiness condition coincide.

theorem p016_l57 : IsConnected ({0}ᶜ : Set (E 2)) ∧ ¬Convex ℝ ({0}ᶜ : Set (E 2)) := by
  refine ⟨(isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank,p012_l54]; norm_num) 0).isConnected,fun h => ?_⟩
  have e : axis (0 : Fin 2) ≠ 0 := by simp [axis]
  have k := h (show axis (0:Fin 2) ∈ ({0}ᶜ : Set (E 2)) from e)
    (show -axis (0:Fin 2) ∈ ({0}ᶜ : Set (E 2)) from neg_ne_zero.mpr e)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa using k
abbrev PuncturedPlane := p016_l57 -- 16:56-60 Opposite directions obstruct convexity but not connectivity.

theorem proposition_8_1_20 (x : E n) (r : ℝ) : Convex ℝ (ball x r) := convex_ball _ _
abbrev EuclideanBallConvex := @proposition_8_1_20 -- 16:61-61 Open Euclidean balls are convex.

theorem example_8_1_21 (p : Submodule ℝ V) : Convex ℝ (p : Set V) := p.convex
abbrev ConvexSubspace := @example_8_1_21 -- 17:8-9 Subspaces contain all convex combinations.

def densities : Set Curves := {f | mass f ≤ 1 ∧ ∀ x, 0 ≤ f x}
theorem example_8_1_22 : Convex ℝ densities ∧ (1:Curves) ∈ densities ∧
    (2:ℝ) • (1:Curves) ∉ densities ∧ -(1:Curves) ∉ densities := by
  refine ⟨?_,⟨mass_one.le,fun _ => zero_le_one⟩,fun h => ?_,fun h => ?_⟩
  · intro f hf g hg a b ha hb e
    constructor
    · simp only [map_add,map_smul,smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hf.1 ha,mul_le_mul_of_nonneg_left hg.1 hb]
    · intro x
      exact add_nonneg (mul_nonneg ha (hf.2 x)) (mul_nonneg hb (hg.2 x))
  · have k := h.1
    norm_num [mass_one] at k
  · have k := h.2 ⟨0,by simp⟩
    norm_num at k
abbrev BoundedMassConeSlice := example_8_1_22 -- 17:10-34 Nonnegative continuous functions of mass at most one are convex, but doubling or negating one leaves the set.

theorem proposition_8_1_23 {ι : Sort*} {s : ι → Set V} (h : ∀ i, Convex ℝ (s i)) :
    Convex ℝ (⋂ i, s i) := convex_iInter h
abbrev ConvexIntersection := @proposition_8_1_23 -- 17:35-45 Arbitrary intersections preserve convexity.

theorem p017_l46 (s : Set V) : IsLeast {t | s ⊆ t ∧ Convex ℝ t} (convexHull ℝ s) :=
  ⟨⟨subset_convexHull _ _,convex_convexHull _ _⟩,fun _ h => convexHull_min h.1 h.2⟩
abbrev LeastConvexSuperset := @p017_l46 -- 17:46-53 The hull is the least convex superset.

theorem example_8_1_24 : convexHull ℝ {(0:ℝ),1} = I := by
  rw [convexHull_pair,segment_eq_Icc zero_le_one]
abbrev EndpointHull := example_8_1_24 -- 18:3-5 Zero and one generate the closed unit interval.

theorem proposition_8_1_25 {s : Set V} (h : Convex ℝ s) (A : V →ₗ[ℝ] W) :
    Convex ℝ (A '' s) := h.linear_image A
abbrev ConvexLinearImage := @proposition_8_1_25 -- 18:8-14 Linear images preserve convexity.

theorem exercise_8_1_1 (x : E n) {r : ℝ} (_ : 0 < r) : Convex ℝ (ball x r) :=
  proposition_8_1_20 x r
abbrev BallExercise := @exercise_8_1_1 -- 18:17-18 Positive-radius open balls are convex.

theorem exercise_8_1_13 : Convex ℝ ({0} : Set ℝ) ∧ Convex ℝ ({1} : Set ℝ) ∧
    ¬Convex ℝ (({0} : Set ℝ) ∪ {1}) := by
  refine ⟨convex_singleton _,convex_singleton _,fun h => ?_⟩
  have e := h (show (0:ℝ) ∈ ({0} : Set ℝ) ∪ {1} by simp) (show (1:ℝ) ∈ ({0} : Set ℝ) ∪ {1} by simp)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  norm_num at e
abbrev DisconnectedUnion := exercise_8_1_13 -- 19:29-29 The union of two point sets omits the midpoint.

theorem exercise_8_1_14 : convexHull ℝ {plane 0 0,plane 0 1,plane 1 1} =
    {z : E 2 | 0 ≤ z 0 ∧ z 0 ≤ z 1 ∧ z 1 ≤ 1} := by
  apply Subset.antisymm
  · apply convexHull_min
    · simp [Set.insert_subset_iff,plane]
    · intro u hu v hv a b ha hb h
      obtain ⟨u₁,u₂,u₃⟩ := hu
      obtain ⟨v₁,v₂,v₃⟩ := hv
      simp only [mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      exact ⟨by positivity,add_le_add (by gcongr) (by gcongr),
        by nlinarith [mul_le_mul_of_nonneg_left u₃ ha,mul_le_mul_of_nonneg_left v₃ hb]⟩
  · intro z hz
    obtain ⟨hx,hxy,hy⟩ := hz
    let S := ({plane 0 0,plane 0 1,plane 1 1} : Set (E 2))
    have h := convex_convexHull ℝ S
    have H (v) (hv : v ∈ S) := subset_convexHull ℝ S hv
    by_cases e : z 1 = 0
    · have k : z = plane 0 0 := by ext i; fin_cases i <;> simp [plane] <;> linarith
      rw [k]; exact H _ (by simp [S])
    have pos : 0 < z 1 := lt_of_le_of_ne (hx.trans hxy) (Ne.symm e)
    have t := h (H (plane 0 1) (by simp [S])) (H (plane 1 1) (by simp [S]))
      (sub_nonneg.mpr ((div_le_one pos).mpr hxy)) (div_nonneg hx pos.le) (sub_add_cancel _ _)
    convert h (H (plane 0 0) (by simp [S])) t (sub_nonneg.mpr hy) pos.le (sub_add_cancel _ _) using 1
    ext i; fin_cases i <;> simp [plane] <;> field_simp <;> ring
abbrev ClosedUpperTriangle := exercise_8_1_14 -- 19:30-34 The three specified points generate exactly the ordered unit pairs.

theorem exercise_8_1_15 : Convex ℝ {x : E 2 | x 0 ^ 2 < x 1} := by
  intro x hx y hy a b ha hb e
  change (a*x 0+b*y 0)^2 < a*x 1+b*y 1
  have f : a*x 0^2 + b*y 0^2 < a*x 1+b*y 1 := by
    rcases ha.eq_or_lt with h|h
    · subst a; simp at e; simpa [e] using (show y 0 ^ 2 < y 1 from hy)
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left (le_of_lt hy) hb)
  have k : (a*x 0+b*y 0)^2 + a*b*(x 0-y 0)^2 = a*x 0^2 + b*y 0^2 := by
    rw [show b = 1-a by linarith]; ring
  nlinarith [show 0 ≤ a*b*(x 0-y 0)^2 by positivity]
abbrev StrictParabolaEpigraph := exercise_8_1_15 -- 19:35-38 The strict upper region of the parabola is convex.

theorem exercise_8_1_16 : Convex ℝ {f | mass f = 1} ∧ mass 0 ≠ 1 := by
  refine ⟨?_,by simp⟩
  intro f hf g hg a b _ _ e
  simpa [show mass f = 1 from hf,show mass g = 1 from hg] using e
abbrev UnitIntegralSlice := exercise_8_1_16 -- 19:39-43 Unit integral is a convex constraint excluding zero.

theorem exercise_8_1_17 {s : Set (E n)} (h : Convex ℝ s) : IsPreconnected s := h.isPreconnected
abbrev ConvexConnected := @exercise_8_1_17 -- 19:44-44 Convex sets have no separation, even when empty.

theorem exercise_8_1_18 {K : Set (E 2)} (h : Convex ℝ K)
    (axisOnly : ∀ z ∈ K, z 1 = 0 → z 0 = 0) (p : plane 0 1 ∈ K) (_ : plane 1 1 ∈ K)
    {z : E 2} (hz : z ∈ K) (hx : z 0 ≠ 0) : 0 < z 1 := by
  by_contra! e
  have d : 0 < 1-z 1 := by linarith
  have k := h hz p (one_div_pos.mpr d).le (div_nonneg (neg_nonneg.mpr e) d.le)
    (by field_simp; ring)
  have zero := axisOnly _ k (by simp [plane]; field_simp; ring)
  simp [plane,div_ne_zero,d.ne',hx] at zero

abbrev AboveTheAxis := @exercise_8_1_18 -- 19:45-46 Interpolate with the upper vertical vertex to rule out nonpositive height away from the vertical axis.

end Lebl.BasicAnalysis2.Chapter08
