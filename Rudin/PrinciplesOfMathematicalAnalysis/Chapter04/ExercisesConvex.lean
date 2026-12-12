import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesDistance
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

variable {a b : ℝ} {f : ℝ → ℝ}

theorem exercise_4_23 : ConvexOn ℝ (Ioo a b) f ↔
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ t ∈ Ioo (0 : ℝ) 1,
      f (t*x + (1-t)*y) ≤ t*f x + (1-t)*f y := by
  constructor
  · intro h x hx y hy t ht
    exact h.2 hx hy ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
  intro h
  refine convexOn_iff_forall_pos.mpr ⟨convex_Ioo a b, ?_⟩
  intro x hx y hy u v hu hv he
  rw [show v = 1-u by linarith]
  exact h x hx y hy u ⟨hu,by linarith⟩
abbrev StrictWeightConvexityCriterion := @exercise_4_23

theorem exercise_4_23_continuous (h : ConvexOn ℝ (Ioo a b) f) :
    ContinuousOn f (Ioo a b) := h.continuousOn isOpen_Ioo
abbrev ConvexFunctionsContinuousOnOpenIntervals := @exercise_4_23_continuous

theorem exercise_4_23_comp {g : ℝ → ℝ} {s : Set ℝ} (h : ConvexOn ℝ (Ioo a b) f)
    (k : ConvexOn ℝ s g) (hm : MonotoneOn g s) (hs : MapsTo f (Ioo a b) s) :
    ConvexOn ℝ (Ioo a b) (g ∘ f) := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy u v hu hv he
  exact (hm (hs (h.1 hx hy hu hv he)) (k.1 (hs hx) (hs hy) hu hv he)
    (h.2 hx hy hu hv he)).trans (k.2 (hs hx) (hs hy) hu hv he)
abbrev IncreasingConvexComposition := @exercise_4_23_comp

theorem exercise_4_23_exp (h : ConvexOn ℝ (Ioo a b) f) :
    ConvexOn ℝ (Ioo a b) (Real.exp ∘ f) :=
  exercise_4_23_comp h convexOn_exp (Real.exp_strictMono.monotone.monotoneOn _) (mapsTo_univ _ _)
abbrev ExponentialOfConvexFunction := @exercise_4_23_exp

theorem exercise_4_23_slopes (h : ConvexOn ℝ (Ioo a b) f)
    {s t u : ℝ} (ha : a < s) (hst : s < t) (htu : t < u) (hb : u < b) :
    (f t - f s)/(t-s) ≤ (f u - f s)/(u-s) ∧
    (f u - f s)/(u-s) ≤ (f u - f t)/(u-t) := by
  have hp := sub_pos.mpr hst
  have hq := sub_pos.mpr htu
  have hr := sub_pos.mpr (hst.trans htu)
  have k := h.slope_mono_adjacent ⟨ha, hst.trans (htu.trans hb)⟩
    ⟨ha.trans (hst.trans htu), hb⟩ hst htu
  rw [div_le_div_iff₀ hp hq] at k
  rw [div_le_div_iff₀ hp hr, div_le_div_iff₀ hr hq]
  constructor <;> linarith
abbrev OrderedSecantSlopes := @exercise_4_23_slopes

theorem exercise_4_24 (h : ContinuousOn f (Ioo a b))
    (hm : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f ((x+y)/2) ≤ (f x+f y)/2) :
    ConvexOn ℝ (Ioo a b) f := by
  apply exercise_4_23.mpr
  intro x hx y hy t ht
  let p := fun r : ℝ => r*x+(1-r)*y
  let g := fun r : ℝ => f (p r) - (r*f x+(1-r)*f y)
  have hp : MapsTo p (Icc 0 1) (Ioo a b) := by
    intro r hr
    exact (convex_Ioo a b : Convex ℝ (Ioo a b)) hx hy hr.1 (sub_nonneg.mpr hr.2) (by ring)
  have hg : ContinuousOn g (Icc 0 1) := by
    have hc : Continuous p := by unfold p; fun_prop
    exact (h.comp hc.continuousOn hp).sub (by fun_prop)
  obtain ⟨m, hmem, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
  have hnonpos : g m ≤ 0 := by
    obtain ⟨l,r⟩ := hmem
    rcases le_total m (1/2) with hle | hge
    · have k : 2*m ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have H := hm (p (2*m)) (hp k) y hy
      rw [show (p (2*m)+y)/2 = p m by unfold p; ring] at H
      have M : g (2*m) ≤ g m := hmax k
      unfold g at M ⊢
      linarith
    have k : 2*m-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have H := hm (p (2*m-1)) (hp k) x hx
    rw [show (p (2*m-1)+x)/2 = p m by unfold p; ring] at H
    have M : g (2*m-1) ≤ g m := hmax k
    unfold g at M ⊢
    linarith
  exact sub_nonpos.mp ((show g t ≤ g m from hmax (Ioo_subset_Icc_self ht)).trans hnonpos)
abbrev ContinuousMidpointConvex := @exercise_4_24

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
