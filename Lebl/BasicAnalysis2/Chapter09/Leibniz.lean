import Lebl.BasicAnalysis1.Chapter07.Parameters
import Lebl.BasicAnalysis2.Chapter08.Continuity
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Lebl.BasicAnalysis1 Chapter05 MeasureTheory
open scoped Topology
variable {a b c d y : ℝ} {f g : ℝ → ℝ → ℝ}

def p065_l07 {P : Type*} (a b : ℝ) (F : ℝ → P → ℝ) (y : P) :=
  area (fun x => F x y) a b
abbrev SliceIntegral := @p065_l07 -- 65:7-12 Integrate the first argument, retaining the second.

theorem p065_l13 {P : Type*} [MetricSpace P] {s : Set P} {F : ℝ → P → ℝ}
    (p : a ≤ b) (h : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ s)) :
    ContinuousOn (SliceIntegral a b F) s := by
  rw [continuousOn_iff_continuous_restrict]
  exact Chapter07.trimmedContinuous (F := fun z : ℝ × s => F z.1 z.2.val) p
    (h.comp (f := fun z : ℝ × s => (z.1,z.2.val)) (by fun_prop) fun z hz => ⟨hz.1,z.2.property⟩)
abbrev ContinuousParameterIntegral := @p065_l13 -- 65:13-14 Continuity on a product with a compact integration interval passes to the integral.

theorem p066_l69 (dg : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d,
      HasDerivWithinAt (f x) (g x t) (Icc c d) t)
    (cg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) (hy : y ∈ Icc c d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝[Icc c d \ {y}] y, ∀ x ∈ Icc a b, |(f x z-f x y)/(z-y)-g x y| < ε := by
  obtain ⟨δ,hδ,w⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cg) ε he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds y hδ)] with z hz h
  intro x hx
  have m {u v : ℝ} (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) (i : u < v) :
      ∃ t ∈ Ioo u v, f x v-f x u = g x t*(v-u) := by
    have s := Icc_subset_Icc hu.1 hv.2
    exact Chapter04.theorem_4_2_4 i (fun t ht => ((dg x hx t (s ht)).mono s).continuousWithinAt)
      fun t ht => ((dg x hx t (s (Ioo_subset_Icc_self ht))).mono s).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
  have l (t) (ht : t ∈ Icc c d) (k : |t-y| ≤ |z-y|) : |g x t-g x y| < ε := by
    have j : dist (x,t) (x,y) < δ := by
      simpa [Prod.dist_eq,Real.dist_eq] using k.trans_lt
        (show |z-y| < δ by simpa [Metric.mem_ball,Real.dist_eq] using h)
    simpa [Function.uncurry,Real.dist_eq] using w _ (show (x,t) ∈ Icc a b ×ˢ Icc c d from
      ⟨hx,ht⟩) _ (show (x,y) ∈ Icc a b ×ˢ Icc c d from ⟨hx,hy⟩) j
  rcases lt_or_gt_of_ne (show z ≠ y from hz.2) with i|i
  · obtain ⟨t,ht,e⟩ := m hz.1 hy i
    rw [show (f x z-f x y)/(z-y) = g x t from
      (div_eq_iff (sub_ne_zero.mpr i.ne)).mpr (by linarith)]
    apply l t ⟨hz.1.1.trans ht.1.le,ht.2.le.trans hy.2⟩
    rw [abs_of_neg (sub_neg.mpr ht.2),abs_of_neg (sub_neg.mpr i)]; linarith [ht.1]
  · obtain ⟨t,ht,e⟩ := m hy hz.1 i
    rw [e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr i.ne')]
    apply l t ⟨hy.1.trans ht.1.le,ht.2.le.trans hz.1.2⟩
    rw [abs_of_pos (sub_pos.mpr ht.1),abs_of_pos (sub_pos.mpr i)]; linarith [ht.2]
abbrev UniformSectionSlopes := @p066_l69 -- 66:18-81 A common tolerance works for all sections and hence for every admissible null increment sequence.

theorem p066_l82 (p : a ≤ b) (cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hy : y ∈ Icc c d) {z : ℝ} (hz : z ∈ Icc c d) :
    Has (fun x => (f x z-f x y)/(z-y)) a b
      ((SliceIntegral a b f z-SliceIntegral a b f y)/(z-y)) := by
  have k (u) (hu : u ∈ Icc c d) : RI (fun x => f x u) a b :=
    lemma_5_2_7 p (cf.comp (f := fun x => (x,u)) (by fun_prop) fun _ hx => ⟨hx,hu⟩)
  have l := (k z hz).sub (k y hy)
  simpa only [SliceIntegral,p065_l07,div_eq_inv_mul,l.2] using l.1.scale (z-y)⁻¹
abbrev IntegrateSectionSlope := @p066_l82 -- 66:82-97 The integral of a section slope is the slope of the integral.

theorem theorem_9_1_1 (p : a ≤ b) (cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (dg : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d, HasDerivWithinAt (f x) (g x t) (Icc c d) t)
    (cg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    COne (SliceIntegral a b f) (SliceIntegral a b g) c d := by
  refine ⟨fun y hy => ?_,p065_l13 p cg⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply p202_l118
  intro ε he
  have h : 0 < b-a+1 := by linarith
  filter_upwards [self_mem_nhdsWithin,p066_l69 dg cg hy (div_pos he h)] with z hz w
  have k := p066_l82 p cf hy hz.1
  have v : RI (fun x => g x y) a b :=
    lemma_5_2_7 p (cg.comp (f := fun x => (x,y)) (by fun_prop) fun _ hx => ⟨hx,hy⟩)
  have i := k.1.sub v
  have l := p185_l74 i.1 (fun x hx => (w x hx).le)
  rw [i.2,k.2] at l
  rw [slope_def_field]
  exact l.trans ((mul_le_mul_of_nonneg_left (show b-a ≤ b-a+1 by linarith)
    (div_pos he h).le).trans_eq (div_mul_cancel₀ _ h.ne'))
abbrev LeibnizClosedRectangle := @theorem_9_1_1 -- 65:32-66:118 Continuous data and parameter partial on a closed rectangle give a continuous relative derivative, including endpoints.

theorem p066_l16 (p : a ≤ b) (w : Icc c d ∈ 𝓝 y)
    (cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (dg : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d, HasDerivAt (f x) (g x t) t)
    (cg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    HasDerivAt (SliceIntegral a b f) (SliceIntegral a b g y) y :=
  ((theorem_9_1_1 p cf (fun x hx t ht => (dg x hx t ht).hasDerivWithinAt) cg).1 y
    (mem_of_mem_nhds w)).hasDerivAt w
abbrev LocalLeibniz := @p066_l16 -- 66:10-17 A single closed parameter neighborhood suffices for an ambient derivative.

theorem globalRule (p : a ≤ b) (cf : Continuous (Function.uncurry f))
    (dg : ∀ x t, HasDerivAt (f x) (g x t) t)
    (cg : Continuous (Function.uncurry g)) (y : ℝ) :
    HasDerivAt (SliceIntegral a b f) (SliceIntegral a b g y) y :=
  p066_l16 p (Icc_mem_nhds (show y-1 < y by linarith) (show y < y+1 by linarith))
    cf.continuousOn (fun x _ t _ => dg x t) cg.continuousOn

theorem example_9_1_2 (t : ℝ) :
    HasDerivAt (SliceIntegral 0 1 (fun x y => Real.sin (x^2-y^2)))
      (area (fun x => -2*t*Real.cos (x^2-t^2)) 0 1) t := by
  apply globalRule (g := fun x y => -2*y*Real.cos (x^2-y^2)) zero_le_one
    (by unfold Function.uncurry; fun_prop) _ (by unfold Function.uncurry; fun_prop)
  intro x y
  apply ((hasDerivAt_const y (x^2)).fun_sub ((hasDerivAt_id' y).fun_pow 2)).sin.congr_deriv
  norm_num [Pi.sub_apply,Pi.pow_apply]; ring
abbrev QuadraticSineParameter := example_9_1_2 -- 67:3-14 Differentiate the sine of a difference of squares in its second parameter.

theorem exercise_9_1_5 {n : ℕ} {U : Set (Chapter08.E n)} (hu : IsOpen U)
    {F : ℝ → Chapter08.E n → ℝ} {D : Fin n → ℝ → Chapter08.E n → ℝ}
    (cf : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ U))
    (dg : ∀ i x, x ∈ Icc (0:ℝ) 1 → ∀ y ∈ U, Chapter08.HasPartial (F x) (D i x y) y i)
    (cg : ∀ i, ContinuousOn (Function.uncurry (D i)) (Icc 0 1 ×ˢ U)) :
    ContDiffOn ℝ 1 (SliceIntegral 0 1 F) U ∧ ∀ i y, y ∈ U →
      Chapter08.HasPartial (SliceIntegral 0 1 F) (SliceIntegral 0 1 (D i) y) y i := by
  suffices h : ∀ i y, y ∈ U →
      Chapter08.HasPartial (SliceIntegral 0 1 F) (SliceIntegral 0 1 (D i) y) y i by
    refine ⟨(Chapter08.scalarCriterion hu).2 fun i => ⟨fun y hy => ?_,?_⟩,h⟩
    · rw [Chapter08.part,(h i y hy).lineDeriv]; exact h i y hy
    · exact (p065_l13 zero_le_one (cg i)).congr fun y hy => (h i y hy).lineDeriv
  intro i y hy
  let L : ℝ → Chapter08.E n := fun t => y+t • Chapter08.axis i
  have e : L 0 = y := by simp [L]
  obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp
    ((show Continuous L by unfold L; fun_prop).tendsto 0 (hu.mem_nhds (show L 0 ∈ U by rwa [e])))
  have s : MapsTo L (Icc (-r/2) (r/2)) U := by
    intro t ht; apply m (a := t)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have k : MapsTo (fun z : ℝ × ℝ => (z.1,L z.2)) (Icc 0 1 ×ˢ Icc (-r/2) (r/2))
      (Icc 0 1 ×ˢ U) := fun _ h => ⟨h.1,s h.2⟩
  have d (x) (hx : x ∈ Icc (0:ℝ) 1) (t) (ht : t ∈ Icc (-r/2) (r/2)) :
      HasDerivAt (fun u => F x (L u)) (D i x (L t)) t := by
    have q : HasDerivAt (fun u : ℝ => F x (L t + u • Chapter08.axis i)) (D i x (L t)) 0 :=
      dg i x hx _ (s ht)
    have j := (show HasDerivAt (fun u : ℝ => F x (L t + u • Chapter08.axis i))
      (D i x (L t)) (t-t) by simpa using q).comp (h := fun u => u-t) t ((hasDerivAt_id' t).sub_const t)
    simpa [Function.comp_def,L,sub_smul,add_assoc] using j
  have v := p066_l16 (f := fun x u => F x (L u)) (g := fun x u => D i x (L u))
    zero_le_one (Icc_mem_nhds (show -r/2 < 0 by linarith) (half_pos hr))
    (cf.comp (by unfold L; fun_prop) k) d ((cg i).comp (by unfold L; fun_prop) k)
  change HasDerivAt (fun t => SliceIntegral 0 1 F (L t)) _ 0
  simpa only [SliceIntegral,p065_l07,e] using! v
abbrev CoordinateLeibniz := @exercise_9_1_5 -- 68:34-45 Restrict to short axis segments in the open set and assemble the continuous partials.

end Lebl.BasicAnalysis2.Chapter09
