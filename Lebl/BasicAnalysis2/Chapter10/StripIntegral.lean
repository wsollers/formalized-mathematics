import Lebl.BasicAnalysis2.Chapter10.Regions
import Lebl.BasicAnalysis1.Chapter07.Parameters

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Filter Lebl.BasicAnalysis1 Chapter05
open scoped Topology Matrix Classical

lemma zeroEnds {a b : ℝ} {F : ℝ → ℝ} (p : a < b) (c : ContinuousOn F (Ioo a b))
    (l : Limited (Ioo a b) F) (z : ∀ x ∉ Ioo a b, F x = 0) :
    RI F a b ∧ Integrable F ∧ area F a b = ∫ x, F x := by
  obtain ⟨M,m,w⟩ := l
  have e : (Ioo a b).indicator F = F := by
    ext x; by_cases h : x ∈ Ioo a b
    · exact indicator_of_mem h _
    simp [h,z x h]
  have i : RI F a b := by
    have t := Chapter07.exercise_7_5_18 (F := fun z : ℝ × Ioo (0:ℝ) 1 => F z.1) p
      (c.comp (f := Prod.fst) continuousOn_fst (fun _ h => h.1)) m (fun x h _ => w x h)
    rw [← e]
    convert! t.1 ⟨1/2,by norm_num⟩ using 1
    funext x; by_cases h : x ∈ Ioo a b <;> simp [h]
  have r : IntegrableOn F (Ioo a b) :=
    IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (c.aestronglyMeasurable measurableSet_Ioo) M
      ((ae_restrict_mem measurableSet_Ioo).mono fun x h => by simpa using w x h)
  have v := (integrable_indicator_iff measurableSet_Ioo).mpr r
  rw [e] at v
  refine ⟨i,v,?_⟩
  rw [p185_l60 i ((intervalIntegrable_iff_integrableOn_Ioo_of_le p.le).mpr r),
    intervalIntegral.integral_of_le p.le,integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo,e]

def p126_l19 (a b : ℝ) (f g : ℝ → ℝ) (φ : Plane → ℝ) (x y : ℝ) :=
  (Strip a b f g).indicator φ ![x,y]
abbrev FiberExtension := p126_l19 -- 126:15-25 Set endpoint and exterior values to zero in both variables before taking proper Riemann integrals.

theorem proposition_10_5_8_corrected {a b : ℝ} {f g : ℝ → ℝ} (p : a < b)
    (c : ContinuousOn f (Icc a b)) (e : ContinuousOn g (Icc a b))
    (s : ∀ x ∈ Ioo a b, f x < g x) {φ : Plane → ℝ}
    (l : Limited (Strip a b f g) φ) (v : ContinuousOn φ (Strip a b f g)) :
    let F := FiberExtension a b f g φ
    let H := fun x => area (F x) (f x) (g x)
    OnRegion (Strip a b f g) φ ∧ (∀ x ∈ Ioo a b, RI (F x) (f x) (g x)) ∧
      RI H a b ∧ RegionInt (Strip a b f g) φ = area H a b := by
  intro F H
  let S := Strip a b f g
  have j := exercise_10_5_3_a p.le c e
  have r := proposition_10_5_5 j l v
  obtain ⟨M,m,w⟩ := l
  have val {x y} (h : x ∈ Ioo a b) (k : y ∈ Ioo (f x) (g x)) :
      F x y = φ ![x,y] := indicator_of_mem (show ![x,y] ∈ S from ⟨h,k⟩) _
  have off (x y) (h : ¬(x ∈ Ioo a b ∧ y ∈ Ioo (f x) (g x))) : F x y = 0 :=
    indicator_of_notMem (show ![x,y] ∉ S from h) _
  have fiber (x) (h : x ∈ Ioo a b) :
      RI (F x) (f x) (g x) ∧ Integrable (F x) ∧ H x = ∫ y, F x y := by
    refine zeroEnds (s x h) ?_ ⟨M,m,fun y hy => ?_⟩ (fun y hy => off x y (fun u => hy u.2))
    · exact (v.comp (f := fun y => ![x,y]) (by
        apply continuousOn_pi.mpr; intro i; fin_cases i <;> simp <;> fun_prop)
        (fun y hy => ⟨h,hy⟩)).congr (fun y hy => val h hy)
    rw [val h hy]; exact w _ ⟨h,hy⟩
  have away (x) (hx : x ∉ Ioo a b) : F x = fun _ => 0 :=
    funext fun y => off x y (fun u => hx u.1)
  have eq (x) : H x = ∫ y, F x y := by
    by_cases hx : x ∈ Ioo a b
    · exact (fiber x hx).2.2
    rw [show H x = area (F x) (f x) (g x) from rfl,away x hx]
    rcases le_total (f x) (g x) with h|h
    · rw [(example_5_1_11 h 0).2]; simp
    rw [(p188_l49 (fun _ => 0) (f x) (g x)).1,(example_5_1_11 h 0).2]; simp
  obtain ⟨u,t,k⟩ := enclose (boundedJordan j)
  let B := (Icc (u 1) (t 1)).indicator (fun _ => M)
  have iB : Integrable B :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have bound (x y) : ‖F x y‖ ≤ B y := by
    by_cases h : x ∈ Ioo a b ∧ y ∈ Ioo (f x) (g x)
    · have q : ![x,y] ∈ S := h
      have z : y ∈ Icc (u 1) (t 1) := ⟨(k q).1 1,(k q).2 1⟩
      rw [val h.1 h.2,Real.norm_eq_abs,show B y = M from indicator_of_mem z _]
      exact w _ q
    rw [off x y h,norm_zero]
    exact indicator_nonneg (fun _ _ => m) _
  have cont : ContinuousOn H (Ioo a b) := by
    intro x hx
    simp_rw [show H = fun z => ∫ y, F z y from funext eq]
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards [self_mem_nhdsWithin] with z hz using (fiber z hz).2.1.aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall (bound z)
    · exact iB
    filter_upwards [Measure.ae_ne volume (f x),Measure.ae_ne volume (g x)] with y u v'
    have cf := c.mono Ioo_subset_Icc_self x hx
    have cg := e.mono Ioo_subset_Icc_self x hx
    rcases u.lt_or_gt with h|h
    · apply tendsto_const_nhds.congr'
      filter_upwards [cf.eventually (lt_mem_nhds h)] with z hz
      exact (off x y (fun w => h.not_ge w.2.1.le)).trans
        (off z y (fun w => (show y < f z from hz).not_ge w.2.1.le)).symm
    rcases v'.lt_or_gt with h'|h'
    · have vec : Continuous (fun z : ℝ => (![z,y] : Plane)) := by
        apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
      have localS : ∀ᶠ z in 𝓝[Ioo a b] x, ![z,y] ∈ S := by
        filter_upwards [self_mem_nhdsWithin,cf.eventually (gt_mem_nhds h),
          cg.eventually (lt_mem_nhds h')] with z hz l r using ⟨hz,l,r⟩
      rw [val hx ⟨h,h'⟩]
      apply ((v _ (show ![x,y] ∈ S from ⟨hx,h,h'⟩)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨vec.continuousWithinAt.tendsto,localS⟩)).congr'
      exact localS.mono fun _ a => (indicator_of_mem a φ).symm
    apply tendsto_const_nhds.congr'
    filter_upwards [cg.eventually (gt_mem_nhds h')] with z hz
    exact (off x y (fun w => h'.not_ge w.2.2.le)).trans
      (off z y (fun w => (show g z < y from hz).not_ge w.2.2.le)).symm
  have bh : Limited (Ioo a b) H := by
    refine ⟨|∫ y, B y|,abs_nonneg _,fun x hx => ?_⟩
    rw [eq,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (fiber x hx).2.1.norm iB (bound x)).trans (le_abs_self _))
  obtain ⟨ih,_,h⟩ := zeroEnds p cont bh (fun x hx => by rw [eq,away x hx]; simp)
  refine ⟨r,fun x hx => (fiber x hx).1,ih,?_⟩
  rw [regionBridge j r,← integral_indicator₀ (nullMeasurableSet_of_null_frontier (nullBoundary j)),h]
  have m := volume_preserving_finTwoArrow ℝ
  let G := Function.uncurry F
  have z : G ∘ MeasurableEquiv.finTwoArrow = S.indicator φ := by
    funext x
    change S.indicator φ ![x 0,x 1] = S.indicator φ x
    congr 1; ext i; fin_cases i <;> rfl
  have ig : Integrable G := by
    rw [← m.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding,z]
    obtain ⟨a,b,l,q⟩ := r
    have u := (integrable q).integrable_indicator measurableSet_Icc
    have t : (Icc a b).indicator (S.indicator φ) = S.indicator φ := by
      ext x; by_cases h : x ∈ S
      · simp [h,l h]
      simp [h]
    rwa [t] at u
  rw [← z,show (∫ x, (G ∘ MeasurableEquiv.finTwoArrow) x) = ∫ x, G x from m.integral_comp' G]
  rw [Measure.volume_eq_prod] at ig ⊢
  rw [integral_prod _ ig]
  exact integral_congr_ae (Eventually.of_forall fun x => (eq x).symm)
abbrev BoundedStripFormula := @proposition_10_5_8_corrected -- 126:7-25 Bounded continuity gives both proper integrals. Only the two graph heights are excluded in the dominated continuity argument.
abbrev exercise_10_5_3_b_corrected := @proposition_10_5_8_corrected
abbrev BoundedStripExercise := @exercise_10_5_3_b_corrected -- 127:24-30 With the missing bound, zero filling and integration along the vertical fibers give the region integral.

end Lebl.BasicAnalysis2.Chapter10
