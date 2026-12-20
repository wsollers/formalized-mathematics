import Trench.IntroductionToRealAnalysis.Chapter07.Layers

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Filter
open scoped Topology Classical

variable {ι : Type} [Fintype ι] {a b : X ι} {f : X ι → ℝ}

-- At a continuity point of the height over an interior base point, the
-- vertical section of the boundary has at most two points. Use the closed
-- boundary itself for Fubini; the height need not be Borel measurable.
theorem exercise_7_1_4 (r : Riemann (Icc a b) f) (p : ∀ x ∈ Icc a b, 0 ≤ f x) :
    let S := column (Icc a b) (fun _ => 0) f
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = RInt (Icc a b) f := by
  intro S
  have c : Continuous (base (ι := ι)) := by unfold base; fun_prop
  have d : Continuous (height (ι := ι)) := continuous_apply _
  obtain ⟨M,_,m⟩ := r.2.1
  have k : S ⊆ crossBox (Icc a b) (segmentBox 0 M) := fun z hz =>
    ⟨hz.1,segmentMem.mpr ⟨hz.2.1,hz.2.2.trans ((le_abs_self _).trans (m _ hz.1))⟩⟩
  rw [segmentBox,boxCross] at k
  let e := axes ι (Fin 1)
  have w : MeasurePreserving e := volume_measurePreserving_sumPiEquivProdPi _
  have J : Jordan S := by
    apply fromBoundary (isCompact_Icc.isBounded.subset k)
    have t : volume (e '' frontier S) = 0 := by
      rw [Measure.volume_eq_prod]
      apply Measure.measure_prod_null_of_ae_null
        ((e.measurableSet_image).mpr isClosed_frontier.measurableSet)
      filter_upwards [localized r (boxNull a b),avoids (boxNull a b)] with x hx bx
      refine measure_mono_null ?_ (measure_union_null
        (Measure.pi_hyperplane (fun _ : Fin 1 => volume) 0 0)
        (Measure.pi_hyperplane (fun _ : Fin 1 => volume) 0 (f x)))
      intro y hy
      have h : Sum.elim x y ∈ frontier S := by
        obtain ⟨w,hw,eq⟩ := (show (x,y) ∈ e '' frontier S from hy)
        have t : Sum.elim x y = w := e.injective (by rw [eq]; rfl)
        rwa [t]
      let z := Sum.elim x y
      have v : base z ∈ Icc a b :=
        closure_minimal (show S ⊆ base ⁻¹' Icc a b from fun _ q => q.1)
          (isClosed_Icc.preimage c) h.1
      have n : Icc a b ∈ 𝓝 (base z) := mem_interior_iff_mem_nhds.mp
        (by rw [← self_sdiff_frontier]; exact ⟨v,bx⟩)
      have u : ContinuousAt (f ∘ base) z := (hx v).comp (x := z) c.continuousAt
      change height z = 0 ∨ height z = f (base z)
      by_contra! l
      have low : 0 < height z := lt_of_le_of_ne
        (closure_minimal (show S ⊆ {t | 0 ≤ height t} from fun _ q => q.2.1)
          (isClosed_le continuous_const d) h.1) l.1.symm
      rcases l.2.lt_or_gt with i|i
      · apply h.2
        rw [mem_interior_iff_mem_nhds]
        filter_upwards [c.continuousAt n,d.continuousAt (lt_mem_nhds low),
          d.continuousAt.eventually_lt u i] with t ht e₁ e₂ using ⟨ht,le_of_lt e₁,e₂.le⟩
      obtain ⟨t,ht,j⟩ := mem_closure_iff_nhds.mp h.1 _ (u.eventually_lt d.continuousAt i)
      exact (not_lt_of_ge j.2.2) ht
    rw [← w.map_eq,MeasurableEquiv.map_apply,e.preimage_image] at t
    exact t
  have v (x) (hx : x ∈ Icc a b) :
      Jordan (fiber S x) ∧ Lebl.BasicAnalysis2.Chapter10.Content (fiber S x) = f x := by
    have E : fiber S x = segmentBox 0 (f x) := by
      ext y; rw [segmentMem]; exact and_iff_right hx
    rw [E]
    simpa only [sub_zero,one_mul] using! lineValue (constant (p x hx) 1)
  have t := theorem_7_2_6 (f := fun _ => 1) J (fun _ h => h.1)
    (fun x hx => (v x hx).1)
  exact ⟨J,t.2.symm.trans (p096_l60 r (fun x hx => (v x hx).2)).2⟩

abbrev IntegralAsSolidContent := @exercise_7_1_4 -- 470:25-29
end Trench.IntroductionToRealAnalysis.Chapter07
