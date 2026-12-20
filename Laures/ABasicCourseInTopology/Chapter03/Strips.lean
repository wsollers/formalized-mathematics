import Laures.ABasicCourseInTopology.Chapter03.Connectivity
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Metric Filter Topology
open scoped Classical

def p051_l32 : Set (ℝ × ℝ) :=
  {p | if Irrational p.1 then p.2 < 0 else 0 ≤ p.2}
abbrev SplitRays := p051_l32

private def anchor (x : ℝ) : SplitRays :=
  ⟨(x,if Irrational x then -1 else 0),by
    by_cases h : Irrational x <;> simp [SplitRays,p051_l32,h]⟩

theorem p051_l34 (f : SplitRays → Bool) (hf : Continuous f) (p : SplitRays) :
    f p = f (anchor p.val.1) := by
  let x := p.val.1
  let J := {y : ℝ | (x,y) ∈ SplitRays}
  have hJ : IsPreconnected J := by
    by_cases h : Irrational x
    · have e : J = Iio 0 := by ext; simp [J,SplitRays,p051_l32,h]
      exact e.symm ▸ isPreconnected_Iio
    · have e : J = Ici 0 := by ext; simp [J,SplitRays,p051_l32,h]
      exact e.symm ▸ isPreconnected_Ici
  haveI := Subtype.preconnectedSpace hJ
  let g : J → SplitRays := fun y => ⟨(x,y.val),y.property⟩
  have hg : Continuous g := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  exact p051_l09 (f ∘ g) (hf.comp hg) ⟨p.val.2,p.property⟩
    ⟨(anchor x).val.2,(anchor x).property⟩
abbrev ConstantOnVerticalRays := p051_l34

private theorem nearIrrationals (f : SplitRays → Bool) (hf : Continuous f) (x : ℝ) :
    ∃ ε > 0, ∀ y, dist y x < ε → Irrational y → f (anchor y) = f (anchor x) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp
    (((isOpen_discrete {f (anchor x)}).preimage hf).mem_nhds (x := anchor x) rfl)
  refine ⟨ε,hε,fun y hy hi => ?_⟩
  let t := if Irrational x then (-1 : ℝ) else -(ε / 2)
  let p : SplitRays := ⟨(y,t),by
    simp only [SplitRays,p051_l32,mem_setOf_eq,if_pos hi,t]
    split <;> linarith⟩
  have hd : dist t (anchor x).val.2 < ε := by
    by_cases h : Irrational x
    · simpa [t,anchor,h] using hε
    · simp [t,anchor,h,Real.dist_eq,abs_of_pos hε,abs_of_pos (half_pos hε)]
      <;> linarith
  exact (p051_l34 f hf p).symm.trans (hsub (show p ∈ ball (anchor x) ε from max_lt hy hd))

theorem figure_3_1 (f : SplitRays → Bool) (hf : Continuous f) (x : ℝ) :
    ∃ ε > 0, ∀ p : SplitRays, dist p.val.1 x < ε → f p = f (anchor x) := by
  obtain ⟨ε,hε,hx⟩ := nearIrrationals f hf x
  refine ⟨ε,hε,fun p hp => ?_⟩
  obtain ⟨δ,hδ,hy⟩ := nearIrrationals f hf p.val.1
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp (dense_irrational p.val.1)
    (min δ (ε - dist p.val.1 x)) (lt_min hδ (sub_pos.mpr hp))
  rw [dist_comm] at hd
  obtain ⟨hzy,hzx⟩ := lt_min_iff.mp hd
  exact (p051_l34 f hf p).trans ((hy z hzy hz).symm.trans
    (hx z (by linarith [dist_triangle z p.val.1 x]) hz))
abbrev LocallyConstantStrips := figure_3_1

theorem example_3_1_4 : IsConnected SplitRays := by
  refine ⟨⟨_,(anchor 0).property⟩, isPreconnected_iff_preconnectedSpace.mpr ?_⟩
  apply preconnectedSpace_of_forall_constant
  intro f hf p q
  have h : IsLocallyConstant (f ∘ anchor) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨ε,hε,hs⟩ := figure_3_1 f hf x
    exact Filter.mem_of_superset (ball_mem_nhds x hε) (fun y hy => hs (anchor y) hy)
  exact (p051_l34 f hf p).trans ((p051_l09 _ h.continuous p.val.1 q.val.1).trans
    (p051_l34 f hf q).symm)
abbrev SplitRaysConnected := example_3_1_4

end Laures.ABasicCourseInTopology.Chapter03
