import Laures.ABasicCourseInTopology.Chapter03.Components
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Metric Real

def positiveGraph : Set (ℝ × ℝ) := (fun x : ℝ => (x,sin x⁻¹)) '' Ioi 0
def p054_l32 : Set (ℝ × ℝ) := ({0} ×ˢ univ) ∪ positiveGraph
abbrev SineSpace := p054_l32

theorem figure_3_3 (a ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ Ioo 0 ε, (x,sin a) ∈ positiveGraph := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((ε⁻¹ - a) / (2 * π))
  have ht : ε⁻¹ < a + n * (2 * π) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn]
  have hp := (inv_pos.mpr hε).trans ht
  refine ⟨_,⟨inv_pos.mpr hp,(inv_lt_comm₀ hp hε).mpr ht⟩,_,inv_pos.mpr hp,?_⟩
  simp [sin_add_nat_mul_two_pi]
abbrev RecurringSineHeights := figure_3_3

private theorem zeroPoint (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ Ioo 0 ε, (x, (0 : ℝ)) ∈ positiveGraph := by
  simpa using figure_3_3 0 ε hε

theorem p054_l33_connected : IsConnected SineSpace := by
  have hg : IsConnected positiveGraph :=
    isConnected_Ioi.image _ (continuousOn_id.prodMk
      (Real.continuous_sin.comp_continuousOn'
        (continuousOn_id.inv₀ (fun _ hx => ne_of_gt (mem_Ioi.mp hx)))))
  have h0 : ((0,0) : ℝ × ℝ) ∈ closure positiveGraph := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x,⟨hx,hx'⟩,h⟩ := zeroPoint ε hε
    exact ⟨_,h,by simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hx,max_lt_iff,hε] using hx'⟩
  have h' := hg.subset_closure (subset_union_left (t := {(0,0)}))
    (union_subset subset_closure (singleton_subset_iff.mpr h0))
  have h := IsConnected.union (s := ({0} ×ˢ (univ : Set ℝ)))
    ⟨(0,0),⟨rfl,trivial⟩,Or.inr rfl⟩ (isConnected_singleton.prod isConnected_univ) h'
  have e : SineSpace = ({0} ×ˢ univ) ∪ (positiveGraph ∪ {(0,0)}) := by
    unfold SineSpace p054_l32
    have hsub : ({(0,0)} : Set (ℝ × ℝ)) ⊆ ({0} ×ˢ univ) :=
      singleton_subset_iff.mpr ⟨rfl,trivial⟩
    exact Set.Subset.antisymm (union_subset_union_right _ subset_union_left)
      (union_subset subset_union_left (union_subset subset_union_right (hsub.trans subset_union_left)))
  exact e.symm ▸ h
abbrev ConnectedSineSpace := p054_l33_connected

theorem p054_l33_local : ¬ LocallyConnectedSpace SineSpace := by
  intro hl
  let o : SineSpace := ⟨(0,0),Or.inl ⟨rfl,trivial⟩⟩
  let U : Set SineSpace := {p | p.val.2 < 1}
  have hU : IsOpen U := isOpen_lt continuous_subtype_val.snd continuous_const
  obtain ⟨V,hV,hc,hs⟩ := p054_l29.mp hl o U (hU.mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨x,⟨hx,hx'⟩,hg⟩ := zeroPoint ε hε
  let p : SineSpace := ⟨(x,0),Or.inr hg⟩
  have hp : p ∈ V := he (show dist (x,(0 : ℝ)) (0,0) < ε by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hx,max_lt_iff,hε] using hx')
  have hproj := hc.2.image (fun q : SineSpace => q.val.1) continuous_subtype_val.fst.continuousOn
  obtain ⟨z,⟨hz,hzx⟩,hzg⟩ := figure_3_3 (π / 2) x hx
  obtain ⟨q,hq,hqz⟩ := hproj.Icc_subset ⟨o,mem_of_mem_nhds hV,rfl⟩ ⟨p,hp,rfl⟩
    (show z ∈ Icc 0 x from ⟨hz.le,hzx.le⟩)
  obtain ⟨w,_,hw⟩ := hzg
  have heq : sin z⁻¹ = 1 := by
    obtain rfl : w = z := congrArg Prod.fst hw
    exact (congrArg Prod.snd hw).trans sin_pi_div_two
  have hlt : q.val.2 < 1 := hs hq
  change q.val.1 = z at hqz
  rcases q.property with ha|⟨u,_,hu⟩
  · exact hz.ne (ha.1.symm.trans hqz)
  · have huz : u = z := (congrArg Prod.fst hu).trans hqz
    rw [← hu,huz] at hlt
    exact (lt_irrefl (1 : ℝ)) (heq ▸ (show sin z⁻¹ < 1 from hlt))
abbrev SineSpaceNotLocallyConnected := p054_l33_local

end Laures.ABasicCourseInTopology.Chapter03
