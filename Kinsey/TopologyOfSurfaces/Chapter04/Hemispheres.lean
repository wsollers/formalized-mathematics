import Kinsey.TopologyOfSurfaces.Chapter04.Capping

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Function Metric Complex Topology
noncomputable section

private abbrev S := Chapter01.Globe
private abbrev D := Chapter01.Disc

def equatorial (x : S) : D := ⟨x.val.1,by
  have h : normSq x.val.1 + x.val.2 ^ 2 = 1 := x.property
  rw [normSq_eq_norm_sq] at h
  rw [mem_closedBall,dist_zero_right]
  nlinarith [sq_nonneg x.val.2]⟩

def north (z : D) : S :=
  ⟨(z.val,shrink z),by
    change normSq z.val + shrink z ^ 2 = 1
    rw [sq,shrink_sq]
    ring⟩

lemma north_cont : Continuous north :=
  (continuous_subtype_val.prodMk (continuous_const.sub
    (continuous_normSq.comp continuous_subtype_val)).sqrt).subtype_mk _

lemma shrink_eq_abs (x : S) : shrink (equatorial x) = |x.val.2| := by
  have h : normSq x.val.1 + x.val.2 ^ 2 = 1 := x.property
  change Real.sqrt (1 - normSq x.val.1) = _
  rw [show 1 - normSq x.val.1 = x.val.2 ^ 2 by linarith,Real.sqrt_sq_eq_abs]

lemma north_core : north '' {z | ‖z.val‖ < 1} = {x | 0 < x.val.2} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change ‖z.val‖ < 1 at hz
    change 0 < Real.sqrt (1 - normSq z.val)
    rw [Real.sqrt_pos,normSq_eq_norm_sq]
    nlinarith [norm_nonneg z.val]
  · intro hx
    change 0 < x.val.2 at hx
    refine ⟨equatorial x,?_,Subtype.ext (Prod.ext rfl ((shrink_eq_abs x).trans
      (abs_of_pos hx)))⟩
    have h : normSq x.val.1 + x.val.2 ^ 2 = 1 := x.property
    rw [normSq_eq_norm_sq] at h
    change ‖x.val.1‖ < 1
    nlinarith [sq_pos_of_pos hx]

def upperPatch : Patch S where
  map := north
  embedding := (north_cont.isClosedEmbedding
    (show LeftInverse equatorial north from fun _ => rfl).injective).isEmbedding
  openCore := by rw [north_core]; exact isOpen_lt continuous_const (by fun_prop)

def south (z : D) : upperPatch.rest :=
  ⟨⟨(z.val,-shrink z),by
    change normSq z.val + (-shrink z)^2 = 1
    rw [neg_sq,sq,shrink_sq]
    ring⟩,by
    change _ ∉ north '' {z | ‖z.val‖ < 1}
    rw [north_core]
    change ¬ 0 < -Real.sqrt _
    exact not_lt.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))⟩

def lowerChart : D ≃ₜ upperPatch.rest where
  toFun := south
  invFun x := equatorial x.val
  left_inv _ := rfl
  right_inv x := by
    have hx := x.property
    change x.val ∉ north '' {z | ‖z.val‖ < 1} at hx
    rw [north_core] at hx
    change ¬ 0 < x.val.val.2 at hx
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change -shrink (equatorial x.val) = x.val.val.2
    rw [shrink_eq_abs,abs_of_nonpos (not_lt.mp hx),neg_neg]
  continuous_toFun := by
    unfold south
    exact ((continuous_subtype_val.prodMk (continuous_const.sub
      (continuous_normSq.comp continuous_subtype_val)).sqrt.neg).subtype_mk _).subtype_mk _
  continuous_invFun := by unfold equatorial; fun_prop

lemma lower_rim (z : Circle) : lowerChart (Chapter01.rim z) = upperPatch.edge z := by
  apply Subtype.ext
  apply Subtype.ext
  change ((z : ℂ),-shrink (Chapter01.rim z)) = ((z : ℂ),shrink (Chapter01.rim z))
  simp [shrink,Chapter01.rim]

theorem p077_l09 :
    Nonempty (upperPatch.rest ≃ₜ D) ∧
      ∀ z, lowerChart.symm (upperPatch.edge z) = Chapter01.rim z :=
  ⟨⟨lowerChart.symm⟩,fun z => by rw [← lower_rim,Homeomorph.symm_apply_apply]⟩
abbrev HemisphereAndItsSeam := p077_l09

theorem exercise_4_5 :
    Nonempty (Glue upperPatch.edge freeEdge ≃ₜ ProjectivePlane) := by
  obtain ⟨f,hf,e⟩ := p077_l08
  haveI : CompactSpace MobiusBand := band_surj.compactSpace band_cont
  haveI : CompactSpace upperPatch.rest := lowerChart.surjective.compactSpace lowerChart.continuous
  let g := filling ∘ lowerChart.symm
  have surj : Surjective (Sum.elim g f) := by
    intro y
    obtain ⟨z | x,h⟩ := cap_cover e y
    · refine ⟨.inl (lowerChart z),?_⟩
      change filling (lowerChart.symm (lowerChart z)) = y
      rw [Homeomorph.symm_apply_apply]
      exact h
    · exact ⟨.inr x,h⟩
  refine glueModel _ _ g f (fill_inj.comp lowerChart.symm.injective) hf.injective
    (IsQuotientMap.of_surjective_continuous surj
      ((fill_cont.comp lowerChart.symm.continuous).sumElim hf.continuous)) ?_
  intro x y
  rw [show g x = filling (lowerChart.symm x) from rfl,fill_seam e]
  simp only [← p077_l09.2,lowerChart.symm.injective.eq_iff]
abbrev AttachCrosscapToClosedHemisphere := exercise_4_5

theorem exercise_4_7_cap {X : Type*} [TopologicalSpace X] (h : Surface X) (p : Patch X) :
    Nonempty (Glue p.edge upperPatch.edge ≃ₜ X) :=
  restore_cap h p upperPatch.edge lowerChart.symm p077_l09.2
abbrev CappingRestoresOriginal := @exercise_4_7_cap

end
end Kinsey.TopologyOfSurfaces.Chapter04
