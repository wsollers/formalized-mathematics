import Wilansky.TopologyForAnalysis.Chapter08.Boundedness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter Chapter04
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def productMap : X × Y → Beta X × Beta Y := Prod.map eta eta

theorem problem_8_5_104 : ¬ CStarEmbedded (productMap (X := ℕ) (Y := ℕ)) := by
  classical
  let f : C(ℕ × ℕ,ℝ) := ⟨fun p => if p.1 = p.2 then 1 else 0,continuous_of_discreteTopology⟩
  intro bounded
  obtain ⟨F,agrees⟩ := bounded f ⟨⟨1,by
    rintro _ ⟨p,rfl⟩; change (if p.1 = p.2 then (1 : ℝ) else 0) ≤ 1; split <;> norm_num⟩,
    ⟨0,by rintro _ ⟨p,rfl⟩; change (0 : ℝ) ≤ if p.1 = p.2 then 1 else 0; split <;> norm_num⟩⟩
  obtain ⟨z,outside⟩ := betaNatOutside
  have traces (N : Set ℝ) (near : N ∈ 𝓝 (F (z,z))) : (1 : ℝ) ∈ N ∧ (0 : ℝ) ∈ N := by
    obtain ⟨m,n,different,same,other⟩ := problem_8_3_122 outside
      (V := F ⁻¹' N) (F.continuous.continuousAt near)
    have hit (i j : ℕ) : F (eta i,eta j) = (if i = j then 1 else 0) := congrFun agrees (i,j)
    exact ⟨by simpa only [mem_preimage,hit,if_pos rfl] using same,
      by simpa only [mem_preimage,hit,if_neg different] using other⟩
  by_cases zero : F (z,z) = 0
  · exact (traces _ (isOpen_compl_singleton.mem_nhds
      (show F (z,z) ∉ ({1} : Set ℝ) by simp [zero]))).1 rfl
  · exact (traces _ (isOpen_compl_singleton.mem_nhds zero)).2 rfl
abbrev DiagonalObstructsBoundedExtension := problem_8_5_104

variable [T35Space X] [T35Space Y]
theorem productCompactification : HausdorffCompactification (productMap (X := X) (Y := Y)) :=
  ⟨⟨inferInstance,etaEmbedding.prodMap etaEmbedding,etaDense.prodMap etaDense⟩,inferInstance⟩

theorem problem_8_5_105_a : Dominates eta (productMap (X := X) (Y := Y)) :=
  theorem_8_4_2_b productCompactification
abbrev BetaOfProductDominatesProductOfBetas := @problem_8_5_105_a

theorem problem_8_5_106 : EquivalentOver eta (productMap (X := X) (Y := Y)) ↔
    CStarEmbedded (productMap (X := X) (Y := Y)) := by
  constructor
  · rintro ⟨h,commutes⟩ f bounded
    obtain ⟨F,agrees⟩ := problem_8_3_1 f bounded
    refine ⟨⟨F ∘ h.symm,F.continuous.comp h.symm.continuous⟩,funext fun p => ?_⟩
    exact (congrArg F ((congrArg h.symm (congrFun commutes p).symm).trans
      (h.symm_apply_apply _))).trans (congrFun agrees p)
  · intro bounded
    obtain ⟨h,commutes⟩ := theorem_8_5_2 productCompactification bounded
    exact ⟨h.symm,funext fun x => (congrArg h.symm (congrFun commutes x).symm).trans
      (h.symm_apply_apply _)⟩
abbrev ProductBetaCriterion := @problem_8_5_106

theorem problem_8_5_105_b : ¬ EquivalentOver eta (productMap (X := ℕ) (Y := ℕ)) :=
  fun equivalent => problem_8_5_104 (problem_8_5_106.mp equivalent)
abbrev NaturalSquareCompactificationsInequivalent := problem_8_5_105_b

theorem p183_l22 (h : X ≃ₜ Y) : Nonempty (Beta X ≃ₜ Beta Y) := by
  let f : C(X,Beta Y) := ⟨eta ∘ h,etaContinuous.comp h.continuous⟩
  let g : C(Y,Beta X) := ⟨eta ∘ h.symm,etaContinuous.comp h.symm.continuous⟩
  have dense : DenseRange f := by
    change Dense (range (eta ∘ h))
    rw [range_comp,h.surjective.range_eq,image_univ]; exact etaDense
  obtain ⟨change,_⟩ := equivalentFromDense (etaDense (X := X)) dense
    (extendCompact f) (extendCompact g) (funext (extendCompact_eta _))
    (funext fun x => (extendCompact_eta g (h x)).trans (congrArg eta (h.symm_apply_apply _)))
  exact ⟨change⟩
abbrev BetaPreservesHomeomorphism := @p183_l22

theorem p183_l28 (h : ↥(Upsilon X) ≃ₜ ↥(Upsilon Y)) : Nonempty (Beta X ≃ₜ Beta Y) := by
  obtain ⟨first,_⟩ := (example_8_5_3 (p180_l43 (X := X))).2.2
  obtain ⟨last,_⟩ := (example_8_5_3 (p180_l43 (X := Y))).2.2
  obtain ⟨middle⟩ := p183_l22 h
  exact ⟨(first.trans middle).trans last.symm⟩
abbrev RealcompactificationDeterminesBeta := @p183_l28

theorem p183_l32 (failure : ¬ Realcompact X) :
    Nonempty (↥(Upsilon X) ≃ₜ ↥(Upsilon (↥(Upsilon X)))) ∧
    ¬ Nonempty (X ≃ₜ ↥(Upsilon X)) := by
  have real := theorem_8_6_1 (X := X)
  have onto : Function.Surjective (upsilonMap (X := ↥(Upsilon X))) := by
    intro z
    obtain ⟨y,hit⟩ := (show Upsilon (↥(Upsilon X)) ⊆ range eta from
      (show Upsilon (↥(Upsilon X)) = range eta from real).le) z.property
    exact ⟨y,Subtype.ext hit⟩
  refine ⟨⟨(isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨upsilonEmbedding,onto⟩).homeomorph upsilonMap⟩,?_⟩
  rintro ⟨h⟩
  exact failure (lemma_8_6_3 real ⟨h,h.continuous⟩ ⟨h.symm,h.symm.continuous⟩ h.symm_apply_apply)
abbrev RealcompactificationDoesNotClassifyAllSpaces := @p183_l32

end Wilansky.TopologyForAnalysis.Chapter08
