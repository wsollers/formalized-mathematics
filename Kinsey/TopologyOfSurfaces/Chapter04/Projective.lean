import Kinsey.TopologyOfSurfaces.Chapter04.Bands
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Function Set Topology Metric
noncomputable section

private abbrev D := Chapter01.Disc

def crosscap (z : D) : ℂ × ℂ := (z.val^2, ((1-‖z.val‖ : ℝ) : ℂ) * z.val)
abbrev ProjectivePlane := ↥(range crosscap)
def project : D → ProjectivePlane := rangeFactorization crosscap

lemma project_cont : Continuous project := by
  apply Continuous.rangeFactorization
  unfold crosscap
  fun_prop

theorem figure_4_29 :
    (∀ z w : D, project z = project w ↔
      z = w ∨ (‖z.val‖ = 1 ∧ z.val = -w.val)) ∧
    Nonempty (Quotient (Setoid.ker project) ≃ₜ ProjectivePlane) := by
  refine ⟨fun z w => ?_,⟨compactModel project_cont rangeFactorization_surjective⟩⟩
  rw [Subtype.ext_iff]
  change crosscap z = crosscap w ↔ _
  constructor
  · intro h
    have sq : z.val^2 = w.val^2 := congrArg Prod.fst h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact Or.inl (Subtype.ext e)
    by_cases he : ‖z.val‖ = 1
    · exact Or.inr ⟨he,e⟩
    have h₂ : ((1-‖z.val‖ : ℝ) : ℂ)*z.val =
        ((1-‖w.val‖ : ℝ) : ℂ)*w.val := congrArg Prod.snd h
    rw [← show ‖z.val‖ = ‖w.val‖ by rw [e,norm_neg]] at h₂
    exact Or.inl (Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr he.symm)) h₂))
  · rintro (rfl | ⟨h,e⟩)
    · rfl
    · rw [e,norm_neg] at h
      simp [crosscap,e,h]
abbrev ProjectiveDiscQuotient := figure_4_29

def polar (p : Cylinder) : D :=
  ⟨(p.2.val : ℂ)*p.1,by
    simpa [mem_closedBall,norm_mul,Circle.norm_coe,Complex.norm_real,
      Real.norm_of_nonneg p.2.property.1] using p.2.property.2⟩

lemma polar_cont : Continuous polar := by unfold polar; fun_prop

lemma polar_norm (p : Cylinder) : ‖(polar p).val‖ = p.2.val := by
  simp [polar,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_of_nonneg p.2.property.1]

lemma polar_surj : Surjective polar := by
  intro z
  have hz : ‖z.val‖ ≤ 1 := by simpa [mem_closedBall] using z.property
  refine ⟨(Circle.exp z.val.arg,⟨‖z.val‖,norm_nonneg _,hz⟩),Subtype.ext ?_⟩
  exact Complex.norm_mul_exp_arg_mul_I z.val

def radial (p : Cylinder) := project (polar p)

lemma radial_fibers (p q : Cylinder) :
    radial p = radial q ↔ band p = band q ∨ (p.2 = 0 ∧ q.2 = 0) := by
  rw [radial,radial,figure_4_29.1,band_eq]
  constructor
  · intro h
    have ht : p.2 = q.2 := by
      apply Subtype.ext
      rw [← polar_norm p,← polar_norm q]
      rcases h with e | ⟨_,e⟩
      · rw [e]
      · rw [e,norm_neg]
    by_cases hz : p.2 = 0
    · exact Or.inr ⟨hz,ht.symm.trans hz⟩
    have hn : (p.2.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (fun he => hz (Subtype.ext he))
    refine Or.inl ⟨ht,?_⟩
    rcases h with he | ⟨hr,he⟩
    · have e := congrArg Subtype.val he
      simp only [polar,← ht] at e
      exact Or.inl (Circle.coe_injective (mul_left_cancel₀ hn e))
    · rw [polar_norm] at hr
      simp only [polar,← ht] at he
      rw [← mul_neg] at he
      exact Or.inr ⟨Subtype.ext hr,Circle.coe_injective (mul_left_cancel₀ hn he)⟩
  · rintro (⟨ht,he | ⟨h₁,he⟩⟩ | ⟨hp,hq⟩)
    · exact Or.inl (congrArg polar (Prod.ext he ht))
    · exact Or.inr ⟨by rw [polar_norm,h₁]; rfl,by simp [polar,← ht,h₁,he]⟩
    · exact Or.inl (Subtype.ext (by simp [polar,hp,hq]))

lemma descendBand (g : Cylinder → ProjectivePlane) (hc : Continuous g)
    (hf : ∀ p q, band p = band q → g p = g q) :
    ∃ F : MobiusBand → ProjectivePlane, Continuous F ∧ ∀ p, F (band p) = g p := by
  let F := g ∘ surjInv band_surj
  have he : F ∘ band = g := funext fun p => hf _ _ (rightInverse_surjInv band_surj _)
  refine ⟨F,?_,congrFun he⟩
  rw [(IsQuotientMap.of_surjective_continuous band_surj band_cont).continuous_iff,he]
  exact hc

lemma on_rim (p : Cylinder) : band p ∈ range freeEdge ↔ p.2 = 0 := by
  constructor
  · rintro ⟨z,h⟩
    exact ((band_eq (z,0) p).mp h).1.symm
  · intro h
    exact ⟨p.1,congrArg band (Prod.ext rfl h.symm)⟩

theorem exercise_4_8 : ∃ F : MobiusBand → ProjectivePlane, IsQuotientMap F ∧
    (∀ x y, F x = F y ↔ x = y ∨ (x ∈ range freeEdge ∧ y ∈ range freeEdge)) ∧
    Nonempty (Quotient (Setoid.ker F) ≃ₜ ProjectivePlane) := by
  obtain ⟨F,hF,e⟩ := descendBand radial (project_cont.comp polar_cont)
    (fun p q h => (radial_fibers p q).mpr (Or.inl h))
  have hq : IsQuotientMap F := by
    haveI : CompactSpace MobiusBand := band_surj.compactSpace band_cont
    refine IsQuotientMap.of_surjective_continuous ?_ hF
    intro x
    obtain ⟨z,rfl⟩ := (show Surjective project from rangeFactorization_surjective) x
    obtain ⟨p,rfl⟩ := polar_surj z
    exact ⟨band p,e p⟩
  refine ⟨F,hq,fun x y => ?_,⟨quotientModel hq⟩⟩
  obtain ⟨p,rfl⟩ := band_surj x
  obtain ⟨q,rfl⟩ := band_surj y
  rw [e,e,radial_fibers,on_rim,on_rim]
abbrev CollapseBandBoundaryToProjectivePlane := exercise_4_8

def outer (p : Cylinder) : Cylinder :=
  (p.1,⟨(1+p.2.val)/2,by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)

lemma outer_fibers (p q : Cylinder) : radial (outer p) = radial (outer q) ↔ band p = band q := by
  have hn : (outer p).2 ≠ 0 := fun h => by
    have : (1+p.2.val)/2 = 0 := congrArg Subtype.val h
    linarith [p.2.property.1]
  have ht : (outer p).2 = (outer q).2 ↔ p.2 = q.2 := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change (1+p.2.val)/2 = (1+q.2.val)/2 ↔ _
    constructor <;> intro h <;> linarith
  have h₁ : (outer p).2 = 1 ↔ p.2 = 1 := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change (1+p.2.val)/2 = 1 ↔ p.2.val = 1
    constructor <;> intro h <;> linarith
  rw [radial_fibers,band_eq,band_eq,ht,h₁]
  simp only [hn,false_and,or_false]
  rfl

theorem p077_l08 : ∃ f : MobiusBand → ProjectivePlane,
    IsEmbedding f ∧ ∀ p, f (band p) = radial (outer p) := by
  obtain ⟨f,hf,e⟩ := descendBand (radial ∘ outer)
    ((project_cont.comp polar_cont).comp (by unfold outer; fun_prop))
    (fun p q => (outer_fibers p q).mpr)
  haveI : CompactSpace MobiusBand := band_surj.compactSpace band_cont
  refine ⟨f,(hf.isClosedEmbedding ?_).isEmbedding,e⟩
  intro x y he
  obtain ⟨p,rfl⟩ := band_surj x
  obtain ⟨q,rfl⟩ := band_surj y
  rw [e,e] at he
  exact (outer_fibers _ _).mp he
abbrev OuterProjectiveAnnulusIsBand := p077_l08

theorem p077_l08_nonorientable : ContainsMobiusBand ProjectivePlane :=
  let ⟨f,hf,_⟩ := p077_l08
  ⟨f,hf⟩
abbrev ProjectivePlaneNonorientable := p077_l08_nonorientable

end
end Kinsey.TopologyOfSurfaces.Chapter04
