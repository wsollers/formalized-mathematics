import Laures.ABasicCourseInTopology.Chapter03.Urysohn
import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Laures.ABasicCourseInTopology.Chapter03.Connectivity

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Chapter02
variable {a b : ℕ} {A : Set (Rn a)} {B : Set (Rn b)}

theorem p061_l08 (hA : IsClosed A) (f : A → Rn b) (hf : Continuous f) :
    ∃ F : C(Rn a,Rn b), ∀ x : A, F x = f x := by
  haveI : TietzeExtension.{0,0} (Rn b) :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin b => ℝ))
  obtain ⟨F,e⟩ := ContinuousMap.exists_restrict_eq hA (⟨f,hf⟩ : C(A,Rn b))
  exact ⟨F,fun x => DFunLike.congr_fun e x⟩
abbrev VectorExtension := @p061_l08

def p061_l11 (F : C(Rn a,Rn b)) : Rn a × Rn b ≃ₜ Rn a × Rn b where
  toFun p := (p.1,p.2 - F p.1)
  invFun p := (p.1,p.2 + F p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
abbrev VerticalShear := @p061_l11

def p061_l13 (G : C(Rn b,Rn a)) : Rn a × Rn b ≃ₜ Rn a × Rn b where
  toFun p := (p.1 - G p.2,p.2)
  invFun p := (p.1 + G p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
abbrev HorizontalShear := @p061_l13

theorem p061_l14 (e : A ≃ₜ B) (F : C(Rn a,Rn b)) (G : C(Rn b,Rn a))
    (hF : ∀ x : A, F x = (e x).val) (hG : ∀ y : B, G y = (e.symm y).val) :
    let Γ := range (fun x : A => (x.val,(e x).val))
    p061_l11 F '' Γ = A ×ˢ {0} ∧ p061_l13 G '' Γ = {0} ×ˢ B := by
  intro Γ
  have hl (x : A) : p061_l11 F (x.val,(e x).val) = (x.val,0) := by
    change (x.val,(e x).val - F x) = _
    rw [hF,sub_self]
  have hr (x : A) : p061_l13 G (x.val,(e x).val) = (0,(e x).val) := by
    change (x.val - G (e x),(e x).val) = _
    rw [hG,e.symm_apply_apply,sub_self]
  constructor
  · ext ⟨x,y⟩
    constructor
    · rintro ⟨_,⟨z,rfl⟩,he⟩
      rw [← he,hl]
      exact ⟨z.property,rfl⟩
    · rintro ⟨hx,hy⟩
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,(hl ⟨x,hx⟩).trans (Prod.ext rfl (Eq.symm hy))⟩
  · ext ⟨x,y⟩
    constructor
    · rintro ⟨_,⟨z,rfl⟩,he⟩
      rw [← he,hr]
      exact ⟨rfl,(e z).property⟩
    · rintro ⟨hx,hy⟩
      refine ⟨_,⟨e.symm ⟨y,hy⟩,rfl⟩,?_⟩
      rw [hr,e.apply_symm_apply]
      exact Prod.ext (Eq.symm hx) rfl
abbrev GraphToBothAxes := @p061_l14

theorem theorem_3_2_6 (hA : IsClosed A) (hB : IsClosed B) (e : A ≃ₜ B) :
    Nonempty (↥((A ×ˢ {0})ᶜ : Set (Rn a × Rn b)) ≃ₜ ↥(({0} ×ˢ B)ᶜ : Set (Rn a × Rn b))) := by
  obtain ⟨F,hF⟩ := p061_l08 hA (fun x => (e x).val) e.continuous.subtype_val
  obtain ⟨G,hG⟩ := p061_l08 hB (fun y => (e.symm y).val) e.symm.continuous.subtype_val
  obtain ⟨hl,hr⟩ := p061_l14 e F G hF hG
  let H := (p061_l11 F).symm.trans (p061_l13 G)
  have he : H '' (A ×ˢ {0}) = {0} ×ˢ B := by
    rw [← hl,← image_comp]
    have eq : H ∘ p061_l11 F = p061_l13 G := by ext p <;> simp [H]
    rwa [eq]
  refine ⟨H.subtype (fun p => not_congr ?_)⟩
  change p ∈ A ×ˢ {0} ↔ H p ∈ {0} ×ˢ B
  rw [← he]
  refine ⟨mem_image_of_mem H,?_⟩
  rintro ⟨q,hq,e⟩
  exact H.injective e ▸ hq
abbrev StableComplements := @theorem_3_2_6

theorem p061_l20 : ¬ ∃ F : unitInterval → ↥({0,1} : Set ℝ), Continuous F ∧
    (F 0).val = 0 ∧ (F 1).val = 1 := by
  rintro ⟨F,h,h₀,h₁⟩
  haveI : Finite ↥({0,1} : Set ℝ) := (Set.finite_singleton (1 : ℝ)).insert 0 |>.to_subtype
  have e := congrArg Subtype.val (p051_l09 F h 0 1)
  exact zero_ne_one (h₀.symm.trans (e.trans h₁))
abbrev NoEndpointRetraction := p061_l20

def jump (x : ℝ) : ℝ := if x < 0 then 0 else 1

theorem p061_l24 : ContinuousOn jump ({0}ᶜ : Set ℝ) ∧
    ¬ ∃ F : ℝ → ℝ, Continuous F ∧ EqOn F jump {0}ᶜ := by
  constructor
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h|h
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (by filter_upwards [Iio_mem_nhds h] with y hy; exact (if_pos hy).symm)
    · exact (continuousAt_const (y := (1 : ℝ))).congr
        (by filter_upwards [Ioi_mem_nhds h] with y hy; exact (if_neg (not_lt.mpr hy.le)).symm)
  · rintro ⟨F,hF,e⟩
    have hl : Iio (0 : ℝ) ⊆ F ⁻¹' {0} :=
      fun x hx => (e (show x ≠ 0 from ne_of_lt hx)).trans (if_pos hx)
    have hr : Ioi (0 : ℝ) ⊆ F ⁻¹' {1} :=
      fun x hx => (e (show x ≠ 0 from ne_of_gt hx)).trans (if_neg (not_lt.mpr (le_of_lt hx)))
    have h₀ := closure_minimal hl (isClosed_singleton.preimage hF)
    have h₁ := closure_minimal hr (isClosed_singleton.preimage hF)
    rw [closure_Iio] at h₀
    rw [closure_Ioi] at h₁
    exact zero_ne_one ((show F 0 = 0 from h₀ self_mem_Iic).symm.trans (h₁ self_mem_Ici))
abbrev NoExtensionAcrossJump := p061_l24

theorem p057_l12_counterexample :
    UrysohnFunction (univ : Set ℝ)ᶜ univᶜ (fun _ => 1) ∧
    ¬ ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧ ∀ x, jump x = a x + b x := by
  refine ⟨⟨continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩,by simp,by simp⟩,?_⟩
  rintro ⟨a,b,ha,hb,e⟩
  exact p061_l24.2 ⟨_,ha.add hb,fun x _ => (e x).symm⟩
abbrev DiscontinuousSumObstruction := p057_l12_counterexample

end Laures.ABasicCourseInTopology.Chapter03
