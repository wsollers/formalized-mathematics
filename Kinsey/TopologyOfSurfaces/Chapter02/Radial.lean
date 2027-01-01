import Kinsey.TopologyOfSurfaces.Chapter02.Functions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Real Metric
open scoped Topology
noncomputable section

def blow (t : ℝ) := tan (π*t/2)
def shrink (t : ℝ) := 2*arctan t/π

private lemma angleBounds {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    π*t/2 ∈ Ioo (-(π/2)) (π/2) := by
  constructor <;> nlinarith [ht.1,ht.2,pi_pos]

private lemma shrinkBounds (t : ℝ) : shrink t ∈ Ioo (-1 : ℝ) 1 := by
  unfold shrink
  exact ⟨(lt_div_iff₀ pi_pos).mpr (by linarith [neg_pi_div_two_lt_arctan t]),
    (div_lt_iff₀ pi_pos).mpr (by linarith [arctan_lt_pi_div_two t])⟩

private lemma undoBlow {t : ℝ} (h : t ∈ Ioo (-1 : ℝ) 1) : shrink (blow t) = t := by
  rw [shrink,blow,arctan_tan (angleBounds h).1 (angleBounds h).2]
  field_simp [pi_pos.ne']

private lemma undoShrink (t : ℝ) : blow (shrink t) = t := by
  rw [blow,shrink,show π*(2*arctan t/π)/2 = arctan t by field_simp [pi_pos.ne'],tan_arctan]

private lemma contBlow : ContinuousOn blow (Ioo (-1) 1) :=
  continuousOn_tan_Ioo.comp (f := fun t => π*t/2) (by fun_prop) fun _ h => angleBounds h

private lemma contShrink : Continuous shrink :=
  (continuous_const.mul continuous_arctan).div_const _

private lemma positiveBlow {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : 0 ≤ blow t :=
  tan_nonneg_of_nonneg_of_le_pi_div_two (div_nonneg (mul_nonneg pi_pos.le ht.1) (by norm_num))
    (angleBounds ⟨by linarith [ht.1],ht.2⟩).2.le

private lemma positiveShrink {t : ℝ} (ht : 0 ≤ t) : 0 ≤ shrink t :=
  div_nonneg (mul_nonneg (by norm_num) (arctan_nonneg.mpr ht)) pi_pos.le

def p030_l11 : Ioo (-1 : ℝ) 1 ≃ₜ ℝ where
  toFun x := blow x
  invFun y := ⟨shrink y,shrinkBounds y⟩
  left_inv x := Subtype.ext (undoBlow x.property)
  right_inv := undoShrink
  continuous_toFun := contBlow.comp_continuous continuous_subtype_val (fun x => x.property)
  continuous_invFun := contShrink.subtype_mk _
abbrev TangentChart := p030_l11

def p031_l11 : Ico (0 : ℝ) 1 ≃ₜ Ici (0 : ℝ) where
  toFun x := ⟨blow x, positiveBlow x.property⟩
  invFun y := ⟨shrink y,positiveShrink y.property,(shrinkBounds y).2⟩
  left_inv x := Subtype.ext (undoBlow ⟨lt_of_lt_of_le neg_one_lt_zero x.property.1,x.property.2⟩)
  right_inv y := Subtype.ext (undoShrink y)
  continuous_toFun := (contBlow.comp_continuous continuous_subtype_val
    (fun x : Ico (0:ℝ) 1 => ⟨lt_of_lt_of_le neg_one_lt_zero x.property.1,x.property.2⟩)).subtype_mk _
  continuous_invFun := (contShrink.comp continuous_subtype_val).subtype_mk _
abbrev TangentHalfChart := p031_l11

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- x ≠ 0: added because of Errata Kinsey-031.
theorem p031_l14 (x : E) (hx : x ≠ 0) :
    ‖x‖ • (‖x‖⁻¹ • x) = x ∧ ‖‖x‖⁻¹ • x‖ = 1 := by
  simp [smul_smul, norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),hx]
abbrev RadiusAndDirection := @p031_l14

theorem p031_l18_unit_counterexample : (0:ℝ) ∈ ball (0:ℝ) 1 ∧ ‖‖(0:ℝ)‖⁻¹ • (0:ℝ)‖ ≠ 1 := by
  simp [mem_ball]
abbrev ZeroHasNoUnitDirection := p031_l18_unit_counterexample

def radial (f : ℝ → ℝ) (x : E) := (f ‖x‖ / ‖x‖) • x

private lemma radius (f : ℝ → ℝ) (h : f 0 = 0) (x : E) (hx : 0 ≤ f ‖x‖) :
    ‖radial f x‖ = f ‖x‖ := by
  by_cases e : x = 0
  · simp [e, radial,h]
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hx (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr e)]

private lemma invertRadial (f g : ℝ → ℝ) (hf : f 0 = 0) (hg : g 0 = 0)
    (x : E) (hp : 0 ≤ f ‖x‖) (he : g (f ‖x‖) = ‖x‖) :
    radial g (radial f x) = x := by
  by_cases hx : x = 0
  · simp [hx, radial]
  have hn := norm_ne_zero_iff.mpr hx
  have hk : f ‖x‖ ≠ 0 := fun h => hn (by rw [← he,h,hg])
  change (g ‖radial f x‖ / ‖radial f x‖) • radial f x = x
  rw [radius f hf x hp, he, radial, smul_smul,
    show ‖x‖ / f ‖x‖ * (f ‖x‖ / ‖x‖) = 1 by field_simp, one_smul]

private lemma radialContinuous {X : Type*} [TopologicalSpace X] (p : X → E)
    (hp : Continuous p) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hc : Continuous fun a => f ‖p a‖) (hn : ∀ a, 0 ≤ f ‖p a‖) :
    Continuous fun a => radial f (p a) := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases h : p a = 0
  · rw [ContinuousAt,show radial f (p a) = 0 by simp [h,radial],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [radius f hf _ (hn _)]
    simpa only [h,norm_zero,hf] using hc.tendsto a
  · exact (hc.continuousAt.div hp.norm.continuousAt (norm_ne_zero_iff.mpr h)).smul hp.continuousAt

private lemma inBall (x : ball (0 : E) 1) : ‖(x : E)‖ ∈ Ico (0:ℝ) 1 :=
  ⟨norm_nonneg _, mem_ball_zero_iff.mp x.property⟩

def p031_l18 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ball (0 : E) 1 ≃ₜ E where
  toFun x := radial blow x.val
  invFun y := ⟨radial shrink y,by
    rw [mem_ball,dist_zero_right,radius shrink (by simp [shrink]) y (positiveShrink (norm_nonneg y))]
    exact (shrinkBounds _).2⟩
  left_inv x := Subtype.ext (invertRadial blow shrink (by simp [blow]) (by simp [shrink]) x.val
    (positiveBlow (inBall x)) (undoBlow ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _),(inBall x).2⟩))
  right_inv y := invertRadial shrink blow (by simp [shrink]) (by simp [blow]) y
    (positiveShrink (norm_nonneg y)) (undoShrink _)
  continuous_toFun := radialContinuous Subtype.val continuous_subtype_val blow (by simp [blow])
    (contBlow.comp_continuous continuous_subtype_val.norm
      (fun x => ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _),(inBall x).2⟩))
    (fun x => positiveBlow (inBall x))
  continuous_invFun := (radialContinuous id continuous_id shrink (by simp [shrink])
    (contShrink.comp continuous_norm) (fun y => positiveShrink (norm_nonneg y))).subtype_mk _
abbrev TangentRadialHomeomorphism := @p031_l18

theorem p031_l19 (x : ball (0 : E) 1) :
    p031_l18 E x = blow ‖x.val‖ • (‖x.val‖⁻¹ • x.val) ∧ ‖p031_l18 E x‖ = blow ‖x.val‖ :=
  ⟨by rw [smul_smul, ← div_eq_mul_inv]; rfl, radius blow (by simp [blow]) _ (positiveBlow (inBall x))⟩
abbrev RadialLengthAndDirection := @p031_l19

theorem p032_l13 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Nonempty (ball (0:E) 1 ≃ₜ E) ∧ Bornology.IsBounded (ball (0:E) 1) ∧
    ¬ Bornology.IsBounded (univ : Set E) := by
  refine ⟨⟨p031_l18 E⟩,isBounded_ball,fun h => ?_⟩
  obtain ⟨R,hR,hs⟩ := h.subset_ball_lt 0 0
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have h₁ := (p031_l14 x hx).2
  have k := hs (mem_univ (R • (‖x‖⁻¹ • x)))
  rw [mem_ball,dist_zero_right,norm_smul,h₁,Real.norm_eq_abs,abs_of_pos hR,mul_one] at k
  exact lt_irrefl _ k
abbrev BoundedBallUnboundedSpace := @p032_l13

end
end Kinsey.TopologyOfSurfaces.Chapter02
