import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Set
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix1
theorem antipodalCircleQuotient : ∃ q : AddCircle (2*Real.pi) →+ AddCircle Real.pi,
    (∀ t : ℝ, q t = (t : AddCircle Real.pi)) ∧ Function.Surjective q ∧
    (∀ x y, q x = q y ↔ x = y ∨ x = y + (Real.pi : AddCircle (2*Real.pi))) ∧
    (∀ x y, dist (q x) (q y) = min (dist x y) (dist (x + (Real.pi : AddCircle (2*Real.pi))) y)) := by
  have hproj : ∃ q : AddCircle (2*Real.pi) →+ AddCircle Real.pi,
    (∀ t : ℝ, q t = (t : AddCircle Real.pi)) ∧ Function.Surjective q ∧
    (∀ x y, q x = q y ↔ x = y ∨ x = y + (Real.pi : AddCircle (2*Real.pi))) := by
    let q : AddCircle (2*Real.pi) →+ AddCircle Real.pi :=
      QuotientAddGroup.map _ _ (AddMonoidHom.id ℝ) (by
        apply AddSubgroup.zmultiples_le.mpr
        change 2*Real.pi ∈ AddSubgroup.zmultiples Real.pi
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨2,by simp [two_smul,two_mul]⟩)
    have hq : ∀ t : ℝ, q t = (t : AddCircle Real.pi) := fun _ => rfl
    refine ⟨q,hq,?_,?_⟩
    · intro y
      obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨(t : AddCircle (2*Real.pi)),rfl⟩
    · intro x y
      induction x using QuotientAddGroup.induction_on with | H x =>
        induction y using QuotientAddGroup.induction_on with | H y =>
          rw [hq,hq]
          constructor
          · intro h
            have hxy : ((x-y : ℝ) : AddCircle Real.pi) = 0 := by
              rw [AddCircle.coe_sub,h,sub_self]
            obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff Real.pi).mp hxy
            rcases Int.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
            · left
              apply sub_eq_zero.mp
              rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
              refine ⟨k,?_⟩
              rw [hk,zsmul_eq_mul] at hn
              simp only [zsmul_eq_mul]
              push_cast at hn
              nlinarith [hn]
            · right
              apply sub_eq_zero.mp
              rw [← AddCircle.coe_add,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
              refine ⟨k,?_⟩
              rw [hk,zsmul_eq_mul] at hn
              simp only [zsmul_eq_mul]
              push_cast at hn
              nlinarith [hn]
          · rintro (h | h)
            · exact congrArg q h
            · have hh := congrArg q h
              simpa only [map_add,hq,AddCircle.coe_period,add_zero] using hh
  obtain ⟨q,hq,hs,hfiber⟩ := hproj
  refine ⟨q,hq,hs,hfiber,?_⟩
  have hn : ∀ z : AddCircle (2*Real.pi),
      {t : ℝ | (t : AddCircle (2*Real.pi)) = z}.Nonempty := by
    intro z
    exact QuotientAddGroup.mk_surjective z
  have hnorm (z : AddCircle (2*Real.pi)) :
      ‖q z‖ = min ‖z‖ ‖z + (Real.pi : AddCircle (2*Real.pi))‖ := by
    have he : {t : ℝ | (t : AddCircle Real.pi) = q z} =
        {t : ℝ | (t : AddCircle (2*Real.pi)) = z} ∪
        {t : ℝ | (t : AddCircle (2*Real.pi)) = z + (Real.pi : AddCircle (2*Real.pi))} := by
      ext t
      change (t : AddCircle Real.pi) = q z ↔ _
      rw [← hq t,hfiber]
      rfl
    simp only [QuotientAddGroup.norm_eq_infDist]
    rw [he]
    simp only [Metric.infDist,Metric.infEDist_union]
    exact ENNReal.toReal_min (Metric.infEDist_ne_top (hn z))
      (Metric.infEDist_ne_top (hn (z + (Real.pi : AddCircle (2*Real.pi)))))
  intro x y
  rw [dist_eq_norm,← map_sub,hnorm,dist_eq_norm,dist_eq_norm]
  congr 2
  abel
abbrev AntipodalCircleQuotient := antipodalCircleQuotient
end Kaplansky.SetTheoryAndMetricSpaces.Appendix1
