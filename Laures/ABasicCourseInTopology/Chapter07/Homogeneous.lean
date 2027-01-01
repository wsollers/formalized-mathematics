import Laures.ABasicCourseInTopology.Chapter07.DiskRims
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open ContinuousMap Topology Set

/-- Move the centre of the unit disk to `a`, fixing everything outside. -/
def nudge (a z : ℂ) : ℂ := z + (max 0 (1 - ‖z‖) : ℝ) • a

lemma nudge_zero (a : ℂ) : nudge a 0 = a := by simp [nudge]
lemma nudge_far (a z : ℂ) (h : 1 ≤ ‖z‖) : nudge a z = z := by
  simp [nudge,max_eq_left (sub_nonpos.mpr h)]

lemma nudge_close (a : ℂ) :
    ApproximatesLinearOn (nudge a) ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      univ ‖a‖₊ := by
  intro x _ y _
  have e : nudge a x - nudge a y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (x - y) = (max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖) : ℝ) • a := by
    simp only [nudge,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.refl_apply,sub_smul]
    ring
  rw [e,norm_smul,mul_comm,coe_nnnorm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
  rw [Real.norm_eq_abs]
  have b := abs_max_sub_max_le_abs (1 - ‖x‖) (1 - ‖y‖) 0
  rw [max_comm _ 0,max_comm _ 0,sub_sub_sub_cancel_left] at b
  exact b.trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))

def nudgeHome (a : ℂ) (h : ‖a‖ < 1) : ℂ ≃ₜ ℂ :=
  (nudge_close a).toHomeomorph (nudge a) (Or.inr (by
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      change ‖ContinuousLinearMap.id ℝ ℂ‖₊ = 1
      exact ContinuousLinearMap.nnnorm_id
    rw [this,inv_one]
    exact_mod_cast h))

lemma nudgeHome_apply (a : ℂ) (h : ‖a‖ < 1) (z : ℂ) : nudgeHome a h z = nudge a z := rfl

section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

open Classical in
/-- Extend a self-map of the plane through a chart by the identity. -/
def through (c : C(ℂ,X)) (f : ℂ → ℂ) (x : X) : X :=
  if h : ∃ z, c z = x then c (f h.choose) else x

omit [T2Space X] in
lemma through_in {c : C(ℂ,X)} (hc : IsOpenEmbedding c) (f : ℂ → ℂ) (z : ℂ) :
    through c f (c z) = c (f z) := by
  have h : ∃ y, c y = c z := ⟨z,rfl⟩
  rw [through,dif_pos h,hc.injective h.choose_spec]

omit [T2Space X] in
lemma through_out {c : C(ℂ,X)} (f : ℂ → ℂ) {x : X} (h : ¬∃ z, c z = x) : through c f x = x :=
  dif_neg h

lemma through_continuous {c : C(ℂ,X)} (hc : IsOpenEmbedding c) {f : ℂ → ℂ} (hf : Continuous f)
    (far : ∀ z, 1 ≤ ‖z‖ → f z = z) : Continuous (through c f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ∃ z, c z = x
  · obtain ⟨z,rfl⟩ := h
    rw [← hc.continuousAt_iff]
    have : through c f ∘ c = c ∘ f := funext (through_in hc f)
    rw [this]
    exact (c.continuous.comp hf).continuousAt
  · have cl : IsClosed (c '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall _ _).image c.continuous).isClosed
    have m : x ∈ (c '' Metric.closedBall 0 1)ᶜ := fun ⟨z,_,e⟩ => h ⟨z,e⟩
    refine continuousAt_id.congr (Filter.eventually_of_mem (cl.isOpen_compl.mem_nhds m) ?_)
    intro y hy
    by_cases g : ∃ z, c z = y
    · obtain ⟨z,rfl⟩ := g
      rw [through_in hc,far]
      · rfl
      · by_contra k
        exact hy ⟨z,by simpa using (not_le.mp k).le,rfl⟩
    · exact (through_out f g).symm

def throughHome {c : C(ℂ,X)} (hc : IsOpenEmbedding c) (f : ℂ ≃ₜ ℂ)
    (far : ∀ z, 1 ≤ ‖z‖ → f z = z) : X ≃ₜ X where
  toFun := through c f
  invFun := through c f.symm
  left_inv x := by
    by_cases h : ∃ z, c z = x
    · obtain ⟨z,rfl⟩ := h
      rw [through_in hc,through_in hc,f.symm_apply_apply]
    · rw [through_out f h,through_out _ h]
  right_inv x := by
    by_cases h : ∃ z, c z = x
    · obtain ⟨z,rfl⟩ := h
      rw [through_in hc,through_in hc,f.apply_symm_apply]
    · rw [through_out _ h,through_out _ h]
  continuous_toFun := through_continuous hc f.continuous far
  continuous_invFun := through_continuous hc f.symm.continuous fun z hz => by
    rw [f.symm_apply_eq,far z hz]

/-- In a connected Hausdorff space locally modelled on the plane, any point can be moved to
any other by a homeomorphism. -/
theorem homogeneous [PreconnectedSpace X] (s : Charted X) (p q : X) : ∃ h : X ≃ₜ X, h p = q := by
  let orbit (x : X) : Set X := {y | ∃ h : X ≃ₜ X, h x = y}
  have op (x : X) : IsOpen (orbit x) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨h,rfl⟩
    obtain ⟨c,hc,e⟩ := s (h x)
    have o := hc.isOpenMap _ (Metric.isOpen_ball (x := (0:ℂ)) (ε := 1))
    refine Filter.mem_of_superset (o.mem_nhds ⟨0,by simp,e⟩) ?_
    rintro _ ⟨a,ha,rfl⟩
    have ha' : ‖a‖ < 1 := by simpa using ha
    refine ⟨h.trans (throughHome hc (nudgeHome a ha') fun z hz => nudge_far a z hz),?_⟩
    change through c (nudgeHome a ha') (h x) = c a
    rw [← e,through_in hc,nudgeHome_apply,nudge_zero]
  have cl : IsClosed (orbit p) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    refine Filter.mem_of_superset ((op y).mem_nhds ⟨Homeomorph.refl X,rfl⟩) ?_
    rintro _ ⟨h,rfl⟩ ⟨k,hk⟩
    exact hy ⟨k.trans h.symm,by simp [hk]⟩
  have : orbit p = univ := IsClopen.eq_univ ⟨cl,op p⟩ ⟨p,Homeomorph.refl X,rfl⟩
  have m : q ∈ orbit p := this.symm ▸ mem_univ q
  exact m

end
end Laures.ABasicCourseInTopology.Chapter07
