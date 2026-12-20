import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Topology

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter01 Chapter02 Chapter03
open scoped Real
open scoped Topology
variable {γ η : ℝ → ℂ} {p : ℂ} {a b θ₀ : ℝ} {θ φ : ℝ → ℝ}

def liftArg (γ : ℝ → ℂ) (p : ℂ) (a b : ℝ) (θ : ℝ → ℝ) :=
  ContinuousOn θ (Icc a b) ∧ ∀ t ∈ Icc a b, θ t ∈ Arguments (γ t-p)

def logPath (γ : ℝ → ℂ) (p : ℂ) (θ : ℝ → ℝ) (t : ℝ) :=
  (Real.log ‖γ t-p‖ : ℂ) + (θ t:ℂ)*I

lemma liftArg.complex (h : liftArg γ p a b θ) (k : ContinuousOn γ (Icc a b)) :
    follows γ p a b (logPath γ p θ) := by
  have q := (k.sub continuousOn_const).norm.log (fun t ht =>
    norm_ne_zero_iff.mpr (h.2 t ht).1)
  exact ⟨(continuous_ofReal.comp_continuousOn q).add
    ((continuous_ofReal.comp_continuousOn h.1).mul continuousOn_const),
    fun t ht => p092_l14.mp ⟨θ t,h.2 t ht,rfl⟩⟩

lemma angleLift {L : ℝ → ℂ} (h : follows γ p a b L) :
    liftArg γ p a b (fun t => (L t).im) := by
  refine ⟨continuous_im.comp_continuousOn h.1,fun t ht => ?_⟩
  rw [← h.2 t ht]
  exact ⟨exp_ne_zero _,by rw [norm_exp]; exact (p018_l04 _).symm⟩

theorem lemma_4_5_3 (l : a ≤ b) (k : ContinuousOn γ (Icc a b))
    (n : p ∉ γ '' Icc a b) (v : θ₀ ∈ Arguments (γ a-p)) :
    ∃ θ, liftArg γ p a b θ ∧ θ a = θ₀ ∧
      ∀ φ, liftArg γ p a b φ → φ a = θ₀ → EqOn φ θ (Icc a b) := by
  obtain ⟨F,h,e⟩ := p093_l32 l k n
    (p092_l14.mp (show (Real.log ‖γ a-p‖ : ℂ) + θ₀*I ∈ Logs (γ a-p) from ⟨θ₀,v,rfl⟩))
  refine ⟨_,angleLift h,by simp [e],fun φ u i t ht => ?_⟩
  have d := u.complex k
  have j := differenceConstant isPreconnected_Icc d.1 h.1
    (fun w hw => (d.2 w hw).trans (h.2 w hw).symm) ht (left_mem_Icc.mpr l)
  have E : logPath γ p φ t = F t := sub_eq_zero.mp (by
    rw [j,e]; simp [logPath,i])
  simpa [logPath] using congrArg Complex.im E
abbrev ContinuousArgument := @lemma_4_5_3

def definition_4_5_4 (θ : ℝ → ℝ) (a b : ℝ) := (θ b-θ a)/(2*π)
abbrev AngleIndex := definition_4_5_4

theorem p110_l14 (h : RegularPath γ a b) (v : liftArg γ p a b θ) :
    τ⁻¹ * Line γ a b (poleAt p) = (AngleIndex θ a b : ℂ) -
      I * ((Real.log ‖γ b-p‖ : ℂ) - Real.log ‖γ a-p‖)/(2*π) := by
  have n : p ∉ γ '' Icc a b := by
    rintro ⟨t,ht,e⟩; exact (v.2 _ ht).1 (sub_eq_zero.mpr e)
  rw [p095_l03 h n (v.complex (p052_l28 h)),logPath,logPath,AngleIndex,definition_4_5_4,τ]
  push_cast
  field_simp [Real.pi_ne_zero,I_ne_zero]
  ring_nf
  simp [I_sq]
  <;> ring
abbrev OpenPathIndex := @p110_l14

theorem p110_l103 (l : a ≤ b) (k : ContinuousOn γ (Icc a b))
    (u : liftArg γ p a b θ) (v : liftArg γ p a b φ) :
    AngleIndex θ a b = AngleIndex φ a b := by
  have e := u.complex k
  have f := v.complex k
  have j := differenceConstant isPreconnected_Icc e.1 f.1
    (fun t ht => (e.2 t ht).trans (f.2 t ht).symm)
    (right_mem_Icc.mpr l) (left_mem_Icc.mpr l)
  have t := congrArg Complex.im j
  simp [logPath] at t
  unfold AngleIndex definition_4_5_4
  congr 1; linarith
abbrev ChangeOfInitialAngle := @p110_l103

theorem p110_l105 (h : ClosedPath γ a b) (v : liftArg γ p a b θ) :
    τ⁻¹ * Line γ a b (poleAt p) = (AngleIndex θ a b : ℂ) := by
  simpa [h.2] using p110_l14 h.1 v
abbrev AgreementOfIndices := @p110_l105

theorem p111_l13 (l : a ≤ b) (k : ContinuousOn γ (Icc a b)) (c : γ a = γ b)
    (h : liftArg γ p a b θ) : ∃ n : ℤ, AngleIndex θ a b = n := by
  have L := h.complex k
  obtain ⟨n,e⟩ := exp_eq_exp_iff_exists_int.mp
    ((L.2 b (right_mem_Icc.mpr l)).trans (by rw [L.2 a (left_mem_Icc.mpr l),c]))
  have j := congrArg Complex.im e
  simp [logPath] at j
  refine ⟨n,(div_eq_iff Real.two_pi_pos.ne').mpr ?_⟩
  linarith
abbrev IntegerAngleIndex := @p111_l13

theorem p111_l31 {S : Set ℂ} {F G : ℂ → ℂ} {x : ℂ}
    (h : IsPreconnected S) (u : LogBranch p S F) (v : LogBranch p S G)
    (i : x ∈ S) (e : F x = G x) : EqOn F G S := by
  intro y hy
  apply sub_eq_zero.mp
  have a : ContinuousOn F S := fun t ht => (u.1 t ht).continuousAt.continuousWithinAt
  have b : ContinuousOn G S := fun t ht => (v.1 t ht).continuousAt.continuousWithinAt
  rw [differenceConstant h a b (fun t ht =>
    (p092_l14.mp (u.2 t ht)).trans (p092_l14.mp (v.2 t ht)).symm) hy i,e,sub_self]
abbrev BranchAgreement := @p111_l31

theorem lemma_4_5_5 (l : a ≤ b) (k : ContinuousOn γ (Icc a b)) (h : liftArg γ p a b θ)
    {ε : ℝ} (e : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ → ℂ,
    ContinuousOn η (Icc a b) → (∀ t ∈ Icc a b, ‖η t-γ t‖ < δ) →
    ∃ φ, liftArg η p a b φ ∧ ∀ t ∈ Icc a b, |θ t-φ t| < ε := by
  have q : ContinuousOn (fun t => ‖γ t-p‖) (Icc a b) := (k.sub continuousOn_const).norm
  obtain ⟨u,hu,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l) q
  have v := norm_pos_iff.mpr (h.2 u hu).1
  obtain ⟨r,d,s⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
    ((continuousAt_clog one_mem_slitPlane).preimage_mem_nhds
      (ball_mem_nhds (log 1) e)))
  refine ⟨r*‖γ u-p‖,mul_pos d v,fun η c j => ?_⟩
  let R := fun t => (η t-p)/(γ t-p)
  have E (t) (ht : t ∈ Icc a b) : R t ∈ slitPlane ∧ ‖log (R t)‖ < ε := by
    have b : R t ∈ ball 1 r := by
      rw [mem_ball,dist_eq_norm,show R t - 1 = (η t-γ t)/(γ t-p) by
        unfold R; field_simp [(h.2 t ht).1]; ring,norm_div,div_lt_iff₀
        (norm_pos_iff.mpr (h.2 t ht).1)]
      exact (j t ht).trans_le (mul_le_mul_of_nonneg_left (m ht) d.le)
    simpa [mem_ball] using s b
  have C : ContinuousOn (fun t => log (R t)) (Icc a b) :=
    ((c.sub continuousOn_const).div (k.sub continuousOn_const)
      (fun t ht => (h.2 t ht).1)).clog fun t ht => (E t ht).1
  let L := fun t => logPath γ p θ t + log (R t)
  have F : follows η p a b L := by
    refine ⟨(h.complex k).1.add C,fun t ht => ?_⟩
    rw [show L t = _ + _ from rfl,exp_add,(h.complex k).2 t ht,
      exp_log (slitPlane_ne_zero (E t ht).1)]
    exact mul_div_cancel₀ _ (h.2 t ht).1
  refine ⟨_,angleLift F,fun t ht => ?_⟩
  simpa [L,logPath] using (abs_im_le_norm (log (R t))).trans_lt (E t ht).2
abbrev StableContinuousArguments := @lemma_4_5_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
