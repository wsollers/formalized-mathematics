import Kinsey.TopologyOfSurfaces.Chapter11.SectorShapes

namespace Kinsey.TopologyOfSurfaces.Chapter11.Phase
open Set Filter
open scoped Topology Real
noncomputable section

/-- The logarithm of `z-x` whose imaginary part is centered at `μ`. -/
def turned (x : ℂ) (μ : ℝ) (z : ℂ) : ℂ :=
  Complex.log ((z-x)*Complex.exp (-(μ*Complex.I)))+μ*Complex.I

lemma turned_polar (x : ℂ) {μ ρ θ : ℝ} (hρ : 0 < ρ) (h : |θ-μ| < π) :
    turned x μ (x+ρ*Complex.exp (θ*Complex.I)) = Real.log ρ+θ*Complex.I := by
  have a := abs_lt.mp h
  have e : (x+ρ*Complex.exp (θ*Complex.I)-x)*Complex.exp (-(μ*Complex.I)) =
      Complex.exp (Real.log ρ+(θ-μ : ℝ)*Complex.I) := by
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hρ,add_sub_cancel_left,mul_assoc,
      ← Complex.exp_add]
    push_cast; ring_nf
  rw [turned,e,Complex.log_exp (by simpa using a.1) (by simpa using a.2.le)]
  push_cast; ring

lemma turned_slit (x : ℂ) {μ ρ θ : ℝ} (hρ : 0 < ρ) (h : |θ-μ| < π) :
    (x+ρ*Complex.exp (θ*Complex.I)-x)*Complex.exp (-(μ*Complex.I)) ∈ Complex.slitPlane := by
  have a := abs_lt.mp h
  have e : (x+ρ*Complex.exp (θ*Complex.I)-x)*Complex.exp (-(μ*Complex.I)) =
      (ρ:ℂ)*Complex.exp ((θ-μ : ℝ)*Complex.I) := by
    rw [add_sub_cancel_left,mul_assoc,← Complex.exp_add]
    push_cast; ring_nf
  rw [e,Complex.mem_slitPlane_iff_arg,Complex.arg_real_mul _ hρ,Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨a.1,a.2.le⟩]
  refine ⟨a.2.ne,?_⟩
  rw [← Complex.exp_mul_I]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)

lemma wedge_closedBall (x : ℂ) {α β r : ℝ} (hr : 0 < r) (φ : Icc α β) :
    x+r*Complex.exp (φ.val*Complex.I) ∈ wedge x α β ∩ Metric.closedBall x r :=
  ⟨⟨r,hr.le,φ,φ.2,rfl⟩,by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_one]⟩

lemma wedge_closed (x : ℂ) (α β r : ℝ) : IsCompact (wedge x α β ∩ Metric.closedBall x r) := by
  have e : wedge x α β ∩ Metric.closedBall x r =
      (fun p : ℝ × ℝ => x+p.1*Complex.exp (p.2*Complex.I)) '' (Icc 0 r ×ˢ Icc α β) := by
    ext z
    constructor
    · rintro ⟨⟨ρ,hρ,θ,hθ,rfl⟩,h⟩
      refine ⟨(ρ,θ),⟨⟨hρ,?_⟩,hθ⟩,rfl⟩
      rwa [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_of_nonneg hρ,mul_one] at h
    · rintro ⟨⟨ρ,θ⟩,⟨h,hθ⟩,rfl⟩
      refine ⟨⟨ρ,h.1,θ,hθ,rfl⟩,?_⟩
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_of_nonneg h.1,mul_one]
      exact h.2
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

lemma polar_norm (x : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖x+ρ*Complex.exp (θ*Complex.I)-x‖ = ρ := by
  rw [add_sub_cancel_left,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_of_nonneg hρ,mul_one]

section Wedge
variable {x : ℂ} {α β : ℝ} (hβ : β < α+2*π)
include hβ

private lemma central {θ : ℝ} (h : θ ∈ Icc α β) : |θ-(α+β)/2| < π := by
  rw [abs_lt]; constructor <;> linarith [h.1,h.2]

lemma wedge_polar {z : ℂ} (h : z ∈ wedge x α β) (n : z ≠ x) :
    ∃ θ ∈ Icc α β, 0 < ‖z-x‖ ∧ z = x+‖z-x‖*Complex.exp (θ*Complex.I) ∧
      turned x ((α+β)/2) z = Real.log ‖z-x‖+θ*Complex.I ∧
      (z-x)*Complex.exp (-(((α+β)/2 : ℝ)*Complex.I)) ∈ Complex.slitPlane := by
  obtain ⟨ρ,hρ,θ,hθ,rfl⟩ := h
  have p : 0 < ρ := hρ.lt_of_ne (by rintro rfl; simp at n)
  rw [polar_norm x hρ]
  exact ⟨θ,hθ,p,rfl,turned_polar x p (central hβ hθ),turned_slit x p (central hβ hθ)⟩

lemma turned_exp {z : ℂ} (h : z ∈ wedge x α β) (n : z ≠ x) :
    Complex.exp (turned x ((α+β)/2) z) = z-x := by
  obtain ⟨θ,-,p,e,t,-⟩ := wedge_polar hβ h n
  rw [t,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log p]
  conv_rhs => rw [e]
  ring

lemma turned_re {z : ℂ} (h : z ∈ wedge x α β) (n : z ≠ x) :
    (turned x ((α+β)/2) z).re = Real.log ‖z-x‖ := by
  obtain ⟨θ,-,p,e,t,-⟩ := wedge_polar hβ h n
  rw [t]; simp

lemma turned_mem {z : ℂ} (h : z ∈ wedge x α β) (n : z ≠ x) :
    (turned x ((α+β)/2) z).im ∈ Icc α β ∧
      z = x+‖z-x‖*Complex.exp ((turned x ((α+β)/2) z).im*Complex.I) := by
  obtain ⟨θ,hθ,p,e,t,-⟩ := wedge_polar hβ h n
  have i : (turned x ((α+β)/2) z).im = θ := by rw [t]; simp
  rw [i]; exact ⟨hθ,e⟩

lemma turned_ray {z : ℂ} {γ : ℝ} (hγ : γ ∈ Icc α β) (h : z ∈ ray x γ) (n : z ≠ x) :
    (turned x ((α+β)/2) z).im = γ := by
  obtain ⟨ρ,hρ,rfl⟩ := h
  have p : 0 < ρ := hρ.lt_of_ne (by rintro rfl; simp at n)
  rw [turned_polar x p (central hβ hγ)]; simp

lemma turned_cont {z : ℂ} (h : z ∈ wedge x α β) (n : z ≠ x) :
    ContinuousAt (turned x ((α+β)/2)) z := by
  obtain ⟨-,-,-,-,-,s⟩ := wedge_polar hβ h n
  have c : Continuous fun z : ℂ => (z-x)*Complex.exp (-(((α+β)/2 : ℝ)*Complex.I)) := by fun_prop
  exact (ContinuousAt.clog c.continuousAt s).add continuousAt_const

/-- The field in logarithmic coordinates around `x`. -/
def logField (v : ℂ → ℂ) (x ζ : ℂ) : ℂ := v (x+Complex.exp ζ)/Complex.exp ζ

lemma logField_turned (v : ℂ → ℂ) {z : ℂ} (h : z ∈ wedge x α β) (n : z ≠ x) :
    logField v x (turned x ((α+β)/2) z) = v z/(z-x) := by
  rw [logField,turned_exp hβ h n,add_sub_cancel]

lemma along_log {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Along v γ) (m : ∀ t, γ t ∈ wedge x α β)
    (n : ∀ t, γ t ≠ x) : Along (logField v x) fun t => turned x ((α+β)/2) (γ t) := by
  obtain ⟨σ,c,mono,cs,hc,eq⟩ := h
  refine ⟨σ,fun u => turned x ((α+β)/2) (c u),mono,cs,?_,fun t => congrArg _ (eq t)⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨-,-,-,-,-,s⟩ := wedge_polar hβ (m t) (n t)
  have k := (((hc _ ⟨t,rfl⟩).sub_const x).mul_const
    (Complex.exp (-(((α+β)/2 : ℝ)*Complex.I)))).clog_real (by rw [eq]; exact s)
  have k' := k.add_const ((((α+β)/2 : ℝ) : ℂ)*Complex.I)
  refine k'.congr_deriv ?_
  have g := logField_turned hβ v (m t) (n t)
  simp only [eq]
  rw [g,mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

end Wedge

lemma along_reverse {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Along v fun t => γ (-t)) :
    Along (fun z => -v z) γ := by
  obtain ⟨σ,c,mono,cs,hc,eq⟩ := h
  refine ⟨fun t => -σ (-t),fun u => c (-u),fun a b h => neg_lt_neg (mono (neg_lt_neg h)),
    by fun_prop,?_,fun t => by simp [eq]⟩
  rintro _ ⟨t,rfl⟩
  have k := (hc (σ (-t)) ⟨_,rfl⟩)
  have q := HasDerivAt.scomp (g₁ := c) (h := fun u : ℝ => -u) (-σ (-t)) (by rwa [neg_neg])
    (hasDerivAt_neg (-σ (-t)))
  exact q.congr_deriv (by simp)

end
end Kinsey.TopologyOfSurfaces.Chapter11.Phase
