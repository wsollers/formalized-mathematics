import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hartogs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Complex Real Metric Filter Set MeasureTheory
open scoped Topology

def annularSource : Set (Space 2) :=
  {x | 1/2 < ‖x 0‖ ∧ ‖x 0‖ < 1 ∧ ‖x 1‖ < 1}

def projectionBox : Set (Space 2) := {x | ‖x 0‖ < 3/4 ∧ ‖x 1‖ < 1}

def annularProjection (f : Space 2 → ℂ) (x : Space 2) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ t in C(0,3/4), f ![t,x 1] / (t - x 0)

private lemma annular_regular {f : Space 2 → ℂ} (d : DifferentiableOn ℂ f annularSource) :
    (∀ x ∈ projectionBox, CircleIntegrable (fun t => f ![t,x 1] / (t - x 0)) 0 (3/4)) ∧
    DifferentiableOn ℂ (annularProjection f) projectionBox := by
  let A (y : Space 3) : Space 2 := ![y 0,y 2]
  let B (x : Space 2) : Space 3 := ![0,x 0,x 1]
  let v : Space 3 := ![1,0,0]
  let L (y : Space 3) := y 0 - y 1
  let W := A ⁻¹' annularSource ∩ L ⁻¹' {0}ᶜ
  let G (y : Space 3) := y 0 * (f (A y) / L y)
  have da : Differentiable ℂ A := by
    apply differentiable_pi.mpr; intro i; fin_cases i <;> simp [A] <;> fun_prop
  have db : Differentiable ℂ B := by
    apply differentiable_pi.mpr; intro i; fin_cases i <;> simp [B] <;> fun_prop
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  have o : IsOpen annularSource := (isOpen_lt continuous_const (continuous_apply 0).norm).inter
    ((isOpen_lt (continuous_apply 0).norm continuous_const).inter
      (isOpen_lt (continuous_apply 1).norm continuous_const))
  have op : IsOpen W := (o.preimage da.continuous).inter
    (isClosed_singleton.isOpen_compl.preimage dl.continuous)
  have dg : DifferentiableOn ℂ G W := by
    unfold G; simp only [div_eq_mul_inv]
    exact DifferentiableOn.mul (by fun_prop)
      ((d.comp da.differentiableOn (show MapsTo A W annularSource from fun _ h => h.1)).mul
        (dl.differentiableOn.inv fun _ h => h.2))
  have ok (x) (hx : x ∈ projectionBox) (t : ℂ) (ht : t ∈ sphere (0:ℂ) (3/4)) :
      ![t,x 1] ∈ annularSource ∧ t - x 0 ≠ 0 := by
    have e : ‖t‖ = 3/4 := by simpa using mem_sphere.mp ht
    refine ⟨⟨?_,?_,hx.2⟩,sub_ne_zero.mpr fun h => hx.1.ne (h ▸ e)⟩ <;> simp [e] <;> norm_num
  constructor
  · intro x hx
    have c : Continuous (fun t : ℂ => (![t,x 1] : Space 2)) := by
      apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
    exact ContinuousOn.circleIntegrable (by norm_num) ((d.continuousOn.comp c.continuousOn
      (fun t ht => (ok x hx t ht).1)).div (by fun_prop) (fun t ht => (ok x hx t ht).2))
  · intro x hx
    have rim : MapsTo (Chapter01.line (B x) v) (sphere 0 (3/4)) W := by
      intro t ht
      simpa [W,A,L,Chapter01.line,B,v] using ok x hx t ht
    have eq : annularProjection f = p041_l22 G v (3/4) ∘ B := by
      funext y
      rw [Function.comp_apply,p041_l22,circleAverage_eq_circleIntegral (by norm_num),smul_eq_mul,
        annularProjection]
      congr 1
      apply circleIntegral.integral_congr (by norm_num)
      intro t ht
      have ne : t ≠ 0 := by rintro rfl; norm_num [mem_sphere] at ht
      simp [G,A,L,Chapter01.line,B,v,smul_eq_mul,inv_mul_cancel_left₀ ne]
    rw [eq]
    exact ((p041_l34 op (of_joint op dg) (by norm_num) rim).comp x (db x)).differentiableWithinAt

theorem exercise_2_1_11 :
    (∀ f, DifferentiableOn ℂ f annularSource →
      (∀ x ∈ projectionBox, CircleIntegrable (fun t => f ![t,x 1] / (t - x 0)) 0 (3/4)) ∧
      DifferentiableOn ℂ (annularProjection f) projectionBox) ∧
    ∃ f, DifferentiableOn ℂ f annularSource ∧
      ¬ EqOn (annularProjection f) f (annularSource ∩ projectionBox) := by
  let f (x : Space 2) := (x 0)⁻¹
  have df : DifferentiableOn ℂ f annularSource := (differentiable_apply 0).differentiableOn.inv
    fun _ hx => norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) hx.1)
  refine ⟨fun _ => annular_regular,f,df,fun e => ?_⟩
  let L (t : ℂ) : Space 2 := ![t,0]
  have dl : Differentiable ℂ L := by
    apply differentiable_pi.mpr; intro i; fin_cases i <;> simp [L] <;> fun_prop
  let D := ball (0:ℂ) (3/4)
  have map : MapsTo L D projectionBox := fun t ht =>
    ⟨mem_ball_zero_iff.mp ht,by simp [L]⟩
  have d : DifferentiableOn ℂ (fun z => z * annularProjection f (L z)) D :=
    differentiableOn_id.mul ((annular_regular df).2.comp dl.differentiableOn map)
  let a : ℂ := (5/8 : ℝ)
  have ha : a ∈ D := by norm_num [D,a,mem_ball]
  have near : ∀ᶠ z : ℂ in 𝓝 a, z * annularProjection f (L z) = 1 := by
    filter_upwards [isOpen_ball.mem_nhds ha,
      continuous_norm.continuousAt.eventually (lt_mem_nhds
        (by norm_num [a] : 1/2 < ‖a‖))] with z hz lo
    have h : L z ∈ annularSource :=
      ⟨lo,(mem_ball_zero_iff.mp hz).trans (by norm_num),by simp [L]⟩
    rw [e ⟨h,map hz⟩]
    exact mul_inv_cancel₀ (norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) lo))
  have bad := (d.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (1:ℂ))) (convex_ball _ _).isPreconnected ha near
    (mem_ball_self (by norm_num : (0:ℝ) < 3/4))
  simp at bad
abbrev AnnularProjectionFailure := exercise_2_1_11

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
