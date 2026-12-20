import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Cauchy
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Morera
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Plane

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Complex Metric MeasureTheory Filter
open scoped Topology Real ComplexConjugate
variable {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ} {r : ℝ}

abbrev theorem_B_1_disc := @Chapter00.p011_l04
abbrev DiscReproduction := @theorem_B_1_disc

theorem theorem_B_2_density (f g : ℂ → ℂ) (z v w : ℂ) :
    fderiv ℝ f z v * w - fderiv ℝ f z w * v +
      fderiv ℝ g z v * conj w - fderiv ℝ g z w * conj v =
      (-2*I) * (Chapter00.Dz g z - Chapter00.Dbar f z) *
        (v.re * (w.im : ℂ) - w.re * (v.im : ℂ)) := by
  simp only [Chapter04.p130_l31]
  linear_combination (Chapter00.Dz g z - Chapter00.Dbar f z) * Chapter04.p130_l29 v w
abbrev ExteriorDerivativeDensity := theorem_B_2_density

theorem p206_l42 (P : RegularPath) (f g : ℂ → ℂ) (c : ContinuousOn f (Trace P))
    (d : ContinuousOn g (Trace P)) :
    IntegrateComplexForm P f g =
      LineIntegral P f + conj (LineIntegral P (fun w => conj (g w))) := by
  have b := p204_l37 P (show ContinuousOn (fun w => conj (g w)) (Trace P) from
    continuous_conj.comp_continuousOn d)
  have h : IntervalIntegrable (fun t => g (P.γ t) * conj (deriv P.γ t)) volume P.a P.b := by
    rw [intervalIntegrable_iff] at b ⊢
    simpa [Function.comp_def] using! (Complex.conjCLE.toContinuousLinearMap.integrable_comp b)
  rw [IntegrateComplexForm,p204_l38,intervalIntegral.integral_add (p204_l37 P c) h]
  simp [LineIntegral,p204_l26,← intervalIntegral.intervalIntegral_conj]
abbrev ReduceToDzIntegrals := p206_l42

theorem p206_l42_area {g : ℂ → ℂ} (d : DifferentiableAt ℝ g a) :
    conj (2*I * Chapter00.Dbar (fun z => conj (g z)) a) = -2*I * Chapter00.Dz g a := by
  have q : fderiv ℝ (fun z => conj (g z)) a =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ g a) :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp a d.hasFDerivAt).fderiv
  simp [Chapter00.Dbar,Chapter00.p007_l61,Chapter00.Dz,Chapter00.p007_l49,q,sub_eq_add_neg,map_ofNat]
  <;> ring
abbrev ConjugateGreenDensity := @p206_l42_area

theorem theorem_B_3_disc (hr : 0 < r) (d : DiffContOnCl ℂ f (ball a r)) :
    (∮ w in C(a,r), f w) = 0 := d.circleIntegral_eq_zero hr.le
abbrev CauchyTheoremOnDisc := @theorem_B_3_disc

-- Equivalence of the two boundary rules is independent of how a cycle
-- is obtained. In particular this argument never extends f across ∂U.
theorem p206_l43 (A : Contour) (o : IsOpen U)
    (s : A.K ⊆ frontier U) (n : ∀ z ∈ U, A.index z = 1) :
    (∀ g, DiffContOnCl ℂ g U → A.J g = 0) ↔
      ∀ g, DiffContOnCl ℂ g U → ∀ z ∈ U,
        g z = period⁻¹ * A.J (fun w => g w / (w-z)) := by
  have ne (z) (hz : z ∈ U) : z ∉ A.K := fun m =>
    (s m).2 (o.interior_eq.symm ▸ hz)
  constructor
  · intro H g d z hz
    have m : DiffContOnCl ℂ (dslope g z) U :=
      ⟨(Complex.differentiableOn_dslope (o.mem_nhds hz)).mpr d.differentiableOn,
       (continuousOn_dslope (mem_of_superset (o.mem_nhds hz) subset_closure)).mpr
        ⟨d.continuousOn,d.differentiableOn.differentiableAt (o.mem_nhds hz)⟩⟩
    have e : A.D g z = 0 := H _ m
    rw [A.off (d.continuousOn.mono (s.trans frontier_subset_closure)) (ne z hz)] at e
    simp only [div_eq_mul_inv]
    change _ = period⁻¹ * A.transform g z
    rw [sub_eq_zero.mp e,mul_left_comm,show period⁻¹ * A.J (fun w => (w-z)⁻¹) = 1 from n z hz,
      mul_one]
  · intro H g d
    rcases U.eq_empty_or_nonempty with e|h
    · have k : A.K = ∅ := eq_empty_of_subset_empty (by simpa [e] using s)
      exact (A.congr (d.continuousOn.mono (s.trans frontier_subset_closure))
        (g := fun _ => 0) (by simp [k])).trans A.zero
    obtain ⟨z,hz⟩ := h
    have e := H (fun w => g w * (w-z)) ⟨d.differentiableOn.mul
      (differentiableOn_id.sub_const _),d.continuousOn.mul
      (continuousOn_id.sub continuousOn_const)⟩ z hz
    rw [sub_self,mul_zero,eq_comm] at e
    exact (A.congr (d.continuousOn.mono (s.trans frontier_subset_closure))
      (fun w hw => (mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hw
        (ne z hz)))).symm)).trans ((mul_eq_zero.mp e).resolve_left (inv_ne_zero period_ne))
abbrev EquivalentBoundaryRules := @p206_l43

abbrev p206_l52 (a b c : ℂ) := convexHull ℝ ({a,b,c} : Set ℂ)
abbrev Triangle := p206_l52

-- The determinant corrects a clockwise listing of the vertices.
def p206_l53 (f : ℂ → ℂ) (a b c : ℂ) :=
  let J := Chapter01.p018_l19 (n := 1) (fun x => f (x 0)) 1 0 a b c 0
  if (b-a).re * (c-a).im < (c-a).re * (b-a).im then -J else J
abbrev TriangleIntegral := p206_l53

private lemma triangle_zero (f : ℂ → ℂ) (a b c : ℂ) :
    TriangleIntegral f a b c = 0 ↔
      Chapter01.p018_l19 (n := 1) (fun x => f (x 0)) 1 0 a b c 0 = 0 := by
  simp only [TriangleIntegral,p206_l53]
  split <;> simp

open Chapter01 in
theorem theorem_B_4 (o : IsOpen U) (c : ContinuousOn f U) :
    DifferentiableOn ℂ f U ↔ ∀ a b d, Triangle a b d ⊆ U → TriangleIntegral f a b d = 0 := by
  let V := {x : Space 1 | x 0 ∈ U}
  let F := fun x : Space 1 => f (x 0)
  have ov : IsOpen V := o.preimage (continuous_apply 0)
  have cv : ContinuousOn F V := c.comp (continuous_apply 0).continuousOn (fun _ h => h)
  constructor
  · intro h a b d s
    have hd := of_joint ov (show DifferentiableOn ℂ F V from
      h.comp (by fun_prop : DifferentiableOn ℂ (fun x : Space 1 => x 0) V) (fun _ h => h))
    apply (triangle_zero f a b d).mpr
    exact (exercise_1_1_7 ov cv).mp hd 1 0 a b d
      (fun t ht => by simpa [V] using s ht) 0
  intro h z hz
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hz)
  have hd : Complex.IsExactOn f (ball z r) := by
    let ω := fun t : ℂ => ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1 (f t)
    let edge := fun a b => ∫ᶜ t in Path.segment a b, ω t
    refine ⟨edge z,fun x hx => ?_⟩
    have hc : ∀ᶠ y in 𝓝 x, ContinuousAt ω y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1).continuous.continuousAt.comp
        (c.continuousAt (o.mem_nhds (b hy)))
    have t : HasFDerivAt (edge x) (ω x) x := HasFDerivAt.curveIntegral_segment_source' hc
    change HasFDerivAt (edge z) (ω x) x
    apply (t.const_add (edge z x)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have sub : Triangle z x y ⊆ ball z r :=
      convexHull_min (by simp [insert_subset_iff,hx,hy,mem_ball_self hr]) (convex_ball _ _)
    have e : edge z x + edge x y - edge z y = 0 := by
      have m := (triangle_zero f z x y).mp (h _ _ _ (sub.trans b))
      unfold Chapter01.p018_l19 at m
      simp only [Pi.one_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,
        mul_one,add_zero,one_mul] at m
      exact m
    exact (sub_eq_zero.mp e).symm
  exact (hd.differentiableOn isOpen_ball).differentiableAt (ball_mem_nhds z hr)
    |>.differentiableWithinAt
abbrev MoreraTriangleCriterion := @theorem_B_4

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
