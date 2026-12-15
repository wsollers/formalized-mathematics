import Zorich.MathematicalAnalysis1.Chapter08.Tangent
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module Asymptotics
open scoped RealInnerProductSpace ContDiff
variable {m n k : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {f : E → ℝ} {F : E → V} {S : Set E} {x : E}

-- 546:53-547:17 Among positive rectangles of perimeter 2p the square maximizes xy; equality forces x=y=p/2.
theorem p546_l53 (x y p : ℝ) (h : x+y=p) : x*y ≤ (p/2)^2 ∧ (x*y=(p/2)^2 ↔ x=p/2 ∧ y=p/2) := by
  subst p; refine ⟨by nlinarith [sq_nonneg (x-y)],?_⟩
  constructor
  · intro e; have : (x-y)^2=0 := by nlinarith
    constructor <;> linarith [sq_eq_zero_iff.mp this]
  · rintro ⟨e,k⟩; have t : x=y := by linarith
    rw [t];ring

-- 547:9-9 At unit width two heights already contradict an identity independent of y.
theorem p547_l09_obstruction : ¬∃ s : ℝ → ℝ → ℝ, ∀ x h y, s x h=x*y := by rintro ⟨s,k⟩;linarith [k 1 1 1,k 1 1 2]

-- 547:18-43 For given equality constraints the relevant objective is restricted to their common zero set.
def p547_l18 (f : E → ℝ) (F : E → V) (x : E) := F x=0 ∧ IsLocalExtrOn f {z | F z=0} x

-- 547:44-49 Puncture the feasible set for strict comparisons; positive sign tests minima, negative sign maxima.
def p547_l44 (f : E → ℝ) (S : Set E) (x : E) (σ : ℝ) := x∈S ∧ ∀ᶠ y in 𝓝[S \ {x}] x, 0<σ*(f y-f x)

-- 547:50-50 A surface neighborhood contains a trace of an ambient neighborhood.
theorem p547_l50 {U : Set E} : U ∈ 𝓝[S] x ↔ ∃ W ∈ 𝓝 x, W ∩ S ⊆ U := mem_nhdsWithin_iff_exists_mem_nhds_inter

-- 548:5-12 At a restricted extremum all surface velocities annihilate the objective differential. For noncritical f this is inclusion in the tangent space to the level of f.
theorem theorem_8_7_1 (h : IsLocalExtrOn f S x) (c : DifferentiableAt ℝ f x) (γ : ℝ → E) (v : E) (z : γ 0=x)
    (d : HasDerivAt γ v 0) (s : ∀ᶠ t in 𝓝 0, γ t∈S) : fderiv ℝ f x v=0 := by
  subst x
  have t : Tendsto γ (𝓝 0) (𝓝[S] (γ 0)) := tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt,s⟩
  have e : IsLocalExtr (f ∘ γ) 0 := h.elim (fun l => .inl (t.eventually l)) (fun r => .inr (t.eventually r))
  exact e.hasDerivAt_eq_zero (c.hasFDerivAt.comp_hasDerivAt 0 d)

-- 548:13-19 An ambient extremum survives restriction. Zero differential gives a stationary restriction regardless of the constraint.
theorem p548_l13 (h : IsLocalExtr f x) : IsLocalExtrOn f S x := h.elim (fun l => .inl (Eventually.filter_mono nhdsWithin_le_nhds l))
    (fun r => .inr (Eventually.filter_mono nhdsWithin_le_nhds r))

-- 548:20-549:22 The homogeneous linear equations of the regular constraint imply the linearized objective equation.
theorem p548_l20 (h : IsLocalExtrOn f {z | F z=F x} x) (c : DifferentiableAt ℝ f x) (u : ContDiffAt ℝ 1 F x)
    (r : (fderiv ℝ F x).range=⊤) : (fderiv ℝ F x).ker ≤ (fderiv ℝ f x).ker := by
  intro v e; obtain ⟨γ,z,d,s⟩ := p545_l33 F x v u r e; exact theorem_8_7_1 h c γ v z d s

-- 549:23-31 Full row rank removes the abnormal multiplier; a single dual functional expresses df as a linear combination of constraint rows.
theorem p549_l23 (h : IsLocalExtrOn f {z | F z=F x} x) (c : ContDiffAt ℝ 1 f x) (u : ContDiffAt ℝ 1 F x)
    (r : (fderiv ℝ F x).range=⊤) : ∃ L : Module.Dual ℝ V, ∀ v, fderiv ℝ f x v = L (fderiv ℝ F x v) := by
  obtain ⟨L,a,t,b⟩ := h.exists_linear_map_of_hasStrictFDerivAt (u.hasStrictFDerivAt one_ne_zero) (c.hasStrictFDerivAt one_ne_zero)
  have e : a≠0 := by
    intro k; subst a; apply t; refine Prod.ext ?_ rfl; ext y
    obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp r y;simpa using b v
  refine ⟨(-a⁻¹) • L,fun v => ?_⟩
  have k := b v; simp only [LinearMap.smul_apply,smul_eq_mul] at k ⊢; field_simp;linear_combination k

-- 549:32-43 Use the minus sign, n primal coordinates and m multipliers. Fixing the dual variable gives the scalar function of the primal point.
def p549_l32 (f : E → ℝ) (F : E → V) (L : Module.Dual ℝ V) (x : E) := f x - L (F x)

-- 549:44-550:8 Stationarity in every primal direction gives df=L∘DF, and in every dual direction requires feasibility.
theorem p549_l44 (d : DifferentiableAt ℝ f x) (u : DifferentiableAt ℝ F x) (L : Module.Dual ℝ V) :
    HasFDerivAt (p549_l32 f F L) (fderiv ℝ f x-L.toContinuousLinearMap.comp (fderiv ℝ F x)) x ∧
    (∀ M : Module.Dual ℝ V, HasDerivAt (fun t : ℝ => p549_l32 f F (L+t • M) x) (-M (F x)) 0) ∧
    ((∀ M : Module.Dual ℝ V, -M (F x)=0) ↔ F x=0) := by
  refine ⟨d.hasFDerivAt.sub (L.toContinuousLinearMap.hasFDerivAt.comp x u.hasFDerivAt),fun M => ?_,?_⟩
  · simpa [p549_l32,sub_add_eq_sub_sub] using (((hasDerivAt_id' (0:ℝ)).mul_const (M (F x))).const_sub (f x-L (F x)))
  · simp only [neg_eq_zero]; exact Module.forall_dual_apply_eq_zero_iff ℝ _

-- 550:9-16 Independence of constraint rows makes the representation of df unique.
theorem p550_l09 (A : E →L[ℝ] V) (r : A.range=⊤) (L M : Module.Dual ℝ V) (e : ∀ v, L (A v)=M (A v)) : L=M := by
  ext y; obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp r y; exact e v

-- 550:17-24 Negating the dual variable exchanges the plus and minus sign conventions.
theorem p550_l17 (L : Module.Dual ℝ V) : p549_l32 f F (-L) x=f x+L (F x) := by simp [p549_l32]

-- 550:25-80 On the unit sphere a constrained local extremum of a symmetric quadratic form satisfies the eigenvector equation.
theorem example_8_7_9 (A : Point n →L[ℝ] Point n) (a : IsSelfAdjoint A) (v : Point n) (u : ‖v‖=1)
    (h : IsLocalExtrOn A.reApplyInnerSelf (sphere 0 1) v) : A v = A.rayleighQuotient v • v :=
  a.eq_smul_self_of_isLocalExtrOn_real (by rwa [u])

-- 551:4-21 Contract with the unit vector: the Lagrange multiplier equals the value of the form.
theorem p551_l04 (A : Point n →L[ℝ] Point n) (v : Point n) (l : ℝ) (h : A v=l • v) (u : ‖v‖=1) : ⟪A v,v⟫=l := by
  rw [h,real_inner_smul_left,real_inner_self_eq_norm_sq,u]; ring

-- 551:22-29 The upper and lower Rayleigh values are real eigenvalues in nonzero finite dimension.
theorem p551_l22 [Nontrivial (Point n)] (A : Point n →ₗ[ℝ] Point n) (a : A.IsSymmetric) :
    Module.End.HasEigenvalue A (⨆ x : {v : Point n // v ≠ 0}, ⟪A x.val,x.val⟫ / ‖x.val‖^2) ∧
    Module.End.HasEigenvalue A (⨅ x : {v : Point n // v ≠ 0}, ⟪A x.val,x.val⟫ / ‖x.val‖^2) :=
  ⟨a.hasEigenvalue_iSup_of_finiteDimensional,a.hasEigenvalue_iInf_of_finiteDimensional⟩

-- 551:30-52 Scale a unit eigenvector by the reciprocal square root of a positive eigenvalue to get a unit quadric point at squared distance 1/λ.
theorem p551_l30 (A : Point n →L[ℝ] Point n) (v : Point n) (l : ℝ) (h : A v=l • v) (u : ‖v‖=1) (a : 0<l) :
    let t := (√l)⁻¹ • v
    ⟪A t,t⟫=1 ∧ ‖t‖^2=1/l := by
  dsimp; rw [map_smul,real_inner_smul_left,real_inner_smul_right,p551_l04 _ _ _ h u,norm_smul,Real.norm_eq_abs,u,mul_one]
  simp [← mul_assoc,← sq,inv_pow,sq_abs,Real.sq_sqrt a.le,a.ne',one_div]

-- 551:53-552:14 At the middle eigenvector the sections toward the smaller and larger eigenvalues give opposite changes, despite stationarity.
theorem p551_l53 (a b c s t : ℝ) (h : a<b) (k : b<c) (e : s^2+t^2=1) (u : s≠0) : a*s^2+b*t^2 < b ∧ b < c*s^2+b*t^2 := by
  have d : t^2=1-s^2 := by linarith
  rw [d]; constructor <;> nlinarith [mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero u),mul_pos (sub_pos.mpr k) (sq_pos_of_ne_zero u)]

-- 552:15-25 If one feasible velocity crosses the level transversely there is no local extremum on the constraint.
theorem figure_8_11_a (c : DifferentiableAt ℝ f x) (γ : ℝ → E) (v : E) (z : γ 0=x) (d : HasDerivAt γ v 0)
    (s : ∀ᶠ t in 𝓝 0, γ t∈S) (e : fderiv ℝ f x v ≠ 0) : ¬IsLocalExtrOn f S x := fun h => e (theorem_8_7_1 h c γ v z d s)

-- 552:26-27 A tangent parabola gives a restricted strict maximum of the height at zero.
theorem figure_8_11_b : HasDerivAt (fun x : ℝ => -x^2) 0 0 ∧ ∀ x : ℝ, x ≠ 0 → -x^2 < 0 :=
  ⟨by simpa [Pi.neg_def,Pi.pow_def] using ((hasDerivAt_id' (0:ℝ)).pow 2).neg,fun _ h => neg_neg_of_pos (sq_pos_of_ne_zero h)⟩

-- 552:28-553:6 The height on y=x³ has horizontal tangent but no extremum, although the ambient height differential is nonzero.
theorem figure_8_12 : HasDerivAt (fun x : ℝ => x^3) 0 0 ∧ ¬IsLocalExtr (fun x : ℝ => x^3) 0 ∧
    HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,0) ∧ (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1)≠0 :=
  ⟨by simpa [Pi.pow_def] using (hasDerivAt_id' (0:ℝ)).pow 3,Chapter05.example_5_4_2.2.2,hasFDerivAt_snd,one_ne_zero⟩

abbrev IsoperimetricRectangle := @p546_l53
abbrev FreeSideFailure := @p547_l09_obstruction
abbrev ConstrainedProblem := @p547_l18
abbrev StrictConstrainedExtremum := @p547_l44
abbrev RelativeNeighborhood := @p547_l50
abbrev TangencyNecessary := @theorem_8_7_1
abbrev RestrictExtremum := @p548_l13
abbrev NecessaryKernelInclusion := @p548_l20
abbrev LagrangeMultiplier := @p549_l23
abbrev Lagrangian := @p549_l32
abbrev LagrangeEquations := @p549_l44
abbrev UniqueMultipliers := @p550_l09
abbrev MultiplierSign := @p550_l17
abbrev RayleighStationary := @example_8_7_9
abbrev RayleighValue := @p551_l04
abbrev ExtremeEigenvalues := @p551_l22
abbrev AxisReciprocal := @p551_l30
abbrev MiddleRayleighDirection := @p551_l53
abbrev TransverseExclusion := @figure_8_11_a
abbrev TangentMaximum := @figure_8_11_b
abbrev CubicLevelContact := @figure_8_12

end
end Zorich.MathematicalAnalysis1.Chapter08
