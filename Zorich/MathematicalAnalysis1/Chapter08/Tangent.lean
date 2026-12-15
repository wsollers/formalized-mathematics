import Zorich.MathematicalAnalysis1.Chapter08.Surfaces

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff
variable {m n k p : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

-- 541:45-542:10 The affine tangent line is the translation of the span of the nonzero velocity.
theorem p541_l45 (x v y : E) : (∃ t : ℝ, y=x+t • v) ↔ y-x ∈ Submodule.span ℝ {v} := by
  rw [Submodule.mem_span_singleton]; constructor <;> rintro ⟨t,h⟩ <;> exact ⟨t,by rw [h];abel⟩

-- 542:11-44 Graph parametrization has injective differential with identity upper block.
theorem p542_l11 (g : E → V) (x : E) (h : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun t => (t,g t)) ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ g x)) x ∧
    Function.Injective ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ g x)) :=
  ⟨(hasFDerivAt_id x).prodMk h.hasFDerivAt,fun _ _ e => congrArg Prod.fst e⟩

-- 542:45-58 The derivative of y² at zero and at one give different linear terms at displacement one.
theorem p542_l45_obstruction : deriv (fun y : ℝ => y^2) 0 * 1 ≠ deriv (fun y : ℝ => y^2) 1 * 1 := by
  have e (t : ℝ) : deriv (fun y : ℝ => y^2) t = 2*t := by simpa using ((hasDerivAt_id' t).pow 2).deriv
  norm_num [e]

-- 542:45-58 Both graph partials are evaluated at the fixed base point.
abbrev p542_l45_corrected := @p493_l20

-- 542:61-74 Restrict the inverse chart differential to the horizontal k-plane; injectivity is preserved.
theorem p542_l61 (L : (E × V) ≃L[ℝ] (E × V)) : Function.Injective (fun t : E => L (t,0)) :=
  fun _ _ e => congrArg Prod.fst (L.injective e)

-- 543:4-8 For a regular parameter chart at zero the tangent plane is the base point translated by the derivative range.
def definition_8_7_2 (g : E → V) := {z : V | z-g 0 ∈ (fderiv ℝ g 0).range}

-- 543:9-29 The displacement in TSₓ (also TₓS) is a sum of the parameter differential columns; every parameter combination occurs.
theorem p543_l09 (g : Point k → Point n) (z : Point n) : z ∈ definition_8_7_2 g ↔
    ∃ v : Point k, z-g 0 = ∑ i, v i • fderiv ℝ g 0 (p447_l32 i) := by
  have e (v : Point k) : fderiv ℝ g 0 v = ∑ i, v i • fderiv ℝ g 0 (p447_l32 i) := by
    conv_lhs => rw [← p447_l39 v,map_sum]; simp
    simp [p447_l32]
  constructor
  · rintro ⟨v,h⟩; exact ⟨v,h.symm.trans (e v)⟩
  · rintro ⟨v,h⟩; exact ⟨v,(e v).trans h.symm⟩

-- 543:30-55 The local parametrization is u↦(u,f(u)), for the graph supplied by the implicit theorem.
abbrev p543_l30 := @example_8_7_6

-- 544:4-15 Eliminate the identity block in the parametrized tangent equation.
theorem p544_l04 (A : E →L[ℝ] V) (u : E) (v : V) : (u,v) ∈ ((ContinuousLinearMap.id ℝ E).prod A).range ↔ v=A u := by
  constructor
  · rintro ⟨x,e⟩; have k : x=u := congrArg Prod.fst e; exact (congrArg Prod.snd e).symm.trans (congrArg A k)
  · rintro rfl; exact ⟨u,rfl⟩

-- 544:16-34 The derivative graph of the implicit solution is exactly the kernel of the original differential, not merely contained in it.
theorem p544_l16 (F : E × V → V) (q : E × V) (i : (dy F q).IsInvertible) (v : E × V) :
    fderiv ℝ F q v=0 ↔ v.2= (-(dy F q).inverse ∘L dx F q) v.1 := by
  have e : fderiv ℝ F q v = dx F q v.1+dy F q v.2 := by simp [dx,dy,← map_add]
  rw [e]; change _ ↔ v.2 = -((dy F q).inverse (dx F q v.1)); conv_rhs => rw [← map_neg,eq_comm,i.inverse_apply_eq,eq_comm,eq_neg_iff_add_eq_zero]
  rw [add_comm]

-- 544:35-79 The displacement space for n−k independent rows in n coordinates has dimension k.
theorem p544_l35 (A : Point n →L[ℝ] Point m) (h : A.range=⊤) (d : n=m+k) : finrank ℝ A.ker=k := by
  have e := A.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ (Point n) at e
  rw [h,finrank_top,p447_l36,p447_l36] at e; omega

-- 545:4-6 The tangent vectors of a C¹ regular level patch are exactly the velocities of C¹ curve germs in that patch.
theorem proposition_8_7 (F : E × V → V) (q : E × V) (c : ContDiffAt ℝ 1 F q) (i : (dy F q).IsInvertible) (v : E × V) :
    fderiv ℝ F q v=0 ↔ ∃ γ : ℝ → E × V, γ 0=q ∧ ContDiffAt ℝ 1 γ 0 ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, F (γ t)=F q := by
  constructor
  · intro h
    let g := c.implicitFunction one_ne_zero i
    let l := fun t : ℝ => q.1+t • v.1
    have z : l 0=q.1 := by simp [l]
    have a : HasDerivAt l v.1 0 := by simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const v.1).const_add q.1
    have b : ContDiffAt ℝ 1 g (l 0) := by rw [z]; exact c.contDiffAt_implicitFunction one_ne_zero i
    have d : HasFDerivAt g (-(dy F q).inverse ∘L dx F q) (l 0) := by rw [z];exact (c.hasStrictFDerivAt_implicitFunction one_ne_zero i).hasFDerivAt
    refine ⟨fun t => (l t,g (l t)),by simp [z,g,c.implicitFunction_apply_self one_ne_zero i],?_,?_,?_⟩
    · have k : ContDiffAt ℝ 1 l 0 := by unfold l; fun_prop
      exact k.prodMk (b.comp _ k)
    · simpa [← (p544_l16 F q i v).mp h] using a.prodMk (d.comp_hasDerivAt 0 a)
    · exact (show Tendsto l (𝓝 0) (𝓝 q.1) by rw [← z]; exact a.continuousAt).eventually (c.eventually_apply_implicitFunction one_ne_zero i)
  · rintro ⟨γ,rfl,_,a,h⟩
    exact (((c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 a)).unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq h)

-- 545:7-32 Every differentiable path germ in a level has velocity in the kernel, also without a rank assumption.
theorem p545_l07 (F : E → V) (γ : ℝ → E) (v : E) (c : DifferentiableAt ℝ F (γ 0)) (d : HasDerivAt γ v 0)
    (h : ∀ᶠ t in 𝓝 0, F (γ t)=F (γ 0)) : fderiv ℝ F (γ 0) v=0 :=
  (c.hasFDerivAt.comp_hasDerivAt 0 d).unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq h)

-- 545:33-546:42 For an arbitrary surjective differential, lift the line t↦tv through the kernel chart to realize v; no choice of pivot coordinates is needed.
theorem p545_l33 (F : E → V) (x v : E) (c : ContDiffAt ℝ 1 F x) (r : (fderiv ℝ F x).range=⊤) (h : fderiv ℝ F x v=0) :
    ∃ γ : ℝ → E, γ 0=x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, F (γ t)=F x := by
  let D := fderiv ℝ F x
  let w : D.ker := ⟨v,h⟩
  have d := c.hasStrictFDerivAt one_ne_zero
  let g := d.implicitFunction F D r (F x)
  have a : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have b : HasFDerivAt g D.ker.subtypeL ((0:ℝ) • w) := by rw [zero_smul]; exact (d.to_implicitFunction r).hasFDerivAt
  have e : Tendsto (fun t : ℝ => (F x,t • w)) (𝓝 0) (𝓝 (F x,(0:D.ker))) := tendsto_const_nhds.prodMk_nhds (by simpa using a.continuousAt.tendsto)
  exact ⟨fun t => g (t • w),by simp [g,D],by simpa [Function.comp_def,w] using b.comp_hasDerivAt 0 a,e.eventually (d.map_implicitFunction_eq r)⟩

-- 546:35-40 For the graph v=2u, the dependent velocity differs from the free velocity even at the origin.
theorem p546_l39_obstruction : (∀ t : ℝ, 2*t-2*t=0) ∧ HasDerivAt (fun t : ℝ => t) 1 0 ∧
    HasDerivAt (fun t : ℝ => 2*t) 2 0 ∧ (1:ℝ)≠2 := by
  exact ⟨fun _ => sub_self _,hasDerivAt_id' _,by simpa using (hasDerivAt_id' (0:ℝ)).const_mul 2,by norm_num⟩

abbrev DistinctVelocityBlocks := @p546_l39_obstruction
abbrev TangentLine := @p541_l45
abbrev GraphDerivativeRank := @p542_l11
abbrev VaryingOrdinate := @p542_l45_obstruction
abbrev FixedGraphDerivative := @p542_l45_corrected
abbrev RestrictChartInjection := @p542_l61
abbrev ParametricTangent := @definition_8_7_2
abbrev TangentCoordinates := @p543_l09
abbrev LevelParametrization := @p543_l30
abbrev TangentGraphKernel := @p544_l04
abbrev TangentLevelKernel := @p544_l16
abbrev TangentDimension := @p544_l35
abbrev TangentVelocities := @proposition_8_7
abbrev CurveInKernel := @p545_l07
abbrev LiftKernelLine := @p545_l33

end
end Zorich.MathematicalAnalysis1.Chapter08
