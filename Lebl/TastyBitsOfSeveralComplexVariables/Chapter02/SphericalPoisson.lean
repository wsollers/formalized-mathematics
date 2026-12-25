import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscTests
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poisson's formula on real balls

The assertion on p. 80 follows the planar Dirichlet problem. We use
normalized surface measure on the unit sphere and transfer the result
to an arbitrary ball by translation and dilation. The proof follows
the harmonicity and approximate identity steps in Exercises 2.4.4–6.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Function InnerProductSpace Filter Metric MeasureTheory
open scoped Pointwise Topology ContDiff RealInnerProductSpace
namespace Spherical
abbrev Boundary (E : Type) [NormedAddCommGroup E] := sphere (0:E) 1

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private def exponent (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : ℝ :=
  -(Module.finrank ℝ X : ℝ) / 2

/-- In dimension d the Poisson density is (1-‖x‖²)/‖x-y‖ᵈ. -/
def kernel (x y : X) : ℝ := (1-‖x‖^2) * (‖x-y‖^2) ^ exponent X

omit [InnerProductSpace ℝ X] in
private lemma away {x : X} (hx : x ∈ ball (0:X) 1) (y : Boundary X) : x - y ≠ 0 := by
  intro e
  exact (mem_ball.mp hx).ne (sub_eq_zero.mp e ▸ mem_sphere.mp y.property)

private lemma smoothKernel {x : X} (hx : x ∈ ball (0:X) 1) (y : Boundary X) :
    ContDiffAt ℝ ∞ (fun p : X × X => kernel p.1 p.2) (x,(y:X)) := by
  unfold kernel
  exact (contDiffAt_const.sub (contDiffAt_fst.norm_sq (𝕜 := ℝ))).mul
    (((contDiffAt_fst.sub contDiffAt_snd).norm_sq (𝕜 := ℝ)).rpow_const_of_ne
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (away hx y))))

-- Along each unit vector v we take two ordinary derivatives.
lemma lineSecond {f : X → ℝ} {x : X} (reg : ContDiffAt ℝ 2 f x) (v : X) :
    deriv (deriv (fun t : ℝ => f (x+t • v))) 0 = p058_l58 f x v v := by
  let line (t : ℝ) := x+t • v
  have zero : line 0 = x := by simp [line]
  have velocity (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id' t).smul_const v).const_add x
  have near : Tendsto line (𝓝 0) (𝓝 x) := zero ▸ (velocity 0).continuousAt
  have eq : deriv (f ∘ line) =ᶠ[𝓝 0] fun t => fderiv ℝ f (line t) v := by
    filter_upwards [near.eventually (reg.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (velocity t)).deriv
  have grad : ContDiffAt ℝ 1 (fderiv ℝ f) (line 0) := zero ▸ reg.fderiv_right (by norm_num)
  have d := grad.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 (velocity 0)
  exact eq.deriv_eq.trans (by simpa [p058_l58,zero,comp_def] using
    (d.clm_apply (hasDerivAt_const 0 v)).deriv)

private lemma secondKernel {x : X} (hx : x ∈ ball (0:X) 1)
    (y : Boundary X) {v : X} (unit : ‖v‖ = 1) :
    p058_l58 (fun w : X => kernel w y) x v v =
      (‖x-y‖^2)^(exponent X-2) * ((-2 * (‖x-y‖^2)^2 +
        2*(1-‖x‖^2)*exponent X*‖x-y‖^2) -
        8 * exponent X * ‖x-y‖^2 * (⟪x,v⟫*⟪v,x-y⟫) +
        4 * (1-‖x‖^2)*exponent X*(exponent X-1) * (⟪x-y,v⟫*⟪v,x-y⟫)) := by
  have regular : ContDiffAt ℝ 2 (fun w : X => kernel w y) x :=
    ((smoothKernel hx y).of_le (WithTop.coe_le_coe.mpr le_top)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  rw [← lineSecond regular]
  let a (t : ℝ) := x+t • v
  let b (t : ℝ) := a t - y
  have da (t : ℝ) : HasDerivAt a v t := by
    simpa [a] using ((hasDerivAt_id' t).smul_const v).const_add x
  have db (t : ℝ) : HasDerivAt b v t := (da t).sub_const _
  have nz : 0 < ‖b 0‖^2 := by
    simpa [b,a] using pow_pos (norm_pos_iff.mpr (away hx y)) 2
  let p := exponent X
  have derivative : deriv (fun t => kernel (a t) y) =ᶠ[𝓝 0] fun t =>
      -(2*⟪a t,v⟫)*(‖b t‖^2)^p + (1-‖a t‖^2)*(2*⟪b t,v⟫*p*(‖b t‖^2)^(p-1)) := by
    filter_upwards [(db 0).norm_sq.continuousAt.eventually_ne nz.ne'] with t ht
    exact (((da t).norm_sq.const_sub 1).mul ((db t).norm_sq.rpow_const (Or.inl ht))).deriv
  have h := ((((da 0).inner ℝ (hasDerivAt_const 0 v)).const_mul 2).neg.mul
    ((db 0).norm_sq.rpow_const (p := p) (Or.inl nz.ne'))).add
    (((da 0).norm_sq.const_sub 1).mul
      (((((db 0).inner ℝ (hasDerivAt_const 0 v)).const_mul 2).mul_const p).mul
        ((db 0).norm_sq.rpow_const (p := p-1) (Or.inl nz.ne'))))
  refine derivative.deriv_eq.trans (h.deriv.trans ?_)
  have ne : 0 < ‖x-y‖^2 := pow_pos (norm_pos_iff.mpr (away hx y)) 2
  have first : (‖x-y‖^2)^(p-1) = (‖x-y‖^2)^(p-2) * ‖x-y‖^2 := by
    rw [← Real.rpow_add_one ne.ne',show p-2+1 = p-1 by ring]
  have orig : (‖x-y‖^2)^p = (‖x-y‖^2)^(p-1) * ‖x-y‖^2 := by
    rw [← Real.rpow_add_one ne.ne',sub_add_cancel]
  simp only [Pi.neg_apply,Pi.mul_apply,a,b,zero_smul,add_zero,inner_zero_right,zero_add,
    real_inner_self_eq_norm_sq,
    unit,one_pow,show p-1-1 = p-2 by ring,orig,first,real_inner_comm v (x-y)]
  unfold p
  ring

variable [FiniteDimensional ℝ X]

-- Summing the second derivatives in an orthonormal basis leaves
-- only inner products of x and x-y. The identity ‖y‖ = 1 and
-- the exponent -d/2 give exact cancellation.
private lemma traceKernel {x : X} (hx : x ∈ ball (0:X) 1) (y : Boundary X) :
    Laplacian.laplacian (fun w : X => kernel w y) x = 0 := by
  let b := stdOrthonormalBasis ℝ X
  rw [p078_l48 b]
  simp_rw [secondKernel hx y (b.orthonormal.1 _)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    ← Finset.mul_sum,← Finset.mul_sum,b.sum_inner_mul_inner,b.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq,inner_sub_right,real_inner_self_eq_norm_sq,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have unit : ‖(y:X)‖ = 1 := by simp [Boundary]
  rw [norm_sub_sq_real,unit]
  unfold exponent
  ring

section Integral
variable [MeasurableSpace X] [BorelSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure (Boundary X)} [IsFiniteMeasure μ] {b : Boundary X → ℝ}

-- Differentiate only the first variable. The boundary weight is
-- merely continuous, so keep it outside the differentiated function.
private def Regular (F : X × X → E) :=
  ∀ x ∈ ball (0:X) 1, ∀ y : Boundary X, ContDiffAt ℝ ∞ F (x,(y:X))

private def dx (F : X × X → E) (p : X × X) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X X)

private def avg (μ : Measure (Boundary X)) (b : Boundary X → ℝ)
    (F : X × X → E) (x : X) := ∫ y, b y • F (x,(y:X)) ∂μ

variable {F : X × X → E} {x : X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma Regular.next (reg : Regular F) : Regular (dx F) := by
  intro x hx y
  exact ((reg x hx y).fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_comp contDiffAt_const

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma Regular.slice (reg : Regular F) (hx : x ∈ ball (0:X) 1) (y : Boundary X) :
    HasFDerivAt (fun t : X => F (t,y)) (dx F (x,y)) x :=
  ((reg x hx y).differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (y:X) x))

private lemma Regular.integrable (reg : Regular F) (hb : Continuous b)
    (hx : x ∈ ball (0:X) 1) : Integrable (fun y => b y • F (x,(y:X))) μ := by
  haveI : CompactSpace (Boundary X) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have c : Continuous (fun y : Boundary X => F (x,(y:X))) :=
    continuous_iff_continuousAt.mpr fun y =>
      (reg x hx y).continuousAt.tendsto.comp
        ((continuousAt_const (y := x)).prodMk (continuous_subtype_val.continuousAt (x := y)))
  exact (hb.smul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- On the product of a smaller closed ball and the sphere the
-- derivative is uniformly bounded. This justifies differentiation
-- under the integral, also when the integrand itself is a derivative.
private lemma Regular.integral (reg : Regular F) (hb : Continuous b)
    (hx : x ∈ ball (0:X) 1) :
    HasFDerivAt (avg μ b F) (avg μ b (dx F) x) x := by
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have compact : IsCompact (closedBall x r ×ˢ (univ : Set (Boundary X))) := by
    haveI : CompactSpace (Boundary X) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact (isCompact_closedBall ..).prod isCompact_univ
  have cont : ContinuousOn (fun p : X × Boundary X => b p.2 • dx F (p.1,p.2))
      (closedBall x r ×ˢ univ) := by
    apply (hb.comp continuous_snd).continuousOn.smul
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact (reg.next p.1 (sub hp.1) p.2).continuousAt.tendsto.comp
      ((continuousAt_fst (p := p)).prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))
  obtain ⟨M,le⟩ := compact.exists_bound_of_continuousOn cont
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M)
    (F := fun x y => b y • F (x,(y:X))) (F' := fun x y => b y • dx F (x,(y:X)))
    (closedBall_mem_nhds x pos)
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).mono fun t ht =>
      (reg.integrable (μ := μ) hb ht).aestronglyMeasurable)
    (reg.integrable hb hx) (reg.next.integrable (μ := μ) hb hx).aestronglyMeasurable
    (Eventually.of_forall fun y t ht => le (t,y) ⟨ht,mem_univ _⟩) (integrable_const _)
    (Eventually.of_forall fun y t ht => (reg.slice (sub ht) y).const_smul (b y))

private lemma Regular.second (reg : Regular F) (hb : Continuous b)
    (hx : x ∈ ball (0:X) 1) :
    fderiv ℝ (fderiv ℝ (avg μ b F)) x = avg μ b (dx (dx F)) x := by
  have e : fderiv ℝ (avg μ b F) =ᶠ[𝓝 x] avg μ b (dx F) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with w hw
    exact (reg.integral hb hw).fderiv
  exact (e.fderiv_eq (𝕜 := ℝ)).trans (reg.next.integral hb hx).fderiv

private lemma Regular.contDiff (reg : Regular F) (hb : Continuous b)
    (hx : x ∈ ball (0:X) 1) : ContDiffAt ℝ 2 (avg μ b F) x := by
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨avg μ b (dx F),⟨_,isOpen_ball.mem_nhds hx,fun y hy => reg.integral hb hy⟩,?_⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  refine ⟨avg μ b (dx (dx F)),⟨_,isOpen_ball.mem_nhds hx,fun y hy => reg.next.integral hb hy⟩,?_⟩
  exact contDiffAt_zero.mpr ⟨_,isOpen_ball.mem_nhds hx, fun t ht =>
    (reg.next.next.integral hb ht).continuousAt.continuousWithinAt⟩

private def K (p : X × X) : ℝ := kernel p.1 p.2

-- Both derivatives pass under the integral. The trace is a finite
-- sum, so the pointwise cancellation above proves harmonicity.
private lemma averageHarmonic (hb : Continuous b) :
    HarmonicOnNhd (avg μ b K) (ball (0:X) 1) := by
  have reg : Regular (K (X := X)) := fun _ h => smoothKernel h
  intro x hx
  refine ⟨reg.contDiff hb hx,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with w hw
  let basis := stdOrthonormalBasis ℝ X
  rw [p078_l48 basis]
  have eq (y : Boundary X) :
      dx (dx K) (w,(y:X)) = p058_l58 (fun t : X => kernel t y) w := by
    have id : fderiv ℝ (fun t : X => kernel t y) =ᶠ[𝓝 w] fun t => dx K (t,(y:X)) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      exact (reg.slice ht y).fderiv
    exact ((id.fderiv_eq (𝕜 := ℝ)).trans (reg.next.slice hw y).fderiv).symm
  have integrable := reg.next.next.integrable (μ := μ) hb hw
  have diag (i) : Integrable
      (fun y => (b y • dx (dx K) (w,(y:X))) (basis i) (basis i)) μ :=
    (integrable.apply_continuousLinearMap (basis i)).apply_continuousLinearMap (basis i)
  simp only [p058_l58,reg.second hb hw]
  unfold avg
  simp_rw [ContinuousLinearMap.integral_apply integrable]
  simp_rw [ContinuousLinearMap.integral_apply (integrable.apply_continuousLinearMap _)]
  rw [← integral_finsetSum _ (fun i _ => diag i)]
  have zero (y : Boundary X) :
      ∑ i, (b y • dx (dx K) (w,(y:X))) (basis i) (basis i) = 0 := by
    simp only [eq,smul_apply,← Finset.smul_sum,
      ← p078_l48,traceKernel hw,smul_zero]
  simp only [zero,integral_zero,Pi.zero_apply]
end Integral

variable [Nontrivial X]

-- The same perturbation proves the weak maximum principle on arbitrary
-- bounded open sets in the construction of the Poisson density in §5.3.
lemma noLocalMaxPerturbation {f : X → ℝ} {z : X} (harm : HarmonicAt f z)
    {δ : ℝ} (pos : 0 < δ) : ¬ IsLocalMax (fun y => f y + δ * ‖y‖^2) z := by
  let g (y : X) := f y + δ * ‖y‖^2
  have smooth : ContDiffAt ℝ 2 g z :=
    harm.1.add (contDiffAt_const.mul (contDiffAt_id.norm_sq (𝕜 := ℝ)))
  intro localMax
  have negative (v : X) (unit : ‖v‖ = 1) : p058_l58 f z v v < 0 := by
    let L (t : ℝ) := z+t • v
    have origin : L 0 = z := by simp [L]
    have speed (t : ℝ) : HasDerivAt L v t := by
      simpa [L] using ((hasDerivAt_id' t).smul_const v).const_add z
    have top : IsLocalMax (g ∘ L) 0 :=
      IsLocalMax.comp_continuous (by rwa [origin]) (speed 0).continuousAt
    have regular : ContDiffAt ℝ 2 (f ∘ L) 0 :=
      (show ContDiffAt ℝ 2 f (L 0) by rw [origin]; exact harm.1).comp _
        (by unfold L; fun_prop)
    have first : deriv (g ∘ L) =ᶠ[𝓝 0] fun t => deriv (f ∘ L) t + δ * (2 * ⟪L t,v⟫) := by
      filter_upwards [regular.eventually (by simp)] with t ht
      exact ((ht.differentiableAt (by norm_num)).hasDerivAt.add
        ((speed t).norm_sq.const_mul δ)).deriv
    have d : DifferentiableAt ℝ (deriv (f ∘ L)) 0 :=
      (regular.derivWithin (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt_one
    have twice : deriv (deriv (g ∘ L)) 0 = p058_l58 f z v v + δ * 2 := by
      refine first.deriv_eq.trans ?_
      have h := (d.hasDerivAt.add
        ((((speed 0).inner ℝ (hasDerivAt_const 0 v)).const_mul 2).const_mul δ)).deriv
      have second : deriv (deriv (f ∘ L)) 0 = p058_l58 f z v v :=
        lineSecond harm.1 v
      simpa [second,real_inner_self_eq_norm_sq,unit] using! h
    by_contra! nonneg
    have positive : 0 < deriv (deriv (g ∘ L)) 0 := by linarith
    have cont : ContinuousAt (g ∘ L) 0 :=
      (show ContinuousAt g (L 0) by rw [origin]; exact smooth.continuousAt).comp
        (speed 0).continuousAt
    have bottom := isLocalMin_of_deriv_deriv_pos positive top.deriv_eq_zero cont
    have constant : g ∘ L =ᶠ[𝓝 0] fun _ => g (L 0) :=
      (top.and bottom).mono fun _ h => le_antisymm h.1 h.2
    exact positive.ne' (by simpa using constant.deriv.deriv_eq)
  let basis := stdOrthonormalBasis ℝ X
  haveI : Nonempty (Fin (Module.finrank ℝ X)) := Fin.pos_iff_nonempty.mp (Module.finrank_pos)
  have trace := harm.2.self_of_nhds
  rw [p078_l48 basis] at trace
  exact (Finset.sum_neg (s := Finset.univ) (fun i _ => negative (basis i) (basis.norm_eq_one i))
    Finset.univ_nonempty).ne trace

-- A radial harmonic function is constant. Compare its value at
-- the origin with the common boundary value on each smaller ball.
private lemma radialLower {f : X → ℝ} (harm : HarmonicOnNhd f (ball 0 1))
    (radial : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {x : X} (hx : x ∈ ball (0:X) 1) :
    f 0 ≤ f x := by
  by_contra! bad
  let δ := (f 0 - f x)/2
  have pos : 0 < δ := by unfold δ; linarith
  let g (y : X) := f y + δ * ‖y‖^2
  have sub : closedBall (0:X) ‖x‖ ⊆ ball 0 1 := closedBall_subset_ball (mem_ball_zero_iff.mp hx)
  have smooth (y) (hy : y ∈ closedBall (0:X) ‖x‖) : ContDiffAt ℝ 2 g y :=
    (harm y (sub hy)).1.add (contDiffAt_const.mul (contDiffAt_id.norm_sq (𝕜 := ℝ)))
  have center : (0:X) ∈ closedBall (0:X) ‖x‖ := mem_closedBall_self (norm_nonneg _)
  obtain ⟨z,hz,maximum⟩ := (isCompact_closedBall (0:X) ‖x‖).exists_isMaxOn ⟨_,center⟩
    (show ContinuousOn g _ from fun y hy => (smooth y hy).continuousAt.continuousWithinAt)
  have interior : z ∈ ball (0:X) ‖x‖ := by
    rcases (mem_closedBall.mp hz).lt_or_eq with inside|edge
    · exact mem_ball.mpr inside
    rw [dist_zero_right] at edge
    have cmp : g 0 ≤ g z := maximum center
    simp only [g,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,add_zero,radial z x edge,edge] at cmp
    have small : ‖x‖^2 < 1 := by nlinarith [mem_ball_zero_iff.mp hx,norm_nonneg x]
    have le := mul_lt_mul_of_pos_left small pos
    unfold δ at le cmp
    linarith
  have localMax := maximum.isLocalMax (closedBall_mem_nhds_of_mem interior)
  exact noLocalMaxPerturbation (harm z (sub hz)) pos localMax

variable [MeasurableSpace X] [BorelSpace X]

-- Surface measure divided by the area of the sphere.
def surface (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] : Measure (Boundary X) :=
  let σ := (volume : Measure X).toSphere
  (σ univ)⁻¹ • σ

instance probability : IsProbabilityMeasure (surface X) := by
  constructor
  have nz : (volume : Measure X).toSphere univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)
  simp only [surface,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel nz (measure_ne_top _ _)

-- Orthogonal maps preserve the volumes of the sectors used to
-- define surface measure and therefore also preserve that measure.
omit [Nontrivial X] in
private lemma rotate (L : X ≃ₗᵢ[ℝ] X) :
    ∃ T : Boundary X → Boundary X, MeasurePreserving T (surface X) (surface X) ∧
      ∀ y, (T y : X) = L (y:X) := by
  let T (y : Boundary X) : Boundary X := ⟨L (y:X),by simp [Boundary]⟩
  have measurable : Measurable T :=
    (L.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  refine ⟨T,⟨measurable,?_⟩,fun _ => rfl⟩
  ext s hs
  rw [Measure.map_apply measurable hs]
  simp only [surface,Measure.smul_apply,Measure.toSphere_apply' _ (measurable hs),
    Measure.toSphere_apply' _ hs]
  have sets : Ioo (0:ℝ) 1 • (Subtype.val '' (T ⁻¹' s)) =
      L ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext v
    constructor
    · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨t,ht,_,⟨T y,hy,rfl⟩,(map_smul L t (y:X)).symm⟩
    rintro ⟨t,ht,_,⟨y,hy,rfl⟩,eq⟩
    let z : Boundary X := ⟨L.symm (y:X),by simp [Boundary]⟩
    have back : T z = y := Subtype.ext (L.apply_symm_apply (y:X))
    refine ⟨t,ht,_,⟨z,show T z ∈ s from back.symm ▸ hy,rfl⟩,L.injective ?_⟩
    rw [map_smul,show L (z:X) = (y:X) from L.apply_symm_apply _]
    exact eq
  rw [sets,L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]

-- Orthogonal invariance makes the mass radial. Harmonicity and
-- the value at zero then give mass one on the open ball.
private lemma mass {x : X} (hx : x ∈ ball (0:X) 1) :
    ∫ y : Boundary X, kernel x y ∂surface X = 1 := by
  let F (z : X) := ∫ y : Boundary X, kernel z y ∂surface X
  have harm : HarmonicOnNhd F (ball (0:X) 1) := by
    have eq : F = avg (surface X) (fun _ => 1) K := by
      funext w; simp only [F,avg,K,one_smul]
    rw [eq]
    exact averageHarmonic continuous_const
  have radial (u v : X) (e : ‖u‖ = ‖v‖) : F u = F v := by
    let L := (ℝ ∙ (u-v))ᗮ.reflection
    have swap : L u = v := Submodule.reflection_sub e
    obtain ⟨T,preserves,action⟩ := rotate L
    have c : Measurable (fun y : Boundary X => kernel v y) := by
      unfold kernel
      fun_prop
    unfold F
    calc
      _ = ∫ y : Boundary X, kernel v (T y) ∂surface X := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change kernel u (y:X) = kernel v (T y:X)
        rw [action,← swap]
        simp only [kernel,← map_sub,L.norm_map]
      _ = ∫ y : Boundary X, kernel v y ∂(surface X).map T :=
        (integral_map preserves.measurable.aemeasurable c.aestronglyMeasurable).symm
      _ = _ := by rw [preserves.map_eq]
  have origin : F 0 = 1 := by
    have value (y : Boundary X) : kernel (0:X) y = 1 := by simp [kernel,Boundary]
    simp [F,value]
  exact (le_antisymm (neg_le_neg_iff.mp (radialLower harm.neg
    (fun u v h => congrArg Neg.neg (radial u v h)) hx)) (radialLower harm radial hx)).trans origin

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
private lemma positive {x : X} (hx : x ∈ ball (0:X) 1) (y : Boundary X) : 0 < kernel x y := by
  have numerator : 0 < 1 - ‖x‖^2 := by nlinarith [mem_ball_zero_iff.mp hx,norm_nonneg x]
  exact mul_pos numerator (Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.mpr (away hx y)) 2) _)

private lemma integralKernel {x : X} (hx : x ∈ ball (0:X) 1) :
    Integrable (fun y : Boundary X => kernel x y) (surface X) := by
  have reg : Regular (K (X := X)) := fun _ h => smoothKernel h
  simpa only [one_smul,K] using reg.integrable (μ := surface X)
    (b := fun _ => 1) continuous_const hx

open Classical in
def extension (b : X → ℝ) (x : X) :=
  if x ∈ ball (0:X) 1 then ∫ y : Boundary X, b y * kernel x y ∂surface X else b x

-- Near p use continuity of the boundary data. On the remaining
-- part of the sphere the denominator stays away from zero, so the
-- numerator forces uniform decay even for a nonradial approach.
private lemma approaches {b : X → ℝ} (cont : ContinuousOn b (Boundary X)) {p : X}
    (hp : p ∈ Boundary X) : Tendsto (extension b) (𝓝[ball 0 1] p) (𝓝 (b p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨δ,small,near⟩ := Metric.continuousWithinAt_iff.mp (cont p hp) (ε/2) (half_pos pos)
  obtain ⟨M,le⟩ := (isCompact_sphere (0:X) 1).exists_bound_of_continuousOn
    (cont.sub (continuousOn_const (c := b p)))
  have nonneg : 0 ≤ M := (norm_nonneg _).trans (le p hp)
  let C := ((δ/2)^2)^exponent X
  have cp : 0 < C := by unfold C; positivity
  have zero : Tendsto (fun x : X => M * ((1 - ‖x‖^2)*C)) (𝓝 p) (𝓝 0) := by
    have c : Continuous (fun x : X => M * ((1 - ‖x‖^2)*C)) := by fun_prop
    simpa [mem_sphere_zero_iff_norm.mp hp] using c.tendsto p
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos small)),
    mem_nhdsWithin_of_mem_nhds (zero.eventually (gt_mem_nhds (half_pos pos)))] with x hx close low
  have num : 0 < 1 - ‖x‖^2 := by nlinarith [mem_ball_zero_iff.mp hx,norm_nonneg x]
  let error := M * ((1 - ‖x‖^2)*C)
  have total : error < ε/2 := low
  have bound (y : Boundary X) :
      ‖b y * kernel x y - b p * kernel x y‖ ≤ ε/2 * kernel x y + error := by
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg (positive hx y).le]
    by_cases h : dist (y:X) p < δ
    · have closeValue : ‖b y - b p‖ < ε/2 := by
        rw [← dist_eq_norm]; exact near y.property h
      exact (mul_le_mul_of_nonneg_right closeValue.le (positive hx y).le).trans
        (le_add_of_nonneg_right (by unfold error; positivity))
    have far : δ/2 ≤ ‖x-(y:X)‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle (y:X) x p,dist_comm x (y:X),mem_ball.mp close]
    have smallKernel : kernel x y ≤ (1 - ‖x‖^2)*C := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by positivity) (pow_le_pow_left₀ (half_pos small).le far 2) ?_) num.le
      unfold exponent
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    exact (mul_le_mul (le y y.property) smallKernel (positive hx y).le nonneg).trans
      (le_add_of_nonneg_left (mul_nonneg (half_pos pos).le (positive hx y).le))
  have weights := integralKernel hx
  have reg : Regular (K (X := X)) := fun _ h => smoothKernel h
  have data : Integrable (fun y : Boundary X => b y * kernel x y) (surface X) :=
    reg.integrable (continuousOn_iff_continuous_restrict.mp cont) hx
  have comparison := norm_integral_le_of_norm_le
    ((weights.const_mul (ε/2)).add (integrable_const error)) (Eventually.of_forall bound)
  simp only [Pi.add_apply] at comparison
  rw [integral_sub data (weights.const_mul _),integral_const_mul,mass hx,mul_one,
    integral_add (weights.const_mul _) (integrable_const _),integral_const_mul,mass hx,
    mul_one,integral_const,probReal_univ,one_smul] at comparison
  rw [extension,if_pos hx,dist_eq_norm]
  exact comparison.trans_lt (by linarith)

private lemma solution {b : X → ℝ} (cont : ContinuousOn b (Boundary X)) :
    HarmonicOnNhd (extension b) (ball 0 1) ∧
    ContinuousOn (extension b) (closedBall 0 1) ∧ EqOn (extension b) b (Boundary X) := by
  have harm : HarmonicOnNhd (extension b) (ball (0:X) 1) := by
    intro x hx
    have eq : extension b =ᶠ[𝓝 x] avg (surface X) (fun y : Boundary X => b y) K := by
      filter_upwards [isOpen_ball.mem_nhds hx] with w hw
      exact if_pos hw
    exact (harmonicAt_congr_nhds eq).mpr
      (averageHarmonic (continuousOn_iff_continuous_restrict.mp cont) x hx)
  have trace : EqOn (extension b) b (Boundary X) := by
    intro p hp
    exact if_neg (fun h => (mem_ball.mp h).ne (mem_sphere.mp hp))
  refine ⟨harm,?_,trace⟩
  rw [← ball_union_sphere]
  intro p hp
  rcases hp with inside|edge
  · exact (harm p inside).1.continuousAt.continuousWithinAt
  apply ContinuousWithinAt.union
  · change Tendsto (extension b) (𝓝[ball 0 1] p) (𝓝 (extension b p))
    rw [trace edge]
    exact approaches cont edge
  exact (cont p edge).congr_of_mem trace edge

-- Chain rule for a translation and dilation. The two differentiations
-- in the Hessian give the same scalar factor in each direction.
omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] in
private lemma rescale {u : X → ℝ} {a : X} {r : ℝ} (pos : 0 < r)
    (harm : HarmonicOnNhd u (ball 0 1)) :
    HarmonicOnNhd (fun x => u (r⁻¹ • (x-a))) (ball a r) := by
  let P (x : X) := r⁻¹ • (x-a)
  have maps : MapsTo P (ball a r) (ball 0 1) := by
    intro x hx
    unfold P
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,
      inv_mul_lt_iff₀ pos,mul_one,← dist_eq_norm]
    exact hx
  have smooth (x) (hx : x ∈ ball a r) : ContDiffAt ℝ 2 (u ∘ P) x :=
    (harm _ (maps hx)).1.comp x (show ContDiffAt ℝ 2 P x by unfold P; fun_prop)
  intro x hx
  refine ⟨smooth x hx,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with w hw
  have scale (v : X) : p058_l58 (u ∘ P) w v v = (r⁻¹)^2 * p058_l58 u (P w) v v := by
    have eq : (fun t : ℝ => u (P (w+t • v))) =
        (fun t : ℝ => u (P w + t • (r⁻¹ • v))) := by
      funext t
      unfold P
      rw [add_sub_right_comm,smul_add,smul_comm r⁻¹ t]
    rw [← lineSecond (smooth w hw)]
    simp only [comp_apply,eq]
    rw [lineSecond (harm _ (maps hw)).1,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  let basis := stdOrthonormalBasis ℝ X
  change Laplacian.laplacian (u ∘ P) w = 0
  rw [p078_l48 basis]
  simp_rw [scale]
  rw [← Finset.mul_sum,← p078_l48,(harm _ (maps hw)).2.self_of_nhds,Pi.zero_apply,mul_zero]

-- The boundary is parametrized by the unit sphere with normalized
-- surface measure. Only the arguments of the kernel and data change.
def poisson (a : X) (r : ℝ) (b : X → ℝ) (x : X) :=
  extension (fun y => b (a + r • y)) (r⁻¹ • (x-a))

end Spherical

open Spherical in
theorem p080_l52 {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    (a : X) {r : ℝ} (pos : 0 < r) {b : X → ℝ} (cont : ContinuousOn b (sphere a r)) :
    HarmonicOnNhd (poisson a r b) (ball a r) ∧
    ContinuousOn (poisson a r b) (closure (ball a r)) ∧
    EqOn (poisson a r b) b (frontier (ball a r)) ∧
    ∀ x ∈ ball a r,
      (∀ y : Boundary X, 0 < kernel (r⁻¹ • (x-a)) y) ∧
      (∫ y : Boundary X, kernel (r⁻¹ • (x-a)) y ∂surface X) = 1 ∧
      poisson a r b x = ∫ y : Boundary X, b (a + r • (y:X)) * kernel (r⁻¹ • (x-a)) y ∂surface X := by
  let P (x : X) := r⁻¹ • (x-a)
  have maps (x : X) : ‖P x‖ = r⁻¹ * dist x a := by
    simp only [P,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,dist_eq_norm_sub]
  have boundary : ContinuousOn (fun y : X => b (a + r • y)) (Boundary X) := by
    refine cont.comp (show Continuous (fun y : X => a + r • y) by fun_prop).continuousOn ?_
    intro y hy
    rw [mem_sphere,dist_eq_norm_sub,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos pos,mem_sphere_zero_iff_norm.mp hy,mul_one]
  obtain ⟨harm,continuous,trace⟩ := solution boundary
  rw [closure_ball _ pos.ne',frontier_ball _ pos.ne']
  refine ⟨rescale pos harm,continuous.comp (show Continuous P by unfold P; fun_prop).continuousOn ?_,
    ?_,?_⟩
  · intro x hx
    rw [mem_closedBall,dist_zero_right,maps,inv_mul_le_iff₀ pos,mul_one]
    exact hx
  · intro x hx
    have edge : P x ∈ Boundary X := mem_sphere_zero_iff_norm.mpr
      (by rw [maps,mem_sphere.mp hx,inv_mul_cancel₀ pos.ne'])
    have e := trace edge
    simpa only [poisson,P,smul_inv_smul₀ pos.ne',add_sub_cancel] using e
  intro x hx
  have inside : P x ∈ ball (0:X) 1 :=
    mem_ball_zero_iff.mpr (by rw [maps,inv_mul_lt_iff₀ pos,mul_one]; exact hx)
  exact ⟨positive inside,mass inside,if_pos inside⟩
abbrev SphericalPoissonFormula := @p080_l52

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
