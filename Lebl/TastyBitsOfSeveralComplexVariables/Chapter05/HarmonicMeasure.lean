import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.NormalGraph
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.SphericalPoisson
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Harmonic measure and exterior spheres

Lebl states harmonic reproduction on p. 165 without supplying the
Dirichlet theory. This is the first part of a supplied proof.

The smooth defining functions give a uniform exterior sphere radius.
The exterior Poisson kernel with its pole on a smaller concentric
sphere will control the harmonic measure of small boundary caps.

Evaluation of real harmonic data is a contraction in the supremum norm
by the maximum principle. Extend that functional without increasing
its norm. Its value on constants makes it positive. Riesz–Markov then
represents it by a finite measure on the boundary.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior
open Chapter02 InnerProductSpace Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable {U : Set X} {x : X}

-- A unit outward normal v at p with a quadratic upper support estimate.
def chartBound (U : Set X) (B : ℝ) (p : X) : Prop :=
  ∃ v : X, ‖v‖ = 1 ∧ ∀ z ∈ closure U, ⟪v, z-p⟫ ≤ B*‖z-p‖^2

-- A Lipschitz bound on the derivative gives a uniform quadratic
-- remainder. The gradient is bounded away from zero in this patch.
lemma local_support (smooth : SmoothBoundary U) (onBoundary : x ∈ frontier U) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝 x, p ∈ frontier U → chartBound U B p := by
  obtain ⟨r, hr⟩ := smooth.2 x onBoundary
  obtain ⟨reg, nonzero, _, eq⟩ := local_data hr.1
  have twice : ContDiffAt ℝ 2 r x := reg.of_le (WithTop.coe_le_coe.mpr le_top)
  have first : ContDiffAt ℝ 1 (fderiv ℝ r) x := twice.fderiv_right (by norm_num)
  obtain ⟨K, S, around, lipschitz⟩ := first.exists_lipschitzOnWith
  let m := ‖fderiv ℝ r x‖/2
  have mpos : 0 < m := half_pos (norm_pos_iff.mpr nonzero)
  have lower : ∀ᶠ p in 𝓝 x, m < ‖fderiv ℝ r p‖ :=
    first.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr nonzero)))
  obtain ⟨δ, pos, region⟩ := Metric.mem_nhds_iff.mp
    (inter_mem around (hr.2.and (twice.eventually (by simp))))
  let B := (K : ℝ)/m + 2/δ
  refine ⟨B, by unfold B; positivity, ?_⟩
  filter_upwards [eq, lower, ball_mem_nhds x (half_pos pos)] with p level low close
  intro hp
  have grad : ‖gradient r p‖ = ‖fderiv ℝ r p‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  have large : m < ‖gradient r p‖ := low.trans_eq grad.symm
  let v := positiveNormal r p
  have unit : ‖v‖ = 1 := by simp [v, positiveNormal, norm_smul, (mpos.trans large).ne']
  refine ⟨v, unit, fun z hz => ?_⟩
  by_cases small : ‖z-p‖ < δ/2
  · let D := closedBall p ‖z-p‖
    have sub : D ⊆ ball x δ := by
      intro q hq
      have h := mem_closedBall.mp hq
      rw [mem_ball]
      linarith [dist_triangle q p x, mem_ball.mp close]
    have pD : p ∈ D := mem_closedBall_self (norm_nonneg _)
    have zD : z ∈ D := by simp [D, mem_closedBall, dist_eq_norm_sub]
    have error : ‖r z - r p - fderiv ℝ r p (z-p)‖ ≤ ((K : ℝ)*‖z-p‖)*‖z-p‖ := by
      apply (convex_closedBall p ‖z-p‖).norm_image_sub_le_of_norm_fderiv_le'
        (fun q hq => (region (sub hq)).2.2.differentiableAt (by norm_num)) _ pD zD
      intro q hq
      rw [← dist_eq_norm_sub]
      exact (lipschitz.dist_le_mul _ (region (sub hq)).1 _ (region (sub pD)).1).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hq) (by positivity))
    have sign : r z ≤ 0 := not_lt.mp (fun h => ((region (sub zD)).2.1.2.mpr h) hz)
    have estimate : fderiv ℝ r p (z-p) ≤ (K : ℝ)*‖z-p‖^2 := by
      rw [Real.norm_eq_abs, level.mp hp] at error
      linarith [neg_le_abs (r z - 0 - fderiv ℝ r p (z-p))]
    unfold v positiveNormal
    rw [real_inner_smul_left, inner_gradient_left]
    apply (mul_le_mul_of_nonneg_left estimate (by positivity : 0 ≤ ‖gradient r p‖⁻¹)).trans
    rw [← mul_assoc, mul_comm ‖gradient r p‖⁻¹, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left (by positivity) mpos large.le).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  -- Far from p the linear bound already implies the quadratic one.
  apply (real_inner_le_norm v (z-p)).trans
  rw [unit, one_mul, sq, ← mul_assoc]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have high : 2/δ ≤ B := le_add_of_nonneg_left (by positivity)
  exact le_trans (by rw [show 2/δ * (δ/2) = 1 by field_simp] : 1 ≤ 2/δ * (δ/2))
    (mul_le_mul high (le_of_not_gt small) (by positivity) ((by positivity : 0 ≤ 2/δ).trans high))

-- On overlaps enlarge the upper support constant.
lemma uniform_support (smooth : SmoothBoundary U) (compact : IsCompact (frontier U)) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ frontier U, chartBound U B p := by
  have mono {p : X} {A B : ℝ} (le : A ≤ B) (h : chartBound U A p) : chartBound U B p := by
    obtain ⟨v, unit, ineq⟩ := h
    exact ⟨v, unit, fun z hz => (ineq z hz).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))⟩
  refine compact.induction_on (p := fun S => ∃ B : ℝ, 0 < B ∧ ∀ p ∈ S, chartBound U B p)
    ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨B, hb, t⟩
    exact ⟨B, hb, fun p hp => t p (sub hp)⟩
  · rintro _ _ ⟨A, ha, a⟩ ⟨B, hb, b⟩
    refine ⟨max A B, ha.trans_le (le_max_left _ _), ?_⟩
    rintro p (hp|hp)
    · exact mono (le_max_left ..) (a p hp)
    exact mono (le_max_right ..) (b p hp)
  intro x hx
  obtain ⟨B, hb, localBound⟩ := local_support smooth hx
  exact ⟨{p | chartBound U B p}, eventually_mem_set.mp
    (by filter_upwards [mem_nhdsWithin_of_mem_nhds localBound, self_mem_nhdsWithin]
          with p h hp using h hp), B, hb, fun _ h => h⟩

-- The support estimate becomes ‖z - (p + Rv)‖² ≥ R² for R = 1/(2B).
lemma exterior_balls (smooth : SmoothBoundary U) (compact : IsCompact (frontier U)) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ frontier U, ∃ c, ‖p-c‖ = R ∧ ∀ z ∈ closure U, R ≤ ‖z-c‖ := by
  obtain ⟨B, pos, bound⟩ := uniform_support smooth compact
  let R := (2*B)⁻¹
  have pr : 0 < R := by unfold R; positivity
  have prod : 2*R*B = 1 := by unfold R; field_simp
  refine ⟨R, pr, fun p hp => ?_⟩
  obtain ⟨v, unit, ineq⟩ := bound p hp
  have nv : ‖R • v‖ = R := by rw [norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_pos pr]
  refine ⟨p+R • v, by rw [← sub_sub, sub_self, zero_sub, norm_neg, nv], fun z hz => ?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← sub_sub, norm_sub_sq_real, nv, real_inner_smul_right, real_inner_comm]
  have h := mul_le_mul_of_nonneg_left (ineq z hz) (by positivity : 0 ≤ 2 * R)
  rw [← mul_assoc, prod, one_mul] at h
  linarith
def exponent (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : ℝ :=
  -(Module.finrank ℝ X : ℝ) / 2

-- The pole y and sphere center c determine the radius ‖y-c‖.
-- The sign is chosen for the exterior of the sphere.
def kernel (c y x : X) := (‖x-c‖^2-‖y-c‖^2)*(‖x-y‖^2)^exponent X

omit [FiniteDimensional ℝ X] in
lemma kernelSmooth (c y : X) {x : X} (hx : x ≠ y) : ContDiffAt ℝ 2 (kernel c y) x := by
  unfold kernel
  exact (((contDiffAt_id.sub contDiffAt_const).norm_sq (𝕜 := ℝ)).sub contDiffAt_const).mul
    (((contDiffAt_id.sub contDiffAt_const).norm_sq (𝕜 := ℝ)).rpow_const_of_ne
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))

-- Differentiate twice along a unit line as in §2.4. The numerator
-- now uses the center c and the denominator uses the pole y.
omit [FiniteDimensional ℝ X] in
private lemma secondKernel (c y : X) {x : X} (hx : x ≠ y) {v : X} (unit : ‖v‖ = 1) :
    p058_l58 (kernel c y) x v v =
      (‖x-y‖^2)^(exponent X-2) * ((2 * (‖x-y‖^2)^2 +
        2*(‖x-c‖^2-‖y-c‖^2)*exponent X*‖x-y‖^2) +
        8 * exponent X * ‖x-y‖^2 * (⟪x-c, v⟫*⟪v, x-y⟫) +
        4 * (‖x-c‖^2-‖y-c‖^2)*exponent X*(exponent X-1) * (⟪x-y, v⟫*⟪v, x-y⟫)) := by
  rw [← Spherical.lineSecond (kernelSmooth c y hx)]
  let a (t : ℝ) := x+t • v
  let b (t : ℝ) := a t - y
  let u (t : ℝ) := a t - c
  have da (t : ℝ) : HasDerivAt a v t := by
    simpa [a] using ((hasDerivAt_id' t).smul_const v).const_add x
  have db (t : ℝ) : HasDerivAt b v t := (da t).sub_const _
  have du (t : ℝ) : HasDerivAt u v t := (da t).sub_const _
  have nz : 0 < ‖b 0‖^2 := by
    simpa [b, a] using pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
  let p := exponent X
  have derivative : deriv (fun t => kernel c y (a t)) =ᶠ[𝓝 0] fun t =>
      (2*⟪u t, v⟫)*(‖b t‖^2)^p + (‖u t‖^2-‖y-c‖^2)*(2*⟪b t, v⟫*p*(‖b t‖^2)^(p-1)) := by
    filter_upwards [(db 0).norm_sq.continuousAt.eventually_ne nz.ne'] with t ht
    exact (((du t).norm_sq.sub_const _).mul ((db t).norm_sq.rpow_const (Or.inl ht))).deriv
  have h := ((((du 0).inner ℝ (hasDerivAt_const 0 v)).const_mul 2).mul
    ((db 0).norm_sq.rpow_const (p := p) (Or.inl nz.ne'))).add
    (((du 0).norm_sq.sub_const (‖y-c‖^2)).mul
      (((((db 0).inner ℝ (hasDerivAt_const 0 v)).const_mul 2).mul_const p).mul
        ((db 0).norm_sq.rpow_const (p := p-1) (Or.inl nz.ne'))))
  refine derivative.deriv_eq.trans (h.deriv.trans ?_)
  have ne : 0 < ‖x-y‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
  have first : (‖x-y‖^2)^(p-1) = (‖x-y‖^2)^(p-2) * ‖x-y‖^2 := by
    rw [← Real.rpow_add_one ne.ne', show p-2+1 = p-1 by ring]
  have orig : (‖x-y‖^2)^p = (‖x-y‖^2)^(p-1) * ‖x-y‖^2 := by
    rw [← Real.rpow_add_one ne.ne', sub_add_cancel]
  simp only [Pi.mul_apply, u, a, b, zero_smul, add_zero, inner_zero_right, zero_add,
    real_inner_self_eq_norm_sq, unit, one_pow, show p-1-1 = p-2 by ring, orig, first,
    real_inner_comm v (x-y)]
  unfold p
  ring

-- Sum over an orthonormal frame. Expanding ‖y-c‖² in terms of
-- z-c and z-y cancels the remaining dot product.
lemma kernel_harmonic (c y : X) {x : X} (hx : x ≠ y) : HarmonicAt (kernel c y) x := by
  refine ⟨kernelSmooth c y hx, ?_⟩
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
  let b := stdOrthonormalBasis ℝ X
  rw [p078_l48 b, Pi.zero_apply]
  simp_rw [secondKernel c y (show z ≠ y from hz) (b.orthonormal.1 _)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, ← Finset.mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ‖y-c‖^2 = ‖(z-c)-(z-y)‖^2 by rw [sub_sub_sub_cancel_left], norm_sub_sq_real (z-c) (z-y)]
  unfold exponent
  ring

variable [Nontrivial X]

-- The perturbation by a small positive multiple of ‖y‖² rules
-- out a positive maximum on a bounded open set with nonpositive trace.
lemma maximum {f : X → ℝ} (o : IsOpen U) (b : Bornology.IsBounded U)
    (harm : HarmonicOnNhd f U) (cont : ContinuousOn f (closure U))
    (nonpos : ∀ p ∈ frontier U, f p ≤ 0) (hx : x ∈ U) : f x ≤ 0 := by
  by_contra! bad
  obtain ⟨M, high, bound⟩ := b.closure.exists_pos_norm_lt
  let δ := f x / M^2
  have pos : 0 < δ := by unfold δ; positivity
  let g (y : X) := f y + δ * ‖y‖^2
  obtain ⟨z, hz, peak⟩ := b.isCompact_closure.exists_isMaxOn ⟨_, subset_closure hx⟩
    (show ContinuousOn g _ from
      cont.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn))
  have interior : z ∈ U := by
    by_contra outside
    have cmp : g x ≤ g z := peak (subset_closure hx)
    have neg := nonpos z ⟨hz, fun h => outside (interior_subset h)⟩
    have lt := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (bound z hz) (norm_nonneg z) (by decide : 2 ≠ 0)) pos
    rw [show δ * M^2 = f x from div_mul_cancel₀ _ (by positivity)] at lt
    unfold g at cmp
    linarith [mul_nonneg pos.le (sq_nonneg ‖x‖)]
  have localMax := peak.isLocalMax (mem_of_superset (o.mem_nhds interior) subset_closure)
  exact Spherical.noLocalMaxPerturbation (harm z interior) pos localMax

variable [MeasurableSpace X] [BorelSpace X]

def Represents (U : Set X) (x : X) (μ : Measure (↥(frontier U))) : Prop :=
  ∀ f : X → ℝ, HarmonicOnNhd f U → ContinuousOn f (closure U) →
    (∫ p, f p.val ∂μ) = f x

lemma representation (o : IsOpen U) (b : Bornology.IsBounded U) (hx : x ∈ U) :
    ∃ μ : Measure (↥(frontier U)), IsFiniteMeasure μ ∧ Represents U x μ := by
  let S := ↥(frontier U)
  have compact := b.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  -- Work first on the continuous traces of harmonic functions.
  let A : Submodule ℝ C(S, ℝ) := {
    carrier := {u | ∃ f : X → ℝ, HarmonicOnNhd f U ∧ ContinuousOn f (closure U) ∧
      ∀ p : S, f p.val = u p}
    zero_mem' := ⟨_, harmonicOnNhd_const (c := 0), continuousOn_const, fun _ => rfl⟩
    add_mem' := by
      rintro u v ⟨f, h, c, e⟩ ⟨g, k, d, j⟩
      exact ⟨_, h.add k, c.add d, fun p => congrArg₂ (· + ·) (e p) (j p)⟩
    smul_mem' := by
      rintro a u ⟨f, h, c, e⟩
      exact ⟨_, h.const_smul (c := a), c.const_smul a, fun p => congrArg (a • ·) (e p)⟩ }
  have lift (u : A) : ∃ f : X → ℝ, HarmonicOnNhd f U ∧ ContinuousOn f (closure U) ∧
      ∀ p : S, f p.val = u.val p := u.property
  choose F harmonicF contF trace using lift
  have eval (u : A) (f : X → ℝ) (h : HarmonicOnNhd f U) (c : ContinuousOn f (closure U))
      (e : ∀ p : S, f p.val = u.val p) : F u x = f x := by
    have agree (p) (hp : p ∈ frontier U) : F u p = f p :=
      (trace u ⟨p, hp⟩).trans (e ⟨p, hp⟩).symm
    apply le_antisymm
    · exact sub_nonpos.mp (maximum (f := F u - f) o b ((harmonicF u).sub h) ((contF u).sub c)
        (fun p hp => sub_nonpos.mpr (agree _ hp).le) hx)
    exact sub_nonpos.mp (maximum (f := f - F u) o b (h.sub (harmonicF u)) (c.sub (contF u))
        (fun p hp => sub_nonpos.mpr (agree _ hp).ge) hx)
  let L : A →ₗ[ℝ] ℝ := {
    toFun u := F u x
    map_add' := fun u v => eval _ _ ((harmonicF u).add (harmonicF v))
      ((contF u).add (contF v)) (fun p => congrArg₂ (· + ·) (trace u p) (trace v p))
    map_smul' := fun c u => eval _ _ ((harmonicF u).const_smul (c := c))
      ((contF u).const_smul c) (fun p => congrArg (c • ·) (trace u p)) }
  have bound (u : A) : ‖L u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul, Real.norm_eq_abs, abs_le]
    have rim (p) (hp : p ∈ frontier U) : -‖u‖ ≤ F u p ∧ F u p ≤ ‖u‖ := by
      rw [show F u p = _ from trace u ⟨p, hp⟩, ← abs_le, ← Real.norm_eq_abs]
      exact u.val.norm_coe_le_norm _
    exact ⟨sub_nonpos.mp (maximum (f := (fun _ => -‖u‖) - F u) o b
      ((harmonicOnNhd_const _).sub (harmonicF u))
      (continuousOn_const.sub (contF u)) (fun p hp => sub_nonpos.mpr (rim p hp).1) hx),
      sub_nonpos.mp (maximum (f := F u - (fun _ => ‖u‖)) o b
      ((harmonicF u).sub (harmonicOnNhd_const _))
      ((contF u).sub continuousOn_const) (fun p hp => sub_nonpos.mpr (rim p hp).2) hx)⟩
  obtain ⟨T, extensionEq, norm⟩ := exists_extension_norm_eq A (L.mkContinuous 1 bound)
  have reproduce (u : C(S, ℝ)) (f : X → ℝ) (h : HarmonicOnNhd f U) (c : ContinuousOn f (closure U))
      (e : ∀ p : S, f p.val = u p) : T u = f x :=
    (extensionEq ⟨u, f, h, c, e⟩).trans (eval _ _ h c e)
  -- For 0 ≤ u ≤ ‖u‖ the function ‖u‖ - u also has norm at most
  -- ‖u‖. Since T fixes constants, this implies T(u) ≥ 0.
  have positive (u : C(S, ℝ)) (hu : 0 ≤ u) : 0 ≤ T u := by
    let v := ContinuousMap.const S ‖u‖
    have eq : T v = ‖u‖ := reproduce v _ (harmonicOnNhd_const ‖u‖) continuousOn_const (fun _ => rfl)
    have le : ‖v-u‖ ≤ ‖u‖ := by
      apply ((v-u).norm_le (norm_nonneg _)).mpr
      intro p
      change ‖‖u‖ - u p‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        ((le_abs_self _).trans (u.norm_coe_le_norm p)))]
      exact sub_le_self _ (hu p)
    have bnd : ‖T (v-u)‖ ≤ ‖u‖ := (T.le_of_opNorm_le (show ‖T‖ ≤ 1 by
      rw [norm]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (v-u)).trans (by rwa [one_mul])
    rw [map_sub, eq, Real.norm_eq_abs] at bnd
    linarith [le_abs_self (‖u‖ - T u)]
  let T₀ : CompactlySupportedContinuousMap S ℝ →ₗ[ℝ] ℝ := {
    toFun f := T f.toContinuousMap
    map_add' f g := map_add T _ _
    map_smul' c f := map_smul T _ _ }
  let Λ := PositiveLinearMap.mk₀ T₀ (fun f hf => positive f.toContinuousMap hf)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f h c => ?_⟩
  let u : C(S, ℝ) := ⟨fun p => f p.val,
    c.comp_continuous continuous_subtype_val (fun p => frontier_subset_closure p.property)⟩
  let w : CompactlySupportedContinuousMap S ℝ := ⟨u, HasCompactSupport.of_compactSpace _⟩
  exact (RealRMK.integral_rieszMeasure Λ w).trans (reproduce u _ h c (fun _ => rfl))

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior
