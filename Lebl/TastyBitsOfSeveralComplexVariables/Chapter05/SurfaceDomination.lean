import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.HarmonicMeasure
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.SurfaceMeasure

/-!
# From exterior spheres to surface measure

Fix an interior point x at distance at least δ from the complement.
Given a boundary point p, let c be the center of a tangent exterior
ball of radius R. Move the pole from p a distance r toward c. The
exterior Poisson kernel is nonnegative on the closure and on the
boundary cap of radius r it is at least Rr/(2r)^(d+1), where d is
the dimension of the boundary. At x it is bounded independently
of p and r. Reproduction therefore bounds the harmonic measure of
the cap by a constant times r^d.

Hausdorff coverings turn this estimate into domination by surface
area. It follows that evaluation is bounded in the L² trace norm,
uniformly for the same δ.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior
open Chapter02 InnerProductSpace Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X] {U : Set X} {x : X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma kernel_eq (c y : X) {z : X} (hz : z ≠ y) :
    kernel c y z = (‖z-c‖^2-‖y-c‖^2)/‖z-y‖^(Module.finrank ℝ X) := by
  have pos : 0 < ‖z-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  unfold kernel exponent
  rw [← Real.rpow_natCast_mul pos.le 2, show (↑(2 : ℕ) : ℝ) * (-(Module.finrank ℝ X : ℝ)/2) =
      -(Module.finrank ℝ X : ℝ) by push_cast; ring,
      Real.rpow_neg pos.le, Real.rpow_natCast, div_eq_mul_inv]

-- Move along the radius of the exterior ball. The smaller sphere
-- centered at c through y then has radius R-r.
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma shift {p c : X} {r R : ℝ} (radius : ‖p-c‖ = R) (hr : 0 < r) (small : r ≤ R) :
    ∃ y : X, ‖y-c‖ = R-r ∧ ‖p-y‖ = r := by
  have pos := hr.trans_le small
  let y := c + ((R-r)/R) • (p-c)
  refine ⟨y, ?_, ?_⟩
  · rw [show y - c = _ from add_sub_cancel_left _ _, norm_smul, radius, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr small) pos.le), div_mul_cancel₀ _ pos.ne']
  have eq : p-y = (r/R) • (p-c) := by
    unfold y
    rw [← sub_sub,
      show p-c - ((R-r)/R) • (p-c) = (1-(R-r)/R) • (p-c) by rw [sub_smul, one_smul],
      show 1 - (R-r)/R = r/R by field_simp; ring]
  rw [eq, norm_smul, radius, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ pos.ne']

lemma mass_bound {μ : Measure (↥(frontier U))} [IsFiniteMeasure μ]
    (reproduce : Represents U x μ) (hx : x ∈ U) {δ R r M : ℝ}
    (inner : ball x δ ⊆ U) (pd : 0 < δ) (hr : 0 < r) (small : r ≤ R)
    (p : ↥(frontier U)) (bound : ‖x-p.val‖ ≤ M)
    {c : X} (radius : ‖p.val-c‖ = R) (outside : ∀ z ∈ closure U, R ≤ ‖z-c‖)
    {d : ℕ} (dimension : Module.finrank ℝ X = d+1) :
    μ.real (closedBall p r) ≤ ((M+R)^2/δ^(d+1)) * 2^(d+1)/R * r^d := by
  have pos := hr.trans_le small
  obtain ⟨y, yc, py⟩ := shift radius hr small
  have away (z) (hz : z ∈ closure U) : z ≠ y := by
    rintro rfl
    linarith [outside _ hz]
  -- Everywhere on the closure, the numerator is at least
  -- R² - (R-r)² ≥ Rr.
  have num (z) (hz : z ∈ closure U) : R*r ≤ ‖z-c‖^2-‖y-c‖^2 := by
    rw [yc]
    nlinarith [outside z hz]
  have h (z) (hz : z ∈ closure U) : HarmonicAt (kernel c y) z := kernel_harmonic c _ (away _ hz)
  have cont : ContinuousOn (kernel c y) (closure U) :=
    fun z hz => (h z hz).1.continuousAt.continuousWithinAt
  let t (z : ↥(frontier U)) := kernel c y z.val
  -- The integral given by reproduction is strictly positive, hence the
  -- boundary kernel is integrable.
  have int : Integrable t μ := by
    have ext := reproduce _ (fun z hz => h z (subset_closure hz)) cont
    by_contra bad
    apply (show (∫ z, t z ∂μ) ≠ 0 from ?_) (integral_undef bad)
    rw [show (∫ z, t z ∂μ) = _ from ext, kernel_eq c y (away _ (subset_closure hx))]
    exact (div_pos ((mul_pos pos hr).trans_le (num _ (subset_closure hx)))
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (away _ (subset_closure hx)))) _)).ne'
  have val : (∫ z, t z ∂μ) = kernel c y x :=
    reproduce _ (fun z hz => h z (subset_closure hz)) cont
  have upper : kernel c y x ≤ (M+R)^2/δ^(d+1) := by
    have sep : δ ≤ ‖x-y‖ := by
      rw [← dist_eq_norm_sub, dist_comm]
      exact le_of_not_gt (fun e => away _ (subset_closure (inner (mem_ball.mpr e))) rfl)
    rw [kernel_eq c y (away _ (subset_closure hx)), dimension]
    have le := (norm_sub_le_norm_sub_add_norm_sub x p.val c).trans (add_le_add bound radius.le)
    gcongr
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) le _)
  -- On the cap, the distance to the displaced pole is at most 2r.
  let L := R*r / (2*r)^(d+1)
  have lower : μ.real (closedBall p r) * L ≤ ∫ z, t z ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine le_trans ?_ (setIntegral_le_integral (s := closedBall p r) int ?_)
    · refine setIntegral_mono_on (integrable_const _) int.integrableOn measurableSet_closedBall ?_
      intro z hz
      have edge := frontier_subset_closure z.property
      have le : ‖z.val-y‖ ≤ 2*r := by
        have close : dist z.val p.val ≤ r := mem_closedBall.mp hz
        rw [dist_eq_norm_sub] at close
        linarith [norm_sub_le_norm_sub_add_norm_sub z.val p.val y]
      rw [show t z = _ from kernel_eq c _ (away _ edge), dimension]
      have nz := norm_pos_iff.mpr (sub_ne_zero.mpr (away _ edge))
      unfold L
      gcongr
      · exact ((mul_pos pos hr).le.trans (num _ edge))
      exact num _ edge
    filter_upwards with z
    have edge := frontier_subset_closure z.property
    rw [Pi.zero_apply, show t z = _ from kernel_eq c _ (away _ edge)]
    exact div_nonneg ((mul_pos pos hr).le.trans (num _ edge)) (by positivity)
  rw [val] at lower
  have le := lower.trans upper
  rw [← le_div_iff₀ (by unfold L; positivity : 0 < L)] at le
  apply le.trans_eq
  unfold L
  rw [mul_pow, pow_succ r]
  field_simp

open scoped ENNReal

-- Every sufficiently small nonempty set fits in balls centered at
-- any of its points, with radii decreasing to its diameter. This
-- includes singleton sets and uses no measurability of the covering sets.
lemma domination {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {C R : ℝ} (pc : 0 < C) (pr : 0 < R) {d : ℕ}
    (growth : ∀ p : Y, ∀ r : ℝ, 0 < r → r ≤ R → μ.real (closedBall p r) ≤ C*r^d) :
    μ ≤ ENNReal.ofReal C • μH[d] := by
  let a := ENNReal.ofReal C
  have pa : 0 < a := ENNReal.ofReal_pos.mpr pc
  have inv : a⁻¹ • μ ≤ μH[d] := by
    refine Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (R/2))
      (ENNReal.ofReal_pos.mpr (half_pos pr)) ?_
    intro S hS
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
    rcases S.eq_empty_or_nonempty with empty|⟨p, hp⟩
    · simp [empty]
    have fin := hS.trans_lt ENNReal.ofReal_lt_top
    have small : diam S < R := lt_of_le_of_lt
      (ENNReal.toReal_le_of_le_ofReal (half_pos pr).le hS) (half_lt_self pr)
    have bound : μ.real S ≤ C * diam S^d := by
      have lim : Tendsto (fun r => C*r^d) (𝓝[>] (diam S)) (𝓝 (C*diam S^d)) :=
        (continuous_const.mul (continuous_id.pow d)).continuousWithinAt
      apply ge_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds small)]
        with r hr hR
      have lt : diam S < r := hr
      have sub : S ⊆ closedBall p r :=
        fun y hy => (dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.mpr fin.ne) hy hp).trans lt.le
      exact (measureReal_mono sub).trans (growth p r (diam_nonneg.trans_lt lt) (le_of_lt hR))
    rw [ENNReal.inv_mul_le_iff pa.ne' ENNReal.ofReal_ne_top]
    have le := ENNReal.ofReal_le_ofReal bound
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul pc.le,
      ENNReal.ofReal_pow diam_nonneg, diam, ENNReal.ofReal_toReal fin.ne] at le
  apply (show μ = a • (a⁻¹ • μ) by
    rw [smul_smul, ENNReal.mul_inv_cancel pa.ne' ENNReal.ofReal_ne_top, one_smul]).le.trans
  intro S
  exact mul_le_mul_right (inv S) a

lemma dominated_representation [Nontrivial X] (smooth : SmoothBoundary U) (b : Bornology.IsBounded U)
    {d : ℕ} (dim : Module.finrank ℝ X = d+1) {δ : ℝ} (pd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ball x δ ⊆ U →
      ∃ μ : Measure (↥(frontier U)), IsFiniteMeasure μ ∧ Represents U x μ ∧
        μ ≤ ENNReal.ofReal C • μH[d] := by
  obtain ⟨R, pos, ext⟩ := exterior_balls smooth (b.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure)
  let M := diam (closure U)
  have nonneg : 0 ≤ M := diam_nonneg
  let C := ((M+R)^2/δ^(d+1)) * 2^(d+1)/R
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C, pc, fun x inner => ?_⟩
  have hx := inner (mem_ball_self pd)
  obtain ⟨μ, fin, rep⟩ := representation smooth.1 b hx
  refine ⟨μ, fin, rep, domination μ pc pos ?_⟩
  intro p r hr small
  obtain ⟨c, radius, outside⟩ := ext p p.property
  exact mass_bound rep hx inner pd hr small p
    (by
      rw [← dist_eq_norm_sub]
      exact dist_le_diam_of_mem b.closure (subset_closure hx) (frontier_subset_closure p.property))
    radius outside dim

open Chapter01 BoundaryArea
variable {n : ℕ} {D : Set (Space n)}

-- The Euclidean frontier has the correct metric for Hausdorff area.
-- Transfer the estimate back to the subtype used for Hardy traces.
def push (D : Set (Space n)) (p : Surface D) : ↥(frontier (domain D)) :=
  ⟨includeSurface D p, by rw [← frontier_domain]; exact ⟨_, p.property, rfl⟩⟩

lemma full_image (S : Set (↥(frontier (domain D)))) :
    includeSurface D '' (push D ⁻¹' S) = Subtype.val '' S := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp, rfl⟩
  rintro ⟨p, hp, rfl⟩
  obtain ⟨t, _, et⟩ := (show p.val ∈ includeSurface D '' univ by rw [entire]; exact p.property)
  exact ⟨t, by change push D t ∈ S; rwa [show push D t = p from Subtype.ext et], et⟩

lemma push_area (D : Set (Space n)) :
    MeasurePreserving (push D) (smoothSurfaceMeasure D) (factor n • μH[dim n]) := by
  have mp : Measurable (push D) :=
    ((embedding D).measurable).subtype_mk
  refine ⟨mp, ?_⟩
  ext S hS
  rw [Measure.map_apply mp hS, smoothSurfaceMeasure, (embedding D).comap_apply, full_image,
    euclideanArea, Measure.smul_apply, Measure.smul_apply,
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity))]

lemma dominated_by_area [NeZero n] (smooth : SmoothBoundary D) (b : Bornology.IsBounded D)
    {δ : ℝ} (pd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E n, ball x δ ⊆ domain D →
      ∃ μ : Measure (↥(frontier (domain D))), IsFiniteMeasure μ ∧ Represents (domain D) x μ ∧
        μ ≤ ENNReal.ofReal C • (smoothSurfaceMeasure D).map (push D) := by
  have bounded : Bornology.IsBounded (domain D) := by
    rw [show domain D = euclid n '' D from ((euclid n).toHomeomorph.image_eq_preimage_symm D).symm]
    exact (euclid n).lipschitz.isBounded_image b
  have dimension' : Module.finrank ℝ (E n) = dim n+1 := by
    rw [dimension, dim_eq]
    have := NeZero.ne n
    omega
  obtain ⟨C, pos, h⟩ := dominated_representation (smooth_domain smooth) bounded dimension' pd
  have scale : 0 < factor n := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have pr : 0 < (factor n : ℝ) := scale
  refine ⟨C/(factor n : ℝ), by positivity, fun x hx => ?_⟩
  obtain ⟨μ, a, r, m⟩ := h x hx
  refine ⟨μ, a, r, ?_⟩
  rw [(push_area D).map_eq, ENNReal.smul_def, smul_smul, ENNReal.ofReal_div_of_pos pr,
    ENNReal.ofReal_coe_nnreal,
    ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.mpr scale.ne') ENNReal.coe_ne_top]
  exact m

open scoped InnerProductSpace ComplexConjugate

lemma real_trace_bound {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {F : Lp ℂ 2 ν} {g : Y → ℂ} (eq : g =ᵐ[ν] F) :
    (∫ p, ‖g p‖ ∂ν) ≤ √(ν.real univ) * ‖F‖ := by
  let h := ((Lp.memLp F).ae_eq eq.symm).norm
  let G := h.toLp _
  have bound := norm_inner_le_norm (𝕜 := ℝ) (indicatorConstLp 2 MeasurableSet.univ
    (measure_ne_top ν univ) (1 : ℝ)) G
  have same : ‖G‖ = ‖F‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h.coeFn_toLp, eLpNorm_norm, eLpNorm_congr_ae eq]
  rw [L2.inner_indicatorConstLp_one, setIntegral_univ, integral_congr_ae h.coeFn_toLp,
    norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, same] at bound
  apply (le_abs_self _).trans
  simpa [Real.sqrt_eq_rpow, Measure.real] using bound

-- Real and imaginary parts have the same representing measure.
-- Compare the integral of the absolute value, then use Cauchy–Schwarz.
lemma evaluation_bound [NeZero n] (smooth : SmoothBoundary D) (b : Bornology.IsBounded D)
    {δ : ℝ} (pd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E n, ball x δ ⊆ domain D →
    ∀ (f : E n → ℂ), HarmonicOnNhd f (domain D) → ContinuousOn f (closure (domain D)) →
    ∀ F : TraceL2 (smoothSurfaceMeasure D),
    (fun p => f (includeSurface D p)) =ᵐ[smoothSurfaceMeasure D] F → ‖f x‖ ≤ C * ‖F‖ := by
  let σ := smoothSurfaceMeasure D
  haveI : IsFiniteMeasure σ := (bounded_surface_measure smooth b).1
  obtain ⟨C, pos, rep⟩ := dominated_by_area smooth b pd
  refine ⟨C * √(σ.real univ) + 1, by positivity, fun x hx f h c F eq => ?_⟩
  obtain ⟨μ, fin, rm, le⟩ := rep _ hx
  let V := domain D
  let g (z : ↥(frontier V)) := f z.val
  have compact : IsCompact (frontier V) := by
    rw [show frontier V = _ from (frontier_domain D).symm]
    exact (b.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).image
      (euclid n).continuous
  haveI := isCompact_iff_compactSpace.mp compact
  have cont : Continuous g := c.comp_continuous continuous_subtype_val
    (fun p => frontier_subset_closure p.property)
  have i : Integrable g μ :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have val : (∫ z, g z ∂μ) = f x := by
    apply Complex.ext
    · exact (integral_re i).symm.trans (rm _ (h.comp_CLM Complex.reCLM)
        (Complex.reCLM.continuous.comp_continuousOn c))
    exact (integral_im i).symm.trans (rm _ (h.comp_CLM Complex.imCLM)
      (Complex.imCLM.continuous.comp_continuousOn c))
  have k : Integrable (fun z => ‖g z‖) (σ.map (push D)) :=
    cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← val]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_measure le (ae_of_all _ fun _ => norm_nonneg _)
    (k.smul_measure ENNReal.ofReal_ne_top)).trans
  rw [integral_smul_measure, ENNReal.toReal_ofReal pos.le, smul_eq_mul,
    integral_map (push_area D).measurable.aemeasurable k.aestronglyMeasurable]
  exact (mul_le_mul_of_nonneg_left (real_trace_bound eq) pos.le).trans
    (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior
