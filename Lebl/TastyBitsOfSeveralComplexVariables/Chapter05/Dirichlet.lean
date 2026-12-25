import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.SurfaceDomination
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Poisson

/-!
# Harmonic reproduction on smoothly bounded domains

Lebl, p. 165, lines 35–36. The text gives an overview and assumes
harmonic reproduction. We supply the L² density with the precise
properties used in §5.3.

The representing vector is chosen in the closure of *all* harmonic
traces. On those traces, bounded evaluation follows from domination
by surface measure. The Poisson formula on interior balls gives a
local equicontinuity estimate for evaluation on the unit ball of the
trace space. Testing the difference of the vectors against itself
then proves norm continuity.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior
open Chapter02 InnerProductSpace Set Filter Metric MeasureTheory Spherical
open scoped Topology ContDiff RealInnerProductSpace NNReal
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [Nontrivial X] [MeasurableSpace X] [BorelSpace X] {U : Set X} {x : X} {r : ℝ}

-- On the fixed model sphere the kernel varies continuously in both
-- the interior point and the integration variable.
def ballKernel (x : X) (r : ℝ) (z : X) (w : Spherical.Boundary X) :=
  Spherical.kernel (r⁻¹ • (z-x)) w.val

omit [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X] in
lemma kernel_continuous (pr : 0 < r) (z : X) (hz : z ∈ ball x r) (w : Spherical.Boundary X) :
    ContinuousAt (fun q : X × Spherical.Boundary X => ballKernel x r q.1 q.2) (z, w) := by
  have ne : r⁻¹ • (z-x) ≠ w.val := by
    have bound : ‖r⁻¹ • (z-x)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_lt_iff₀ pr,
        mul_one, ← dist_eq_norm_sub]
      exact hz
    exact fun eq => bound.ne (eq ▸ mem_sphere_zero_iff_norm.mp w.property)
  unfold ballKernel Spherical.kernel
  apply ContinuousAt.mul
  · fun_prop
  apply ContinuousAt.rpow_const
  · fun_prop
  exact Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)))

-- Near the center all the ball kernels differ from the central one
-- by at most ε, uniformly on the sphere. Thus boundary values of size
-- M can change the interior value by at most Mε.
lemma oscillation (pr : 0 < r) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ∀ f : X → ℝ, HarmonicOnNhd f (ball x r) →
      ContinuousOn f (closure (ball x r)) → ∀ M : ℝ, (∀ w ∈ sphere x r, ‖f w‖ ≤ M) →
      ‖f z - f x‖ ≤ M * ε := by
  letI : CompactSpace (Spherical.Boundary X) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have small : ∀ᶠ z in 𝓝 x, ∀ w ∈ (univ : Set (Spherical.Boundary X)),
      ‖ballKernel x r z w - ballKernel x r x w‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro w _
    have here := kernel_continuous pr x (mem_ball_self pr) w
    have paired : ContinuousAt (fun p : X × Spherical.Boundary X => ballKernel x r x p.2) (x, w) :=
      (here.comp (continuousAt_const.prodMk continuousAt_id)).comp continuousAt_snd
    exact (here.sub paired).norm.eventually (gt_mem_nhds (by simpa using pe))
  filter_upwards [small, ball_mem_nhds x pr] with z hz inside
  intro f h c M bound
  have sub : sphere x r ⊆ closure (ball x r) := by
    rw [closure_ball _ pr.ne']; exact sphere_subset_closedBall
  obtain ⟨harm, cont, edge, val⟩ := p080_l52 x pr (c.mono sub)
  let g (w : Spherical.Boundary X) := f (x+r • w.val)
  have maps (w : Spherical.Boundary X) : x+r • w.val ∈ sphere x r := by
    rw [mem_sphere, dist_eq_norm_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos pr, mem_sphere_zero_iff_norm.mp w.property, mul_one]
  have cg : Continuous g := c.comp_continuous (by fun_prop) (fun w => sub (maps w))
  have int (u) (hu : u ∈ ball x r) :
      Integrable (fun w => g w * ballKernel x r u w) (surface X) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply cg.mul
    exact continuous_iff_continuousAt.mpr (fun w =>
      (kernel_continuous pr u hu w).comp (continuousAt_const.prodMk continuousAt_id))
  -- The weak maximum principle identifies f with its ball integral.
  have same (u) (hu : u ∈ ball x r) : f u = ∫ w, g w * ballKernel x r u w ∂surface X := by
    apply Eq.trans _ (val u hu).2.2
    exact le_antisymm
      (sub_nonpos.mp (maximum (f := f - poisson x r f) isOpen_ball isBounded_ball (h.sub harm)
        (c.sub cont) (fun p hp => sub_nonpos.mpr (edge hp).ge) hu))
      (sub_nonpos.mp (maximum (f := poisson x r f - f) isOpen_ball isBounded_ball (harm.sub h)
        (cont.sub c) (fun p hp => sub_nonpos.mpr (edge hp).le) hu))
  rw [same z inside, same x (mem_ball_self pr),
    ← integral_sub (int _ inside) (int _ (mem_ball_self pr))]
  apply le_trans (norm_integral_le_of_norm_le (integrable_const (μ := surface X) (M*ε)) ?_)
  · simp
  filter_upwards with w
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (bound _ (maps w)) (hz w (mem_univ _)).le (norm_nonneg _)
    ((norm_nonneg _).trans (bound _ (maps w)))

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior

namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior
open Chapter01 Chapter02 InnerProductSpace Complex BoundaryArea Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace
variable {n : ℕ} {D : Set (Space n)}

abbrev Trace (D : Set (Space n)) := TraceL2 (smoothSurfaceMeasure D)

-- Keep the L² trace and a continuous harmonic extension together.
def HarmonicTrace (D : Set (Space n)) (F : Trace D) (f : E n → ℂ) :=
  HarmonicOnNhd f (domain D) ∧ ContinuousOn f (closure (domain D)) ∧
  (fun p => f (includeSurface D p)) =ᵐ[smoothSurfaceMeasure D] F

variable {F G : Trace D} {f g : E n → ℂ}
lemma HarmonicTrace.add (h : HarmonicTrace D F f) (k : HarmonicTrace D G g) :
    HarmonicTrace D (F+G) (f+g) := by
  refine ⟨h.1.add k.1, h.2.1.add k.2.1, ?_⟩
  filter_upwards [h.2.2, k.2.2, Lp.coeFn_add F G] with p hf hg eq
  exact (congrArg₂ (· + ·) hf hg).trans eq.symm

lemma HarmonicTrace.sub (h : HarmonicTrace D F f) (k : HarmonicTrace D G g) :
    HarmonicTrace D (F-G) (f-g) := by
  refine ⟨h.1.sub k.1, h.2.1.sub k.2.1, ?_⟩
  filter_upwards [h.2.2, k.2.2, Lp.coeFn_sub F G] with p hf hg eq
  exact (congrArg₂ (· - ·) hf hg).trans eq.symm

lemma HarmonicTrace.smul (h : HarmonicTrace D F f) (a : ℂ) : HarmonicTrace D (a • F) (a • f) := by
  let T := a • ContinuousLinearMap.id ℝ ℂ
  refine ⟨h.1.comp_CLM T, h.2.1.const_smul a, ?_⟩
  filter_upwards [h.2.2, Lp.coeFn_smul a F] with p hf eq
  exact (congrArg (a • ·) hf).trans eq.symm

def harmonicTraces (D : Set (Space n)) : Submodule ℂ (Trace D) where
  carrier := {F | ∃ f, HarmonicTrace D F f}
  zero_mem' := ⟨_, harmonicOnNhd_const 0, continuousOn_const, (Lp.coeFn_zero _ _ _).symm⟩
  add_mem' := by
    rintro F G ⟨f, h⟩ ⟨g, k⟩
    exact ⟨_, h.add k⟩
  smul_mem' := by
    rintro a F ⟨f, h⟩
    exact ⟨_, h.smul a⟩

def RepresentsTrace (D : Set (Space n)) (x : E n) (P : Trace D) :=
  P ∈ (harmonicTraces D).topologicalClosure ∧
    ∀ F f, HarmonicTrace D F f → ⟪P, F⟫_ℂ = f x

-- An extension to all L² traces need not be unique. Projection onto
-- the closed span of harmonic traces removes that choice.
lemma evaluation_vector [NeZero n] (smooth : SmoothBoundary D) (b : Bornology.IsBounded D)
    (x : E n) (hx : x ∈ domain D) : ∃ P, RepresentsTrace D x P := by
  obtain ⟨r, pos, inside⟩ := Metric.isOpen_iff.mp (smooth_domain smooth).1 _ hx
  obtain ⟨C, pc, estimateAt⟩ := evaluation_bound smooth b pos
  have agrees {F : Trace D} {f g : E n → ℂ} (h : HarmonicTrace D F f) (k : HarmonicTrace D F g) :
      f x = g x := by
    have diff := h.sub k
    have le := estimateAt _ inside _ diff.1 diff.2.1 _ diff.2.2
    simpa [sub_eq_zero] using le
  let A := harmonicTraces D
  have chooseTrace (u : A) : ∃ f, HarmonicTrace D u.val f := u.property
  choose lift good using chooseTrace
  let L : A →ₗ[ℂ] ℂ := {
    toFun u := lift u x
    map_add' u v := agrees (g := lift u + lift v) (good (u+v)) ((good u).add (good v))
    map_smul' c u := agrees (g := c • lift u) (good (c • u)) ((good u).smul c) }
  have bound (u : A) : ‖L u‖ ≤ C * ‖u‖ :=
    estimateAt _ inside _ (good u).1 (good u).2.1 _ (good u).2.2
  obtain ⟨T, ext, _⟩ := exists_extension_norm_eq A (L.mkContinuous C bound)
  let K := A.topologicalClosure
  letI : CompleteSpace K := A.isClosed_topologicalClosure.completeSpace_coe
  let R := (toDual ℂ (Trace D)).symm T
  refine ⟨K.starProjection R, (K.orthogonalProjectionOnto R).property, ?_⟩
  intro F f h
  have m : F ∈ A := ⟨f, h⟩
  have eq := Submodule.starProjection_inner_eq_zero (K := K) R F (A.le_topologicalClosure m)
  rw [inner_sub_left, sub_eq_zero] at eq
  rw [← eq]
  exact ((toDual_symm_apply).trans (ext ⟨F, m⟩)).trans (agrees (good ⟨F, m⟩) h)

-- A bound tested on harmonic traces extends by closure. Test on
-- P-Q itself to estimate the norm of the difference of the vectors.
lemma distance_bound {x y : E n} {P Q : Trace D} (p : RepresentsTrace D x P)
    (q : RepresentsTrace D y Q) {ε : ℝ} (nonneg : 0 ≤ ε)
    (le : ∀ F f, HarmonicTrace D F f → ‖f x - f y‖ ≤ ε * ‖F‖) : dist P Q ≤ ε := by
  let L := P - Q
  let K := harmonicTraces D
  have sub : (K : Set (Trace D)) ⊆ {F | ‖⟪L, F⟫_ℂ‖ ≤ ε * ‖F‖} := by
    intro F m
    obtain ⟨f, h⟩ := m
    change ‖⟪P-Q, F⟫_ℂ‖ ≤ _
    rw [inner_sub_left, p.2 F f h, q.2 F f h]
    exact le _ _ h
  have closed : IsClosed {F : Trace D | ‖⟪L, F⟫_ℂ‖ ≤ ε * ‖F‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have m : L ∈ closure (K : Set (Trace D)) := K.topologicalClosure.sub_mem p.1 q.1
  have h : ‖⟪L, L⟫_ℂ‖ ≤ ε * ‖L‖ := closure_minimal sub closed m
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h
  rw [dist_eq_norm_sub]
  by_cases n : L = 0
  · change ‖L‖ ≤ ε
    rwa [n, norm_zero]
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr n)

lemma continuity [NeZero n] (smooth : SmoothBoundary D) (b : Bornology.IsBounded D)
    {P : E n → Trace D} (rep : ∀ x ∈ domain D, RepresentsTrace D x (P x)) :
    ContinuousOn P (domain D) := by
  intro x hx
  have opened := (smooth_domain smooth).1
  obtain ⟨R, hR, inside⟩ := Metric.isOpen_iff.mp opened _ hx
  let r := R/2
  have pr : 0 < r := half_pos hR
  have sub : closure (ball x r) ⊆ domain D := by
    rw [closure_ball _ pr.ne']
    exact (closedBall_subset_ball (half_lt_self hR)).trans inside
  have balls (p) (hp : p ∈ sphere x r) : ball p r ⊆ domain D := by
    intro q hq
    apply inside
    rw [mem_ball]
    have eq : r+r = R := add_halves _
    linarith [dist_triangle q p x, mem_sphere.mp hp, mem_ball.mp hq]
  obtain ⟨C, pc, bound⟩ := evaluation_bound smooth b pr
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff']
  intro ε pe
  let δ := ε/(4*C)
  have pd : 0 < δ := by unfold δ; positivity
  filter_upwards [oscillation (x := x) pr pd, opened.mem_nhds hx] with y hy mem
  apply lt_of_le_of_lt _ (half_lt_self pe)
  apply distance_bound (rep y mem) (rep x hx) (half_pos pe).le
  intro F f h
  have high (w) (hw : w ∈ sphere x r) : ‖f w‖ ≤ C * ‖F‖ :=
    bound w (balls w hw) f h.1 h.2.1 F h.2.2
  have localH := h.1.mono (subset_closure.trans sub)
  have cont := h.2.1.mono (sub.trans subset_closure)
  -- Apply the real oscillation estimate to both components, using
  -- the same L² bound on every point of the sphere.
  have hr := hy _ (localH.comp_CLM Complex.reCLM) (Complex.reCLM.continuous.comp_continuousOn cont)
    (C*‖F‖) (fun w hw => (Complex.abs_re_le_norm _).trans (high w hw))
  have hi := hy _ (localH.comp_CLM Complex.imCLM) (Complex.imCLM.continuous.comp_continuousOn cont)
    (C*‖F‖) (fun w hw => (Complex.abs_im_le_norm _).trans (high w hw))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  apply (add_le_add hr hi).trans_eq
  unfold δ
  field_simp
  ring

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Exterior
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Chapter02 InnerProductSpace Complex BoundaryArea Exterior Set Filter MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

/-- Lebl, p. 165, lines 35–36. A bounded smooth domain admits
continuous L² Poisson densities reproducing all harmonic functions
continuous on the closure. Connectedness is unnecessary here. -/
theorem p165_l35 {n : ℕ} [NeZero n] {D : Set (Space n)}
    (smooth : SmoothBoundary D) (b : Bornology.IsBounded D) :
    ∃ P : Space n → TraceL2 (smoothSurfaceMeasure D), DirichletData P := by
  have vectorAt (x : E n) : ∃ V, x ∈ domain D → RepresentsTrace D x V := by
    by_cases hx : x ∈ domain D
    · exact (evaluation_vector smooth b x hx).imp fun _ h _ => h
    exact ⟨0, fun h => (hx h).elim⟩
  choose P rep using vectorAt
  have maps : MapsTo (euclid n) D (domain D) := fun x hx => by
    change (euclid n).symm (euclid n x) ∈ D
    simpa
  refine ⟨P ∘ euclid n,
    (Exterior.continuity smooth b rep).comp (euclid n).continuous.continuousOn maps, ?_⟩
  intro f cont harmonic z hz
  let σ := smoothSurfaceMeasure D
  haveI : IsFiniteMeasure σ := (bounded_surface_measure smooth b).1
  have traceCont : Continuous (fun p : Surface D => f p.val) :=
    cont.comp_continuous continuous_subtype_val (fun p => frontier_subset_closure p.property)
  have m : MemLp (fun p : Surface D => f p.val) 2 σ := by
    obtain ⟨M, high⟩ := b.isCompact_closure.exists_bound_of_continuousOn cont
    exact MemLp.of_bound traceCont.aestronglyMeasurable M (ae_of_all _ fun p =>
      high p.val (frontier_subset_closure p.property))
  have good : HarmonicTrace D (m.toLp _) (f ∘ (euclid n).symm) := by
    refine ⟨harmonic, cont.comp (euclid n).symm.continuous.continuousOn ?_, ?_⟩
    · exact (mapsTo_preimage _ _).closure (euclid n).symm.continuous
    filter_upwards [m.coeFn_toLp] with p hp
    simpa [includeSurface] using hp.symm
  have eq := (rep _ (maps hz)).2 _ _ good
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, L2.inner_def,
    RCLike.inner_apply] at eq
  apply Eq.trans _ eq
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with p hp
  exact congrArg (· * conj (P (euclid n z) p)) hp.symm

abbrev SmoothPoissonReproduction := @p165_l35
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
