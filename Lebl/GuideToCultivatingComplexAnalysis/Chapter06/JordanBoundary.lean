import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Algebra.Field.Periodic
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Riemann
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Separation
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Angles
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ExtendFrom
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
namespace JordanBoundary
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 MeasureTheory
open scoped Topology ENNReal Real
variable {U V : Set ℂ} {p : ℂ} {f g : ℂ → ℂ} {r : ℝ}

variable {x y : ℂ} {K : Set ℂ}

lemma sameBranch {X : Type} [TopologicalSpace X] {S : Set X} {l m : X → ℂ}
    (connected : IsPreconnected S) (a : ContinuousOn l S) (b : ContinuousOn m S)
    (eq : ∀ z ∈ S, exp (l z) = exp (m z)) {w : X} (hw : w ∈ S) (start : l w = m w) :
    EqOn l m S :=
  isCoveringMap_exp.eqOn_of_comp_eqOn connected a b
    (fun z hz => Subtype.ext (eq z hz)) hw start

/-- A nonvanishing function on the plane cannot agree with z - x around
a whole circle centered at x. Compare its continuous logarithm with a turn. -/
lemma turnImpossible {h : ℂ → ℂ} (cont : Continuous h) (nonzero : ∀ z, h z ≠ 0)
    (pos : 0 < r) (around : ∀ z, dist z x = r → h z = z - x) : False := by
  let H : C(ℂ, ℂ) := ⟨h, cont⟩
  obtain ⟨l, ⟨_, liftEq⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    H (a₀ := x) (exp_log (nonzero x)) (fun z => nonzero z)
  let circle := fun t : ℝ => x + r * exp (t * I)
  have lift (t : ℝ) : exp (l (circle t)) = r * exp (t * I) := by
    have radius : dist (circle t) x = r := by
      simp [circle, dist_eq_norm, abs_of_pos pos]
    exact (congrFun liftEq _).trans ((around _ radius).trans (add_sub_cancel_left ..))
  have eq : EqOn (fun t => l (circle t)) (fun t : ℝ => l (circle 0) + t * I) univ := by
    apply sameBranch isPreconnected_univ (by unfold circle; fun_prop) (by fun_prop) _ (mem_univ 0)
    · simp
    intro t _
    rw [exp_add, lift, lift]
    simp
  have periodic : circle (2 * π) = circle 0 := by simp [circle, exp_two_pi_mul_I]
  have impossible := eq (mem_univ (2 * π))
  dsimp only at impossible
  rw [periodic] at impossible
  have nz : ((↑(2 * π : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero
  exact nz (add_left_cancel (show l (circle 0) + ↑(2 * π : ℝ) * I = l (circle 0) + 0 by
    rw [add_zero]; exact impossible.symm))

def RatioLog (S : Set ℂ) (x y : ℂ) :=
  ∃ L : ℂ → ℂ, ContinuousOn L S ∧ ∀ z ∈ S, exp (L z) = (z - x) / (z - y)

/-- A branch on the frontier prevents separation of x from y. If y were
outside, paste a nonvanishing replacement for z - x throughout U. -/
lemma cannotSeparate (bound : U ⊆ ball x r) (pos : 0 < r) (inside : x ∈ U)
    (h : RatioLog (frontier U) x y) : y ∈ U := by
  classical
  by_contra outside
  obtain ⟨l, c, e⟩ := h
  obtain ⟨L, extension⟩ := ContinuousMap.exists_restrict_eq isClosed_frontier
    (⟨_, continuousOn_iff_continuous_restrict.mp c⟩ : C(↥(frontier U), ℂ))
  let H := U.piecewise (fun z => exp (L z) * (z-y)) (fun z => z-x)
  have agree : ∀ z ∈ frontier U, exp (L z) * (z-y) = z-x := by
    intro z hz
    have value : L z = l z := DFunLike.congr_fun extension ⟨z, hz⟩
    rw [value, e z hz]
    by_cases eq : z = y
    · have bad := e z hz
      rw [eq, sub_self, div_zero] at bad
      exact (exp_ne_zero _ bad).elim
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr eq)
  have nonzero (z : ℂ) : H z ≠ 0 := by
    by_cases hz : z ∈ U
    · rw [show H z = _ from U.piecewise_eqOn _ _ hz]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.mpr fun eq => outside (eq ▸ hz))
    simp only [H, piecewise_eq_of_notMem _ _ _ hz]
    exact sub_ne_zero.mpr fun eq => hz (eq.symm ▸ inside)
  refine turnImpossible (x := x) (Continuous.piecewise agree (by fun_prop) (by fun_prop))
    nonzero pos ?_
  intro z hz
  have out : z ∉ U := fun k => (mem_ball.mp (bound k)).ne hz
  simp [out]

lemma localLog (near : dist y x < r) (free : ∀ z ∈ K, r ≤ dist z x) : RatioLog K y x := by
  let h := fun z : ℂ => 1 + (x - y) / (z - x)
  have far (z) (hz : z ∈ K) : ‖x - y‖ < ‖z - x‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x y]
    exact near.trans_le (free z hz)
  have nz (z) (hz : z ∈ K) := norm_pos_iff.mp ((norm_nonneg _).trans_lt (far z hz))
  have good (z) (hz : z ∈ K) : h z ∈ slitPlane := by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (nz z hz))).mpr (far z hz)
  refine ⟨log ∘ h, ?_, ?_⟩
  · have cont : ContinuousOn h K :=
      continuousOn_const.add (continuousOn_const.div (continuousOn_id.sub continuousOn_const) nz)
    exact fun z hz => (continuousAt_clog (good z hz)).comp_continuousWithinAt (cont z hz)
  intro z hz
  rw [Function.comp_apply, exp_log (slitPlane_ne_zero (good z hz))]
  unfold h
  field_simp [nz z hz]
  ring

lemma RatioLog.symm (h : RatioLog K x y) : RatioLog K y x := by
  obtain ⟨l, c, e⟩ := h
  exact ⟨fun z => -l z, c.neg, fun z hz => by rw [exp_neg, e z hz, inv_div]⟩

lemma RatioLog.trans {w : ℂ} (a : RatioLog K w x) (b : RatioLog K x y)
    (away : x ∉ K) : RatioLog K w y := by
  obtain ⟨l, c, e⟩ := a
  obtain ⟨m, d, f⟩ := b
  refine ⟨fun z => l z + m z, c.add d, fun z hz => ?_⟩
  have nz : z - x ≠ 0 := sub_ne_zero.mpr fun eq => away (eq ▸ hz)
  rw [exp_add, e z hz, f z hz, div_mul_div_cancel₀ nz]

/-- Move the second point through U by small steps, adding principal
logarithms. This gives a branch on the whole frontier. -/
lemma boundaryLog (o : IsOpen U) (connected : IsPreconnected U) (a : x ∈ U) (b : y ∈ U) :
    RatioLog (frontier U) x y := by
  let A := {z ∈ U | RatioLog (frontier U) x z}
  let B := {z ∈ U | ¬ RatioLog (frontier U) x z}
  have out {z} (hz : z ∈ U) : z ∉ frontier U := fun k => k.2 (mem_interior_iff_mem_nhds.mpr (o.mem_nhds hz))
  have step (z) (hz : z ∈ U) : ∃ r > 0, ball z r ⊆ U ∧ ∀ w ∈ ball z r,
      RatioLog (frontier U) x z ↔ RatioLog (frontier U) x w := by
    obtain ⟨r, pos, sub⟩ := Metric.isOpen_iff.mp o z hz
    refine ⟨r, pos, sub, fun w hw => ?_⟩
    have t : RatioLog (frontier U) w z :=
      localLog (mem_ball.mp hw) fun t ht => not_lt.mp fun lt => out (sub (mem_ball.mpr lt)) ht
    exact ⟨fun k => k.trans t.symm (out hz), fun k => k.trans t (out (sub hw))⟩
  have openA : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, pos, sub, eq⟩ := step z hz.1
    exact ⟨r, pos, fun w hw => ⟨sub hw, (eq w hw).mp hz.2⟩⟩
  have openB : IsOpen B := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, pos, sub, eq⟩ := step z hz.1
    exact ⟨r, pos, fun w hw => ⟨sub hw, mt (eq w hw).mpr hz.2⟩⟩
  have start : RatioLog (frontier U) x x := by
    refine ⟨fun _ => 0, continuousOn_const, fun z hz => ?_⟩
    rw [exp_zero, div_self (sub_ne_zero.mpr fun (eq : z = x) => out a (eq ▸ hz))]
  have disj : Disjoint A B := disjoint_left.mpr fun _ i j => j.2 i.2
  have cover : U ⊆ A ∪ B := fun z h => (em (RatioLog (frontier U) x z)).imp
    (fun k => ⟨h, k⟩) (fun k => ⟨h, k⟩)
  exact ((connected.subset_or_subset openA openB disj cover).resolve_right
    (fun sub => (sub a).2 start) b).2

/-- Match two logarithms by an additive constant on a connected set
containing every point at which the branches must agree. -/
lemma pasteLog {S T D : Set ℂ} (a : IsClosed S) (b : IsClosed T)
    (first : RatioLog S x y) (second : RatioLog D x y) (small : T ⊆ D)
    (c : IsConnected K) (left : K ⊆ S) (right : K ⊆ D)
    (cover : S ∩ T ⊆ K) : RatioLog (S ∪ T) x y := by
  classical
  obtain ⟨l, lc, le⟩ := first
  obtain ⟨m, mc, me⟩ := second
  obtain ⟨w, hw⟩ := c.nonempty
  let n := fun z => m z - m w + l w
  have nc : ContinuousOn n D := (mc.sub continuousOn_const).add continuousOn_const
  have ne (z) (hz : z ∈ D) : exp (n z) = (z - x) / (z - y) := by
    unfold n
    rw [exp_add, exp_sub, le w (left hw), ← me w (right hw),
      div_mul_cancel₀ _ (exp_ne_zero _), me z hz]
  have eq : EqOn l n K := sameBranch c.isPreconnected (lc.mono left) (nc.mono right)
    (fun z hz => (le z (left hz)).trans (ne z (right hz)).symm) hw (by simp [n])
  have matchT : EqOn (S.piecewise l n) n T := by
    intro z hz
    by_cases h : z ∈ S
    · exact (S.piecewise_eqOn _ _ h).trans (eq (cover ⟨h, hz⟩))
    simp [h]
  refine ⟨S.piecewise l n, (lc.congr (S.piecewise_eqOn _ _)).union_of_isClosed
    ((nc.mono small).congr matchT) a b, ?_⟩
  rintro z (hz | hz)
  · rw [S.piecewise_eqOn _ _ hz, le z hz]
  · rw [matchT hz, ne z (small hz)]

/-- A continuous simple closed curve, parametrized with period one. -/
def JordanCurve (S : Set ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, Continuous γ ∧ Function.Periodic γ 1 ∧
    (∀ s t, s < t → t < s + 1 → γ s ≠ γ t) ∧ range γ = S

/-- Removing sufficiently short terminal arcs around p leaves a compact
connected arc containing every boundary point outside the given ball. -/
lemma longArc (curve : JordanCurve K) (point : p ∈ K) (pos : 0 < r) :
    ∃ A : Set ℂ, IsConnected A ∧ IsCompact A ∧ A ⊆ K ∧ p ∉ A ∧
      K ∩ (ball p r)ᶜ ⊆ A := by
  obtain ⟨γ, cont, period, simple, rfl⟩ := curve
  obtain ⟨a, rfl⟩ := point
  obtain ⟨δ, good, sub⟩ := Metric.mem_nhds_iff.mp
    (cont.continuousAt (ball_mem_nhds (γ a) pos))
  let d := min δ (1/2)
  have hd : 0 < d := lt_min good (by norm_num)
  have small : d ≤ δ := min_le_left _ _
  have ordered : a + d ≤ a + 1 - d := by linarith [show d ≤ 1/2 from min_le_right _ _]
  refine ⟨γ '' Icc (a + d) (a + 1 - d), (isConnected_Icc ordered).image _ cont.continuousOn,
    isCompact_Icc.image cont, image_subset_range _ _, ?_, ?_⟩
  · rintro ⟨t, ht, eq⟩
    exact simple a t (by linarith [ht.1]) (by linarith [ht.2]) eq.symm
  rintro z ⟨hz, far⟩
  rw [← period.image_Icc one_pos a] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra! lt
    apply far
    apply sub
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1]
  · by_contra! lt
    apply far
    rw [← period.sub_eq t]
    apply sub
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.2]

lemma smallComponent (o : IsOpen U) (connected : IsPreconnected U)
    (curve : JordanCurve (frontier U)) (point : p ∈ frontier U) (pos : 0 < r) :
    ∃ C ∈ 𝓝[U] p, C ⊆ ball p r ∧ C ⊆ U ∧ IsPreconnected C := by
  obtain ⟨A, conn, compact, part, missing, cover⟩ := longArc curve point pos
  obtain ⟨δ, positive, free⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds missing)
  let d := min δ r
  have hd : 0 < d := lt_min positive pos
  have smaller : ball p d ⊆ ball p r := ball_subset_ball (min_le_right _ _)
  obtain ⟨w, hw, inside⟩ := mem_closure_iff_nhds.mp point.1 _ (ball_mem_nhds _ hd)
  let C := connectedComponentIn (U ∩ ball p r) w
  have cw : w ∈ U ∩ ball p r := ⟨inside, smaller hw⟩
  have sub : C ⊆ U ∩ ball p r := connectedComponentIn_subset _ _
  have bound : C ⊆ ball w (r + r) := fun z hz => mem_ball.mpr <|
    (dist_triangle z p w).trans_lt (add_lt_add (mem_ball.mp (sub hz).2)
      (by rw [dist_comm]; exact mem_ball.mp cw.2))
  refine ⟨C, ?_, sub.trans inter_subset_right, sub.trans inter_subset_left,
    isPreconnected_connectedComponentIn⟩
  apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hd))
    (self_mem_nhdsWithin : U ∈ 𝓝[U] p))
  rintro z ⟨hz, hu⟩
  have away (t) (ht : t ∈ (ball p d)ᶜ) : d ≤ dist t p := not_lt.mp ht
  have outside : RatioLog (ball p d)ᶜ w z :=
    (localLog (mem_ball.mp hw) away).trans (localLog (mem_ball.mp hz) away).symm
      (not_not.mpr (mem_ball_self hd))
  have glued := pasteLog isClosed_frontier isOpen_ball.isClosed_compl
    (boundaryLog o connected inside hu) outside (compl_subset_compl.mpr smaller) conn part
    (fun _ ha hit => free (ball_subset_ball (min_le_left δ r) hit) ha) cover
  have frontierSub : frontier C ⊆ frontier U ∪ (ball p r)ᶜ := by
    have edge := componentFrontier (o.inter isOpen_ball).isClosed_compl
      (x := w) (not_not.mpr cw)
    rw [compl_compl] at edge
    intro t ht
    by_cases h : t ∈ ball p r
    · exact .inl ⟨closure_mono (sub.trans inter_subset_left) ht.1, fun i =>
        edge ht ⟨interior_subset i, h⟩⟩
    exact .inr h
  obtain ⟨L, lc, ll⟩ := glued
  exact cannotSeparate bound (add_pos pos pos) (mem_connectedComponentIn cw)
    ⟨L, lc.mono frontierSub, fun t ht => ll t (frontierSub ht)⟩

lemma determinant {z : ℂ} (d : DifferentiableAt ℂ g z) :
    |(fderiv ℝ g z).det| = ‖deriv g z‖ ^ 2 := by
  have matrix : LinearMap.toMatrix basisOneI basisOneI (fderiv ℝ g z).toLinearMap =
      Jacobian g z := by
    ext i j
    rw [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI]
    fin_cases i <;> fin_cases j <;> rfl
  change |LinearMap.det (fderiv ℝ g z).toLinearMap| = _
  rw [← LinearMap.det_toMatrix basisOneI, matrix, (p036_l03 d).1, abs_of_nonneg (sq_nonneg _)]

def collar (g : ℂ → ℂ) (p : ℂ) (r : ℝ) := disc ∩ g ⁻¹' ball p r

lemma openCollar (d : Holomorphic g disc) (p : ℂ) (r : ℝ) :
    IsOpen (collar g p r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (discOpen.mem_nhds hx.1) ((d x hx.1).continuousAt
    (isOpen_ball.mem_nhds hx.2))

lemma finiteDisc : volume disc ≠ ∞ := by
  rw [unitDisc, Complex.volume_ball]
  finiteness

lemma discArea (p : ℂ) (hr : 0 < r) :
    volume.real (ball p r) = r^2 * π := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le]
  rfl

/-- Restrict the area formula to points mapped into the small disc. -/
lemma energy (d : Holomorphic g disc) (inj : InjOn g disc) (p : ℂ) (hr : 0 < r) :
    IntegrableOn (fun z => ‖deriv g z‖ ^ 2) (collar g p r) ∧
    (∫ z in collar g p r, ‖deriv g z‖ ^ 2) ≤ r^2 * π := by
  have meas := (openCollar d p r).measurableSet
  have diff (z) (hz : z ∈ collar g p r) : HasFDerivWithinAt g (fderiv ℝ g z)
      (collar g p r) z := (d z hz.1).real_of_complex.hasFDerivAt.hasFDerivWithinAt
  have one := inj.mono (show collar g p r ⊆ disc from inter_subset_left)
  have image : g '' collar g p r ⊆ ball p r := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  have finite : volume (g '' collar g p r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono image) measure_ball_lt_top).ne
  have eq : (fun z => |(fderiv ℝ g z).det| • (1 : ℝ)) =ᵐ[volume.restrict (collar g p r)]
      (fun z => ‖deriv g z‖ ^ 2) := by
    filter_upwards [ae_restrict_mem meas] with z hz
    simp only [smul_eq_mul, mul_one, determinant (d z hz.1)]
  have integrable := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume meas diff one (fun _ => (1 : ℝ))).mp (integrableOn_const finite)
  have area := integral_image_eq_integral_abs_det_fderiv_smul
    volume meas diff one (fun _ => (1 : ℝ))
  refine ⟨integrable.congr eq, ?_⟩
  rw [← integral_congr_ae eq, ← area, setIntegral_const, smul_eq_mul, mul_one,
    ← discArea p hr]
  exact measureReal_mono image

lemma vanishing (d : Holomorphic g disc) (avoids : ∀ z ∈ disc, g z ≠ p) :
    Tendsto (fun r => volume.real (collar g p r)) (𝓝[>] 0) (𝓝 0) := by
  let bound : ℂ → ℝ := disc.indicator 1
  have integrable : Integrable bound volume :=
    (integrable_indicator_iff discOpen.measurableSet).mpr (integrableOn_const finiteDisc)
  have limit : Tendsto (fun r => ∫ z : ℂ, (collar g p r).indicator (1 : ℂ → ℝ) z)
      (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence bound _ _ integrable
    · exact Eventually.of_forall fun z => by
        apply tendsto_const_nhds.congr'
        by_cases hz : z ∈ disc
        · filter_upwards [(show ∀ᶠ r in 𝓝[>] (0 : ℝ), r < dist (g z) p from
            (eventually_lt_nhds (dist_pos.mpr (avoids z hz))).filter_mono nhdsWithin_le_nhds)] with r hr
          exact (indicator_of_notMem (show z ∉ collar g p r from
            fun h => hr.not_ge (mem_ball.mp h.2).le) _).symm
        exact Eventually.of_forall fun r =>
          (indicator_of_notMem (show z ∉ collar g p r from fun h => hz h.1) _).symm
    · exact Eventually.of_forall fun r =>
        (aestronglyMeasurable_const.indicator (openCollar d p r).measurableSet)
    · refine Eventually.of_forall fun r => Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ collar g p r
      · simp [bound, indicator_of_mem hz, indicator_of_mem hz.1]
      rw [indicator_of_notMem hz, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) z
  simp_rw [integral_indicator_one (openCollar d _ _).measurableSet, integral_zero] at limit
  exact limit

/-- On a chord, this dominates twice the speed of g divided by the radius.
The two terms have small area integrals for large c and then small r. -/
def charge (g : ℂ → ℂ) (p : ℂ) (r c : ℝ) : ℂ → ℝ :=
  (collar g p r).indicator (fun z => c + ‖deriv g z‖ ^ 2 / (c * r^2))

lemma smallCharge (d : Holomorphic g disc) (inj : InjOn g disc)
    (avoids : ∀ z ∈ disc, g z ≠ p) {L : ℝ} (width : 0 < L) :
    ∃ c > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (charge g p r c) volume ∧
      (∫ z, charge g p r c z) < L := by
  let c := (π + 1) / L
  have pos : 0 < c := div_pos (by positivity) width
  have gap : π / c < L := by
    rw [div_lt_iff₀ pos, show L * c = π + 1 from mul_div_cancel₀ _ width.ne']
    exact lt_add_one _
  refine ⟨c, pos, ?_⟩
  have limit : Tendsto (fun r => volume.real (collar g p r) * c + π / c)
      (𝓝[>] 0) (𝓝 (π / c)) := by
    simpa using ((vanishing d avoids).mul_const c).add_const (π / c)
  filter_upwards [limit.eventually (gt_mem_nhds gap), self_mem_nhdsWithin] with r small positive
  have hr : 0 < r := positive
  have meas := (openCollar d p r).measurableSet
  obtain ⟨finiteEnergy, area⟩ := energy d inj p hr
  have finite : volume (collar g p r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) (lt_top_iff_ne_top.mpr finiteDisc)).ne
  have const : IntegrableOn (fun _ => c) (collar g p r) := integrableOn_const finite
  refine ⟨(integrable_indicator_iff meas).mpr (const.add (finiteEnergy.div_const (c * r^2))), ?_⟩
  unfold charge
  rw [integral_indicator meas, integral_add const (finiteEnergy.div_const _),
    setIntegral_const, smul_eq_mul, integral_div]
  apply lt_of_le_of_lt _ small
  apply add_le_add le_rfl
  exact (div_le_div_of_nonneg_right area (by positivity : 0 ≤ c * r^2)).trans
    (by field_simp; exact le_rfl)

/-- Stop at the nearest point of an intermediate level, so the whole
segment up to that point stays inside the prescribed collar. -/
lemma firstLevel {u : ℝ → ℝ} {y a : ℝ} (cont : ContinuousOn u (uIcc y 0))
    (low : u y < a) (high : a ≤ u 0) :
    ∃ t ∈ uIcc y 0, u t = a ∧ ∀ v ∈ uIcc y t, u v ≤ a := by
  let K := uIcc y 0 ∩ u ⁻¹' Ici a
  have compact : IsCompact K := isCompact_uIcc.of_isClosed_subset
    ((isCompact_uIcc.isClosed).isClosed_le continuousOn_const cont) inter_subset_left
  have hit : K.Nonempty := by
    obtain ⟨t, ht, eq⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc
      right_mem_uIcc cont (show a ∈ Icc (u y) (u 0) from ⟨low.le, high⟩)
    exact ⟨t, ht, eq.ge⟩
  obtain ⟨t, ht, best⟩ := compact.exists_isMinOn hit
    (show ContinuousOn (fun s => |s-y|) K by fun_prop)
  suffices h : ∀ v ∈ uIcc y t, u v ≤ a from
    ⟨t, ht.1, le_antisymm (h t right_mem_uIcc) ht.2, h⟩
  intro v hv
  by_contra! outside
  have inner : uIcc y v ⊆ uIcc y 0 := uIcc_subset_uIcc left_mem_uIcc
    (uIcc_subset_uIcc left_mem_uIcc ht.1 hv)
  obtain ⟨s, hs, eq⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc
    right_mem_uIcc (cont.mono inner) (show a ∈ Icc (u y) (u v) from ⟨low.le, outside.le⟩)
  have closer : |t-y| ≤ |s-y| := best (show s ∈ K from ⟨inner hs, eq.ge⟩)
  have ne : v ≠ s := fun h => outside.ne (by rw [h, eq])
  rw [mem_uIcc] at hv hs
  rcases hv with h | h <;> rcases hs with j | j <;> grind

def vertical (x y : ℝ) := (x : ℂ) + y * I

lemma chord {x y : ℝ} (hz : vertical x y ∈ disc) :
    MapsTo (vertical x) (uIcc y 0) disc := by
  intro s hs
  have normSq (t : ℝ) : ‖vertical x t‖ ^ 2 = x*x + t*t := by
    rw [← normSq_eq_norm_sq, Complex.normSq_apply]
    simp [vertical]
  have h : ‖vertical x y‖ < 1 := hz
  change ‖vertical x s‖ < 1
  rw [mem_uIcc] at hs
  have square : s*s ≤ y*y := by rcases hs with h | h <;> nlinarith
  nlinarith [normSq y, normSq s, norm_nonneg (vertical x y)]

lemma charge_pos (g : ℂ → ℂ) (p : ℂ) (r : ℝ) {c : ℝ} (pos : 0 < c) :
    ∀ z, 0 ≤ charge g p r c z :=
  indicator_nonneg fun _ _ => add_nonneg pos.le (by positivity)

/-- A chord from a point very close to the omitted value back to the
middle diameter spends a fixed amount of the charge before leaving the
collar. The bound is independent of the thickness of the collar. -/
lemma cross {x y c : ℝ} (d : Holomorphic g disc) (hr : 0 < r) (hc : 0 < c)
    (hz : vertical x y ∈ disc) (near : dist (g (vertical x y)) p < r / 4)
    (away : r / 2 ≤ dist (g (vertical x 0)) p)
    (integrable : Integrable (fun t => charge g p r c (vertical x t)) volume) :
    1/2 ≤ ∫ t, charge g p r c (vertical x t) := by
  have path : Continuous (vertical x) := by unfold vertical; fun_prop
  have onLine := chord hz
  have cont : ContinuousOn (fun s => dist (g (vertical x s)) p) (uIcc y 0) := by
    simp_rw [dist_eq_norm]
    exact (((proposition_2_1_3 d).comp path.continuousOn onLine).sub
      (continuousOn_const (c := p))).norm
  obtain ⟨t, ht, level, within⟩ := firstLevel cont
    (show dist (g (vertical x y)) p < r/2 by linarith) away
  have sub : uIcc y t ⊆ uIcc y 0 := uIcc_subset_uIcc left_mem_uIcc ht
  let slope (s) := I * deriv g (vertical x s)
  have derivative (s) (hs : s ∈ uIcc y t) :
      HasDerivAt (g ∘ vertical x) (slope s) s := by
    have line : HasDerivAt (vertical x) I s := by
      simpa only [ofReal_one, one_mul] using! (((hasDerivAt_id' s).ofReal_comp).mul_const I).const_add
        (x : ℂ)
    exact (d _ (onLine (sub hs))).hasDerivAt.scomp s line
  have regular : ContinuousOn slope (uIcc y t) := by
    have cderiv : ContinuousOn (deriv g) disc :=
      fun z hz => (analytic discOpen d z hz).deriv.continuousAt.continuousWithinAt
    exact continuousOn_const.mul (cderiv.comp path.continuousOn (onLine.mono_left sub))
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt derivative regular.intervalIntegrable
  have difference : r/2 ≤ dist (g (vertical x t)) (g (vertical x y)) +
      dist (g (vertical x y)) p := by
    rw [← show dist (g (vertical x t)) p = r/2 from level]
    exact dist_triangle _ _ _
  have lower : r/4 ≤ ∫ s in uIoc y t, ‖slope s‖ := by
    have estimate := intervalIntegral.norm_integral_le_integral_norm_uIoc
      (a := y) (b := t) (μ := volume) (f := slope)
    rw [total, Function.comp_apply, Function.comp_apply, ← dist_eq_norm] at estimate
    linarith
  have estimate : (∫ s in uIoc y t, ‖slope s‖) ≤
      ∫ s in uIoc y t, (r/2) * charge g p r c (vertical x s) := by
    apply setIntegral_mono_on (regular.intervalIntegrable.norm.def')
      (integrable.const_mul _).integrableOn measurableSet_uIoc
    intro s hs
    have member : s ∈ uIcc y t := uIoc_subset_uIcc hs
    have inner : vertical x s ∈ collar g p r :=
      ⟨onLine (sub member), mem_ball.mpr ((within s member).trans_lt (half_lt_self hr))⟩
    unfold charge slope
    rw [indicator_of_mem inner, norm_mul, norm_I, one_mul]
    field_simp
    nlinarith [sq_nonneg (c*r - ‖deriv g (vertical x s)‖)]
  rw [integral_const_mul] at estimate
  have upper := setIntegral_le_integral (s := uIoc y t) integrable
    (Eventually.of_forall fun t => charge_pos g p r hc (vertical x t))
  exact le_trans ((le_of_mul_le_mul_left (by linarith) (half_pos hr))) upper

lemma coordinates (x y : ℝ) : measurableEquivRealProd.symm (x,y) = vertical x y := by
  rw [measurableEquivRealProd_symm_apply]
  apply Complex.ext <;> simp [vertical]

lemma chordCost {a b c : ℝ} (d : Holomorphic g disc) (hr : 0 < r) (hc : 0 < c)
    (finite : Integrable (charge g p r c) volume)
    (away : ∀ x ∈ Icc a b, r / 2 ≤ dist (g (vertical x 0)) p)
    (hits : ∀ x ∈ Icc a b, ∃ z ∈ disc, z.re = x ∧ dist (g z) p < r / 4) :
    (b-a)/2 ≤ ∫ z, charge g p r c z := by
  let F := charge g p r c ∘ measurableEquivRealProd.symm
  have split := volume_preserving_equiv_real_prod.symm
  have product : Integrable F ((volume : Measure ℝ).prod volume) :=
    (split.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr finite
  have eq : (∫ z, charge g p r c z) = ∫ x, ∫ y, F (x,y) :=
    (split.integral_comp measurableEquivRealProd.symm.measurableEmbedding _).symm.trans
      (integral_prod F product)
  rw [eq]
  have lower : (Icc a b).indicator (fun _ => (1/2 : ℝ)) ≤ᵐ[volume]
      fun x => ∫ y, F (x,y) := by
    filter_upwards [product.prod_right_ae] with x integrable
    by_cases inside : x ∈ Icc a b
    · rw [indicator_of_mem inside]
      obtain ⟨z, hz, re, close⟩ := hits x inside
      have value : vertical x z.im = z := by rw [← re]; exact re_add_im z
      simp only [F, Function.comp_apply, coordinates] at integrable ⊢
      exact cross (y := z.im) d hr hc (by rwa [value]) (by rwa [value]) (away x inside) integrable
    rw [indicator_of_notMem inside]
    exact integral_nonneg fun y => charge_pos g p r hc _
  have compare := integral_mono_ae
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne))
    product.integral_prod_left lower
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal'] at compare
  linarith [le_max_left (b-a) 0]

/-- No nontrivial interval of vertical chords can all have the same
omitted point in their image closures. -/
lemma noStrip (d : Holomorphic g disc) (inj : InjOn g disc)
    (avoids : ∀ z ∈ disc, g z ≠ p) {a b : ℝ} (ab : a < b)
    (hits : ∀ ε > 0, ∀ x ∈ Icc a b, ∃ z ∈ disc, z.re = x ∧ dist (g z) p < ε) : False := by
  have middle : MapsTo (fun x => vertical x 0) (Icc a b) disc := by
    intro x hx
    obtain ⟨z, hz, re, _⟩ := hits 1 one_pos x hx
    have value : vertical x z.im = z := by rw [← re]; exact re_add_im z
    exact chord (x := x) (y := z.im) (by rwa [value]) right_mem_uIcc
  have cont := (proposition_2_1_3 d).comp
    (show Continuous (fun x => vertical x 0) by unfold vertical; fun_prop).continuousOn middle
  have distances : ContinuousOn (fun x => dist (g (vertical x 0)) p) (Icc a b) := by
    simp_rw [dist_eq_norm]
    exact (cont.sub continuousOn_const).norm
  obtain ⟨x, hx, best⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) distances
  have away := dist_pos.mpr (avoids _ (middle hx))
  obtain ⟨c, hc, small⟩ := smallCharge d inj avoids (half_pos (sub_pos.mpr ab))
  obtain ⟨r, ⟨finite, cost⟩, hr, tiny⟩ := (small.and
    ((eventually_mem_nhdsWithin (s := Ioi 0)).and
      ((eventually_lt_nhds away).filter_mono nhdsWithin_le_nhds))).exists
  have pos : 0 < r := hr
  exact cost.not_ge (chordCost d pos hc finite
    (fun _ hy => ((half_lt_self pos).le.trans tiny.le).trans (best hy))
    (hits (r/4) (by positivity)))

/-- Arbitrarily small connected neighborhoods on the inside. -/
def ConnectedApproach (U : Set ℂ) (p : ℂ) : Prop :=
  ∀ ε > 0, ∃ C ∈ 𝓝[U] p, C ⊆ ball p ε ∧ C ⊆ U ∧ IsPreconnected C

lemma orderedImpossible (gate : ConnectedApproach U p) (outside : p ∉ U)
    (h : Biholomorphism f U disc) {u v : ℂ}
    (hu : MapClusterPt u (𝓝[U] p) f) (hv : MapClusterPt v (𝓝[U] p) f)
    (lt : u.re < v.re) : False := by
  obtain ⟨a, ua, av⟩ := exists_between lt
  obtain ⟨b, ab, bv⟩ := exists_between av
  obtain ⟨g, hg, inverse⟩ := inverseBio h
  refine noStrip (p := p) hg.2.1 hg.1.injOn (fun z hz eq => outside (eq ▸ hg.1.mapsTo hz)) ab ?_
  intro ε positive x hx
  obtain ⟨C, here, small, inside, connected⟩ := gate ε positive
  have approach : ∀ᶠ z in 𝓝[U] p, z ∈ C := here
  obtain ⟨s, left, hs⟩ := ((hu.frequently
    (continuous_re.continuousAt.eventually (gt_mem_nhds ua))).and_eventually approach).exists
  obtain ⟨t, right, ht⟩ := ((hv.frequently
    (continuous_re.continuousAt.eventually (lt_mem_nhds bv))).and_eventually approach).exists
  have cont : ContinuousOn (re ∘ f) C :=
    continuous_re.comp_continuousOn ((proposition_2_1_3 h.2.1).mono inside)
  obtain ⟨w, hw, hit⟩ := connected.intermediate_value hs ht cont
    (show x ∈ Icc (f s).re (f t).re from ⟨left.le.trans hx.1, hx.2.trans right.le⟩)
  exact ⟨f w, h.1.mapsTo (inside hw), hit, by rw [inverse.1 (inside hw)]; exact mem_ball.mp (small hw)⟩

lemma sameReal (gate : ConnectedApproach U p) (outside : p ∉ U)
    (h : Biholomorphism f U disc) {u v : ℂ}
    (hu : MapClusterPt u (𝓝[U] p) f) (hv : MapClusterPt v (𝓝[U] p) f) : u.re = v.re :=
  le_antisymm (le_of_not_gt (orderedImpossible gate outside h hv hu))
    (le_of_not_gt (orderedImpossible gate outside h hu hv))

lemma rotated (h : Biholomorphism f U disc) :
    Biholomorphism ((fun z => I * z) ∘ f) U disc := by
  obtain ⟨g, hg, inv⟩ := inverseBio h
  have into : MapsTo (fun z => I * z) disc disc := by
    intro z hz
    simpa [disc, norm_mul] using hz
  have back : MapsTo (fun z => -I * z) disc disc := by
    intro z hz
    simpa [disc, norm_mul] using hz
  have inverse : InvOn (g ∘ fun z => -I * z) ((fun z => I * z) ∘ f) U disc := by
    constructor
    · intro z hz
      simp only [Function.comp_apply, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, inv.1 hz]
    · intro z hz
      simp only [Function.comp_apply, inv.2 (back hz), ← mul_assoc, mul_neg, I_mul_I,
        neg_neg, one_mul]
  exact ⟨⟨into.comp h.1.mapsTo, inverse.1.injOn, inverse.2.surjOn (hg.1.mapsTo.comp back)⟩,
    fun z hz => (h.2.1 z hz).const_mul _, _, inverse,
    fun z hz => (hg.2.1 _ (back hz)).comp _ (by fun_prop)⟩

lemma extend (o : IsOpen U) (h : Biholomorphism f U disc)
    (approach : ∀ p ∈ frontier U, ConnectedApproach U p) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closure U) ∧ EqOn F f U := by
  refine ⟨extendFrom U f, continuousOn_extendFrom Subset.rfl ?_,
    fun _ hz => extendFrom_extends (proposition_2_1_3 h.2.1) _ hz⟩
  intro p hp
  by_cases inner : p ∈ U
  · exact ⟨f p, ((h.2.1 p inner).continuousAt.continuousWithinAt).tendsto⟩
  have gate := approach p (by rw [o.frontier_eq]; exact ⟨hp, inner⟩)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have bounded : ∀ᶠ z in 𝓝[U] p, f z ∈ closedBall (0 : ℂ) 1 :=
    eventually_mem_nhdsWithin.mono fun _ hz => ball_subset_closedBall
      (unitDisc ▸ (show f _ ∈ disc from h.1.mapsTo hz))
  obtain ⟨v, _, hv⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt
    (u := f) (f := 𝓝[U] p) (le_principal_iff.mpr bounded)
  refine ⟨v, (isCompact_closedBall _ _).tendsto_nhds_of_unique_mapClusterPt bounded ?_⟩
  intro u _ hu
  apply Complex.ext (sameReal gate inner h hu hv)
  have turn : Continuous (fun z => I * z) := by fun_prop
  have im := sameReal gate inner (rotated h)
    (hu.continuousAt_comp turn.continuousAt) (hv.continuousAt_comp turn.continuousAt)
  simpa [mul_re] using im


end JordanBoundary
open Chapter02 Set

/-- Remark 6.3.3. Continuous extension for an arbitrary Jordan curve.
This is a supplied proof. No boundary differentiability is needed. -/
theorem remark_6_3_3_jordan {U : Set ℂ} {f : ℂ → ℂ} (o : IsOpen U)
    (curve : JordanBoundary.JordanCurve (frontier U))
    (h : Biholomorphism f U disc) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closure U) ∧ EqOn F f U := by
  obtain ⟨g, hg, _⟩ := inverseBio h
  have conn : IsPreconnected disc := by
    rw [Chapter03.unitDisc]
    exact (convex_ball _ _).isPreconnected
  have connected : IsPreconnected U :=
    hg.1.image_eq ▸ conn.image g (proposition_2_1_3 hg.2.1)
  exact JordanBoundary.extend o h fun _ hp _ pos =>
    JordanBoundary.smallComponent o connected curve hp pos

abbrev ContinuousExtensionToJordanBoundary := @remark_6_3_3_jordan

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
