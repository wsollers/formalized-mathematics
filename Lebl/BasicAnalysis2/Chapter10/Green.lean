import Lebl.BasicAnalysis2.Chapter10.Jordan
import Lebl.BasicAnalysis2.Chapter09.Examples
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Metric MeasureTheory Filter Function Chapter08 Chapter09 InnerProductSpace Real
open scoped Topology Classical Matrix
abbrev Plane := X (Fin 2)
abbrev xy (x : E 2) : Plane := WithLp.ofLp x

structure Loop where
  a : ℝ
  b : ℝ
  path : ℝ → E 2
  pieces : Pieces path a b
  simple : SimplePath path a b
  closed : ClosedPath path a b

def Loop.trace (p : Loop) := (xy ∘ p.path) '' Icc p.a p.b
def definition_10_6_1 (s : Set Plane) :=
  Bornology.IsBounded s ∧ IsConnected s ∧ IsOpen s ∧ frontier s ⊆ closure (closure s)ᶜ ∧
    ∃ (n : ℕ) (p : Fin n → Loop), Pairwise (Disjoint on fun i => (p i).trace) ∧
      frontier s = ⋃ i, (p i).trace
abbrev PiecewiseDomain := definition_10_6_1 -- 128:13-16 A bounded connected open region, finitely many disjoint simple boundary loops, and exterior access at every boundary point.

theorem p128_l17 {s : Set Plane} (k : PiecewiseDomain s) {x : Plane} (h : x ∈ frontier s)
    {r : ℝ} (d : 0 < r) :
    (ball x r ∩ s).Nonempty ∧ (ball x r ∩ (closure s)ᶜ).Nonempty := by
  exact ⟨mem_closure_iff_nhds.mp h.1 _ (ball_mem_nhds x d),
    mem_closure_iff_nhds.mp (k.2.2.2.1 h) _ (ball_mem_nhds x d)⟩
abbrev BothSidesNearBoundary := @p128_l17 -- 128:17-19 Every neighborhood meets both the domain and the exterior of its closure, ruling out an internal slit.

theorem p128_l22 (p : Loop) {ω : Form 2} (w : OneFormOn ω (Trace p.path p.a p.b)) :
    let rev := fun t => p.a + p.b - t
    Trace (p.path ∘ rev) p.a p.b = Trace p.path p.a p.b ∧
      Work ω (p.path ∘ rev) p.a p.b = -Work ω p.path p.a p.b := by
  obtain ⟨v,h⟩ := Chapter09.reverseClock p.pieces.1
  exact ⟨Chapter09.p073_l35 v p.path,Chapter09.exercise_9_2_4_a p.pieces v h w⟩
abbrev ReverseBoundaryWork := @p128_l22 -- 128:21-22 Reversing the parameter keeps the boundary trace and negates its work.

def p128_l25 (v : Plane) : Plane := ![-v 1,v 0]
abbrev LeftNormal := p128_l25 -- 128:23-26 Rotate a tangent by a positive quarter turn.
def definition_10_6_2 (s : Set Plane) (p : Loop) :=
  ∀ t ∈ Ioo p.a p.b, ∀ v : E 2, HasDerivAt p.path v t →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), xy (p.path t) + ε • LeftNormal (xy v) ∈ s
abbrev PositiveLoop := definition_10_6_2 -- 128:23-28 On each differentiable arc the small positive normal offsets lie inside.
def p128_l28 (s : Set Plane) (p : Loop) := ¬PositiveLoop s p
abbrev NegativeLoop := p128_l28 -- 128:26-30 The opposite orientation is the nonpositive choice on one simple component.
theorem p128_l37 (v : Plane) :
    v 0*LeftNormal v 0 + v 1*LeftNormal v 1 = 0 ∧
    v 0*LeftNormal v 1 - v 1*LeftNormal v 0 = v 0^2+v 1^2 := by
  simp [LeftNormal,p128_l25]; constructor <;> ring
abbrev QuarterTurnSign := p128_l37 -- 128:37-39 The left normal is perpendicular and has positive determinant with every nonzero tangent.

theorem p129_l08 {γ : ℝ → E 2} {a b : ℝ} (p : Pieces γ a b) :
    volume ((xy ∘ γ) '' Icc a b) = 0 := by
  refine p.induct (P := fun u v => volume ((xy ∘ γ) '' Icc u v) = 0) ?_ ?_
  · intro u v w _ _ _ _ h k
    apply measure_mono_null _ (measure_union_null h k)
    rintro _ ⟨t,ht,rfl⟩
    exact (le_total t v).imp (fun z => ⟨t,⟨ht.1,z⟩,rfl⟩) (fun z => ⟨t,⟨z,ht.2⟩,rfl⟩)
  rintro u v _ _ ⟨_,w,⟨d,_⟩,_⟩
  let l := {z : Plane | z 0 ∈ Icc u v ∧ z 1 = 0}
  let F : Plane → Plane := fun z => xy (γ (z 0))
  have h : volume l = 0 := measure_mono_null (fun _ k => k.2)
    (Measure.pi_hyperplane (fun _ : Fin 2 => volume) 1 0)
  have e : DifferentiableOn ℝ F l := by
    intro z hz
    apply differentiableWithinAt_pi.mpr
    intro i
    exact ((vectorWithin.mp (d (z 0) hz.1) i).differentiableWithinAt).comp z
      (show DifferentiableWithinAt ℝ (fun y : Plane => y 0) l z by fun_prop)
      (fun _ hy => hy.1)
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume e h)
  rintro _ ⟨t,ht,rfl⟩; exact ⟨![t,0],⟨ht,rfl⟩,rfl⟩
abbrev TraceNull := @p129_l08 -- 129:7-22 Lift each regular arc from a line in the plane and use the differentiable null-image theorem.

theorem proposition_10_6_3 {s : Set Plane} (k : PiecewiseDomain s) : Jordan s := by
  obtain ⟨b,_,_,_,n,p,_,e⟩ := k
  apply fromBoundary b; rw [e]; exact measure_iUnion_null fun i => p129_l08 (p i).pieces
abbrev BoundaryLoopsJordan := @proposition_10_6_3 -- 129:5-22 Finite piecewise regular boundary gives Jordan measurability.

def p126_l09 (a b : ℝ) (f g : ℝ → ℝ) := {x : Plane | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (f (x 0)) (g (x 0))}
abbrev Strip := p126_l09 -- 126:7-15 Open strip between two graphs over an open interval.
def p129_l41 (s : Set Plane) :=
  ∃ (a b : ℝ) (f g : ℝ → ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧
    ContinuousOn g (Icc a b) ∧ s = Strip a b f g
abbrev TypeI := p129_l41 -- 129:41-48 Vertical fibers between two continuous graphs.
def p129_l49 (s : Set Plane) := TypeI ((fun p : Plane => ![p 1,p 0]) ⁻¹' s)
abbrev TypeII := p129_l49 -- 129:49-55 Exchange the axes to describe horizontal fibers.
def p129_l56 (s : Set Plane) := TypeI s ∧ TypeII s
abbrev TypeIII := p129_l56 -- 129:56-59 Both descriptions must exist for the same domain.
theorem p129_l58 {a b c d : ℝ} (h : a < b) (k : c < d) :
    TypeIII (Strip a b (fun _ => c) (fun _ => d)) := by
  refine ⟨⟨a,b,_,_,h,continuousOn_const,continuousOn_const,rfl⟩,
    ⟨c,d,fun _ => a,fun _ => b,k,continuousOn_const,continuousOn_const,?_⟩⟩
  ext x; simp [Strip,p126_l09,and_comm]
abbrev RectangleTypeIII := @p129_l58 -- 129:58-59 A rectangle uses constant endpoint functions in each direction.
theorem p131_l42 {z : E 2} (h : z ∈ punctured) : cross angular z 0 1 - cross angular z 1 0 = 0 :=
  sub_eq_zero.mpr ((Chapter09.p088_l08 z h).1.trans (Chapter09.p088_l08 z h).2.symm)
abbrev VortexCurl := @p131_l42 -- 131:41-46 The vortex has zero curl away from the origin.

theorem exercise_10_6_3 {U : Set (E 2)} (o : IsOpen U) {f : E 2 → ℝ}
    (d : ContDiffOn ℝ 2 f U) {n : ℕ} (p : Fin n → Loop)
    (k : ∀ i, MapsTo (p i).path (Icc (p i).a (p i).b) U) :
    ∑ i, Work (Differential f) (p i).path (p i).a (p i).b = 0 := by
  apply Finset.sum_eq_zero; intro i _
  have q : PotentialOn U (Differential f) f := ⟨d.of_le (by norm_num),fun _ _ => rfl⟩
  rw [Chapter09.exercise_9_3_3 o q (p i).pieces (k i),show (p i).path (p i).a = _ from (p i).closed,sub_self]
abbrev ExactBoundaryWork := @exercise_10_6_3 -- 133:14-21 Every component integrates a total differential to zero by endpoint cancellation.

def p132_l13 (f : ℂ → ℝ) (U : Set ℂ) := HarmonicOnNhd f U
abbrev HarmonicPlane := p132_l13 -- 132:13-18 On an open plane domain, harmonicity is local C² regularity and vanishing Laplacian.
theorem example_10_6_6 {U : Set ℂ} {f : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (h : HarmonicPlane f U) (d : 0 < r) (k : closedBall z r ⊆ U) :
    f z = circleAverage f z r ∧
      f z = (2*π*r)⁻¹ * ∫ t in (0:ℝ)..2*π, f (circleMap z r t)*r := by
  have e : circleAverage f z r = f z :=
    HarmonicOnNhd.circleAverage_eq (fun x hx => h x (k (by rwa [abs_of_pos d] at hx)))
  refine ⟨e.symm,?_⟩
  rw [← e,circleAverage_def,smul_eq_mul,intervalIntegral.integral_mul_const]
  field_simp [d.ne',pi_ne_zero]
abbrev HarmonicMean := @example_10_6_6 -- 132:13-133:5 Closed-disc containment gives the angular mean and its constant-speed arc-length form.
theorem p132_l68 {U : Set ℂ} {f : ℂ → ℝ} {z : ℂ} (o : IsOpen U) (a : z ∈ U)
    (h : HarmonicPlane f U) : ContinuousAt (circleAverage f z) 0 := by
  obtain ⟨δ,d,k⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds a)
  apply (continuousAt_const (y := f z)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) d] with r hr
  rw [mem_ball,Real.dist_eq,sub_zero] at hr
  exact HarmonicOnNhd.circleAverage_eq fun x hx => h x (k (closedBall_subset_ball hr hx))
abbrev CenterContinuity := @p132_l68 -- 132:68-83 The mean is constant throughout a neighborhood of radius zero.

theorem p132_l75 {U : Set ℂ} {f : ℂ → ℝ} {z : ℂ} {r : ℝ} (h : HarmonicPlane f U)
    (d : 0 < r) (k : closedBall z r ⊆ U) {t : ℝ} (v : t ∈ Ioo 0 r) :
    HasDerivAt (circleAverage f z) 0 t := by
  apply (hasDerivAt_const t (f z)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds v.1 v.2] with x u
  exact (example_10_6_6 h u.1 ((closedBall_subset_closedBall u.2.le).trans k)).1.symm
abbrev ConstantMeanDerivative := @p132_l75 -- 132:56-76 On every interval of admissible positive radii the circular average has zero derivative.

theorem exercise_10_6_6 {U : Set ℂ} {f : ℂ → ℝ} {p : ℂ} (o : IsOpen U)
    (c : IsConnected U) (h : HarmonicPlane f U) (m : p ∈ U) (k : ∀ x ∈ U, f x ≤ f p) :
    ∀ x ∈ U, f x = f p := by
  let A := {x ∈ U | f x = f p}
  have v : ContinuousOn f U := HarmonicOnNhd.continuousOn h
  have s : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz,e⟩
    obtain ⟨R,d,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hz)
    refine ⟨R,d,fun y hy => ⟨b hy,?_⟩⟩
    by_cases w : y = z
    · rwa [w]
    let r := dist y z
    have a : 0 < r := dist_pos.mpr w
    have t : closedBall z r ⊆ U := (closedBall_subset_ball (show r < R from hy)).trans b
    have l (x : ℝ) : circleMap z r x ∈ U :=
      t (sphere_subset_closedBall (circleMap_mem_sphere z a.le x))
    have q : y ∈ circleMap z r '' Ioc 0 (2*π) := by
      rw [image_circleMap_Ioc,abs_of_pos a,mem_sphere]
    obtain ⟨θ,u,eqy⟩ := q
    rw [← eqy]
    refine le_antisymm (k _ (l θ)) (le_of_not_gt fun lt => ?_)
    have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun x => f (circleMap z r x)) (g := fun _ => f p) two_pi_pos
      (v.comp (by fun_prop) (fun x _ => l x)) continuousOn_const
      (fun x _ => k _ (l x)) ⟨θ,Ioc_subset_Icc_self u,lt⟩
    have value := (example_10_6_6 h a t).1
    rw [e,circleAverage_def,smul_eq_mul] at value
    have eq := congrArg (fun x => (2*π)*x) value
    rw [mul_inv_cancel_left₀ two_pi_pos.ne'] at eq
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at strict
    exact strict.ne eq.symm
  have z : closure A ∩ U ⊆ A := by
    rintro x ⟨hx,hU⟩
    refine ⟨hU,?_⟩
    by_contra w
    have t := (v.continuousAt (o.mem_nhds hU)).preimage_mem_nhds
      (isOpen_ne.mem_nhds (show f x ≠ f p from w))
    obtain ⟨y,hy,he⟩ := mem_closure_iff_nhds.mp hx _ t
    exact hy he.2
  exact fun x hx => (c.isPreconnected.subset_of_closure_inter_subset s ⟨p,m,m,rfl⟩ z hx).2
abbrev HarmonicMaximum := @exercise_10_6_6 -- 133:40-42 A strict decrease anywhere on a small circle would lower the average. The maximum locus is open and relatively closed.

def p133_l43 (z : ℂ) := Real.log ‖z‖
abbrev LogRadius := p133_l43 -- 133:43-45 The logarithm of radial distance is considered off the origin.
theorem exercise_10_6_7_a : HarmonicPlane LogRadius {0}ᶜ :=
  fun z hz => (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz
abbrev HarmonicLogRadius := exercise_10_6_7_a -- 133:43-46 Log radius is harmonic because the identity is analytic and nonzero on the punctured plane.
theorem exercise_10_6_7_b : Tendsto LogRadius (𝓝[≠] 0) atBot :=
  Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
abbrev RadialLogLimit := exercise_10_6_7_b -- 133:47-49 Radial logarithms diverge downwards at the puncture.
theorem exercise_10_6_7_c : (∀ r > 0, circleAverage LogRadius 0 r = Real.log r) ∧
    Tendsto (circleAverage LogRadius 0) (𝓝[>] 0) atBot := by
  have h (r : ℝ) (d : 0 < r) : circleAverage LogRadius 0 r = Real.log r := by
    apply circleAverage_const_on_circle
    intro x hx
    rw [mem_sphere,dist_zero_right,abs_of_pos d] at hx
    rw [LogRadius,p133_l43,hx]
  exact ⟨h,Real.tendsto_log_nhdsGT_zero.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr using (h r hr).symm)⟩
abbrev LogCircleMean := exercise_10_6_7_c -- 133:50-54 Each normalized circular integral is log radius and tends to negative infinity.
theorem exercise_10_6_7_d {g : ℂ → ℝ} (h : EqOn g LogRadius {0}ᶜ) : ¬ContinuousAt g 0 := by
  intro c
  exact not_tendsto_nhds_of_tendsto_atBot exercise_10_6_7_b (g 0)
    (c.continuousWithinAt.tendsto.congr' h.eventuallyEq_nhdsWithin)
abbrev NoGreenAtPuncture := @exercise_10_6_7_d -- 133:55-55 No continuous extension to a disc containing zero, let alone a C² one.

end Lebl.BasicAnalysis2.Chapter10
