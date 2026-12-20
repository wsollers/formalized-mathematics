import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric InnerProductGeometry
open scoped Topology ComplexConjugate RealInnerProductSpace

variable {X Y : Type*}

structure definition_7_1_1 (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
abbrev MetricLaws := @definition_7_1_1 -- 255:21-256:15 Four requirements on a real distance, including separation and the direct versus broken route.

def install {d : X → X → ℝ} (h : definition_7_1_1 d) : MetricSpace X where
  dist := d
  dist_self x := (h.zero x x).2 rfl
  dist_comm := h.symm
  dist_triangle := h.triangle
  eq_of_dist_eq_zero := (h.zero _ _).1

theorem laws (X : Type*) [MetricSpace X] : definition_7_1_1 (dist (α := X)) :=
  ⟨fun _ _ => dist_nonneg,fun _ _ => dist_eq_zero,dist_comm,dist_triangle⟩

theorem pull {d : Y → Y → ℝ} (h : definition_7_1_1 d) {f : X → Y}
    (i : Function.Injective f) : definition_7_1_1 (fun x y => d (f x) (f y)) :=
  ⟨fun _ _ => h.nonneg _ _,fun _ _ => (h.zero _ _).trans i.eq_iff,
    fun _ _ => h.symm _ _,fun _ _ _ => h.triangle _ _ _⟩

theorem example_7_1_2 : definition_7_1_1 (fun x y : ℝ => |x-y|) := by
  simpa only [show (fun x y : ℝ => |x-y|) = dist from funext fun _ => funext fun _ =>
    (Real.dist_eq ..).symm] using laws ℝ
abbrev AbsoluteDifferenceMetric := example_7_1_2 -- 256:22-30 Standard distance on the line.

theorem exercise_7_1_5 [MetricSpace X] {φ : ℝ → ℝ} (m : MonotoneOn φ (Ici 0))
    (p : ∀ t ≥ 0, 0 ≤ φ t) (z : ∀ t ≥ 0, φ t = 0 ↔ t = 0)
    (s : ∀ a ≥ 0, ∀ b ≥ 0, φ (a+b) ≤ φ a + φ b) :
    definition_7_1_1 (fun x y : X => φ (dist x y)) :=
  ⟨fun _ _ => p _ dist_nonneg,fun _ _ => (z _ dist_nonneg).trans dist_eq_zero,
    fun _ _ => congrArg φ (dist_comm ..),fun x y w =>
      (m (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr (add_nonneg dist_nonneg dist_nonneg))
        (dist_triangle x y w)).trans (s _ dist_nonneg _ dist_nonneg)⟩
abbrev SubadditiveTransform := @exercise_7_1_5 -- 262:8-11 An increasing subadditive transform preserving precisely zero gives another metric.

def shrink (t : ℝ) := t/(t+1)

theorem p256_l39 : StrictMonoOn shrink (Ici 0) ∧
    (∀ t ≥ 0, HasDerivAt shrink (1/(t+1)^2) t ∧ 0 < 1/(t+1)^2) ∧
    Tendsto shrink atTop (𝓝 1) := by
  refine ⟨fun a ha b hb ab => ?_,fun t ht => ⟨?_,by positivity⟩,?_⟩
  · change 0 ≤ a at ha
    change 0 ≤ b at hb
    exact (div_lt_div_iff₀ (by linarith : 0 < a+1) (by linarith : 0 < b+1)).2 (by nlinarith)
  · have hd := (hasDerivAt_id' t).div ((hasDerivAt_id' t).add_const 1) (by linarith)
    unfold shrink
    simpa [Pi.div_def, sub_eq_add_neg, add_assoc] using hd
  · have h : Tendsto (fun t : ℝ => t+1) atTop atTop :=
      tendsto_atTop_mono (fun t => le_add_of_nonneg_right zero_le_one) tendsto_id
    refine (show Tendsto (fun t : ℝ => 1-(t+1)⁻¹) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h.inv_tendsto_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold shrink; field_simp; ring
abbrev CompressionGraph := p256_l39 -- 256:39-257:25 Derivative, strict growth and horizontal asymptote of the compression.

theorem compressed (X : Type*) [MetricSpace X] :
    definition_7_1_1 (fun x y : X => shrink (dist x y)) ∧
    ∀ x y : X, shrink (dist x y) < 1 := by
  refine ⟨exercise_7_1_5 p256_l39.1.monotoneOn
    (fun t ht => by unfold shrink; positivity) (fun t ht => ?_) (fun a ha b hb => ?_),?_⟩
  · simp [shrink,show t+1 ≠ 0 by linarith]
  · unfold shrink; rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
      (div_le_div_of_nonneg_left hb (by linarith) (by linarith))
  · intro x y
    exact (div_lt_one (by positivity : 0 < dist x y+1)).2 (by linarith)

theorem example_7_1_3 : definition_7_1_1 (fun x y : ℝ => shrink |x-y|) ∧
    ∀ x y : ℝ, shrink |x-y| < 1 := by
  change definition_7_1_1 (fun x y : ℝ => shrink |x-y|) ∧ _
  simpa only [Real.dist_eq] using compressed ℝ
abbrev CompressedLine := example_7_1_3 -- 256:31-257:22 The transformed absolute difference is a metric strictly below one.

abbrev p257_l26 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev EuclideanTuples := p257_l26 -- 257:26-31 Euclidean tuples with their two-norm and coordinatewise zero.
abbrev E := p257_l26

theorem lemma_7_1_4 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ k, x k*y k)^2 ≤ (∑ k, x k^2)*(∑ k, y k^2) :=
  Finset.sum_mul_sq_le_sq_mul_sq _ x y
abbrev CoordinateCauchySchwarz := @lemma_7_1_4 -- 257:32-258:80 Squared finite scalar product bounded by the product of square sums.

theorem example_7_1_5 (n : ℕ) : definition_7_1_1 (dist (α := E n)) ∧
    ∀ x y : E n, dist x y = Real.sqrt (∑ i, (x i-y i)^2) := by
  refine ⟨laws _,fun x y => ?_⟩
  simp [EuclideanSpace.dist_eq,Real.dist_eq]
abbrev TupleMetric := example_7_1_5 -- 258:81-158 Square-root formula for the Euclidean metric in every dimension.

theorem p258_l90 (x y : E 1) : dist x y = |x 0-y 0| := by
  rw [(example_7_1_5 1).2]; simp [Real.sqrt_sq_eq_abs]
abbrev LineAsOneCoordinate := p258_l90 -- 258:90-91 The one-coordinate formula reduces to the absolute difference.

theorem example_7_1_6 (z w : ℂ) : Complex.I^2 = -1 ∧
    z.re + z.im * Complex.I = z ∧ conj z = z.re - z.im * Complex.I ∧
    ‖z‖ = Real.sqrt (z.re^2+z.im^2) ∧
    dist z w = Real.sqrt ((z.re-w.re)^2+(z.im-w.im)^2) ∧
    ((‖z‖^2 : ℝ) : ℂ) = z*conj z ∧ ((dist z w ^ 2 : ℝ) : ℂ) = (z-w)*conj (z-w) := by
  have s (u : ℂ) : ((‖u‖^2 : ℝ) : ℂ) = u*conj u := by
    rw [Complex.sq_norm,Complex.mul_conj]
  have t (u : ℂ) : ‖u‖ = Real.sqrt (u.re^2+u.im^2) := by
    rw [← Real.sqrt_sq (norm_nonneg u),Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  rw [dist_eq_norm]
  exact ⟨Complex.I_sq,Complex.re_add_im z,by apply Complex.ext <;> simp,t z,
    by simpa using t (z-w),s z,s (z-w)⟩
abbrev ComplexPlaneDistance := example_7_1_6 -- 259:3-15 Modulus and distance from the two coordinates and from conjugation.

open Classical in
def example_7_1_7 (x y : X) : ℝ := if x = y then 0 else 1
abbrev UnitSeparation := @example_7_1_7 -- 259:16-46 All distinct points have distance one, independently of the diagram.

theorem exercise_7_1_1 (X : Type*) : definition_7_1_1 (example_7_1_7 (X := X)) := by
  constructor <;> intros <;> unfold example_7_1_7 <;> split_ifs <;> first | norm_num; done | grind
abbrev DiscreteMetricLaws := exercise_7_1_1 -- 261:38-39 The unit separation satisfies every metric law even on an empty type.

def DiscreteDistances (X : Type*) [MetricSpace X] := ∀ x y : X, x ≠ y → dist x y = 1

theorem example_7_1_8 (a b : ℝ) :
    definition_7_1_1 (dist (α := C(Icc a b, ℝ))) ∧
    ∀ f g : C(Icc a b, ℝ), dist f g = (⨆ x, |f x-g x|) ∧ dist f g = ‖f-g‖ := by
  refine ⟨laws _,fun f g => ⟨?_,dist_eq_norm ..⟩⟩
  simp only [ContinuousMap.dist_eq_iSup, Real.dist_eq]
abbrev UniformDistanceOnSegment := example_7_1_8 -- 259:47-260:66 The uniform distance on continuous functions is the norm of their difference.

abbrev Shell (r : ℝ) := ↥(sphere (0 : E 3) r)

theorem p260_l92 {r : ℝ} (p : 0 < r) :
    definition_7_1_1 (fun x y : Shell r => r * angle x.val y.val) := by
  have n (x : Shell r) : ‖x.val‖ = r := by simpa [mem_sphere] using x.property
  refine ⟨fun _ _ => mul_nonneg p.le (angle_nonneg ..),fun x y => ⟨fun e =>
    Subtype.ext (eq_of_angle_eq_zero_of_norm_eq ((mul_eq_zero.mp e).resolve_left p.ne')
      ((n x).trans (n y).symm)),?_⟩,fun x y => by rw [angle_comm],
    fun x y z => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (angle_le_angle_add_angle ..) p.le⟩
  rintro rfl
  rw [angle_self (by intro h; have := n x; rw [h,norm_zero] at this; linarith),mul_zero]
abbrev ScaledCentralAngle := @p260_l92 -- 260:92-95 Positive radius times central angle gives a metric on that sphere.

theorem example_7_1_9 : definition_7_1_1 (fun x y : Shell 1 => angle x.val y.val) ∧
    ∀ x y : Shell 1, (∑ i, x.val i ^ 2) = 1 ∧
      angle x.val y.val = Real.arccos (∑ i, x.val i * y.val i) := by
  have n (x : Shell 1) : ‖x.val‖ = 1 := by simpa [mem_sphere] using x.property
  refine ⟨by simpa using p260_l92 zero_lt_one,fun x y => ⟨?_,?_⟩⟩
  · have h := EuclideanSpace.dist_sq_eq x.val (0 : E 3)
    simpa [n,Real.dist_eq] using h.symm
  · simp [angle,n,PiLp.inner_apply,Real.inner_apply,mul_comm]
abbrev GreatCircleMetric := example_7_1_9 -- 260:72-90 Unit sphere distances are angles obtained from coordinate dot products.

end Lebl.BasicAnalysis1.Chapter07
