import Zorich.MathematicalAnalysis2.Chapter10.LocalInverseFromImplicit
import Mathlib.Analysis.Calculus.MeanValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology Chapter09

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [CompleteSpace Y] {G : Set Y} {g : Y → X} {D : Y → Y →L[K] X}
  {y₀ : Y} {q M R : ℝ}

-- The closed ball is complete. A displacement of its center
-- less than (1 − q)R puts its entire image inside the open ball.
private theorem fixedPointInInverseBall {T : Y → Y}
    (radius : 0 < R) (positive : 0 < q) (small : q < 1)
    (moves : dist (T y₀) y₀ < (1-q)*R)
    (contracts : ∀ y ∈ closedBall y₀ R, ∀ z ∈ closedBall y₀ R,
      dist (T y) (T z) ≤ q * dist y z) :
    ∃ y ∈ ball y₀ R, T y = y ∧ ∀ z ∈ closedBall y₀ R, T z = z → z = y := by
  let W := closedBall y₀ R
  have into : MapsTo T W (ball y₀ R) := by
    intro y hy
    apply lt_of_le_of_lt (dist_triangle _ (T y₀) _)
    have control := (contracts y hy y₀ (mem_closedBall_self radius.le)).trans
      (mul_le_mul_of_nonneg_left (show dist y y₀ ≤ R from hy) positive.le)
    linarith
  have invariant : MapsTo T W W := fun _ hy => ball_subset_closedBall (into hy)
  let step := invariant.restrict T W W
  letI : Nonempty W := ⟨⟨y₀,mem_closedBall_self radius.le⟩⟩
  letI : CompleteSpace W := isClosed_closedBall.isComplete.completeSpace_coe
  have contraction : p051_l26 step q :=
    ⟨positive, small, fun y z => contracts _ y.property _ z.property⟩
  obtain ⟨y, fixed, unique, _⟩ := theorem_9_7_corrected contraction
  have equation : T y.val = y.val := congrArg Subtype.val (show step y = y from fixed)
  have inside := into y.property
  rw [equation] at inside
  exact ⟨y.val,inside,equation,fun z hz same =>
    congrArg Subtype.val (unique ⟨z,hz⟩ (Subtype.ext same))⟩

-- The estimate concerns the inverse on the whole indicated ball,
-- including both inverse identities and the differential at the center.
def inverseOnBall (g : Y → X) (y₀ : Y) (G : Set Y) (B : X →L[K] Y) (R q M : ℝ) : Prop :=
  let U := ball (g y₀) ((1-q)*R/M)
  ∃ V ∈ 𝓝 y₀, IsOpen V ∧ V ⊆ G ∧ V ⊆ ball y₀ R ∧ ∃ f : X → Y,
    BijOn g V U ∧ MapsTo f U V ∧ InvOn f g V U ∧ ContinuousOn f U ∧
    definition_10_3_2 U f (g y₀) (textbookOperator B) ∧
    ∀ x ∈ U, ∀ t ∈ U, dist (f x) (f t) ≤ M / (1-q) * dist x t

-- Work with the same inverse B at every point of the source ball.
-- The derivative bound applies to y ↦ y − B(g(y) − x).
theorem inverseRadiusEstimate (around : G ∈ 𝓝 y₀)
    (derivatives : ∀ y ∈ G, definition_10_3_2 G g y (textbookOperator (D y)))
    (continuous : ContinuousAt D y₀) (regular : D y₀ ∈ invertibleOperators K Y X)
    (positive : 0 < q) (small : q < 1) (normBound : 0 < M)
    (bound : ‖operatorInverse (D y₀)‖ ≤ M)
    (radius : 0 < R) (inside : closedBall y₀ R ⊆ G)
    (control : ∀ y ∈ closedBall y₀ R,
      ‖ContinuousLinearMap.id K Y - (operatorInverse (D y₀)).comp (D y)‖ ≤ q) :
    inverseOnBall g y₀ G (operatorInverse (D y₀)) R q M := by
  let B := operatorInverse (D y₀)
  let U := ball (g y₀) ((1-q)*R/M)
  let T := fun x y => y - B (g y - x)
  have equivalent (x : X) (y : Y) : T x y = y ↔ g y = x := by
    have injective := (operatorInverse_spec regular).2.injective
    unfold T B
    rw [sub_eq_self, ← map_zero (operatorInverse (D y₀)), injective.eq_iff, sub_eq_zero]
  have size (x : X) : ‖B x‖ ≤ M * ‖x‖ :=
    (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  have contracts (x : X) (y : Y) (hy : y ∈ closedBall y₀ R) (z : Y) (hz : z ∈ closedBall y₀ R) :
      dist (T x y) (T x z) ≤ q * dist y z := by
    letI := NormedSpace.restrictScalars ℝ K Y
    have derivative (u : Y) (hu : u ∈ closedBall y₀ R) :
        HasFDerivAt (T x) (ContinuousLinearMap.id K Y - B.comp (D u)) u :=
      (hasFDerivAt_id (𝕜 := K) u).sub (B.hasFDerivAt.comp u
        ((operatorDerivativeOfExpansion (derivatives _ (inside hu))).sub_const x))
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall y₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := T x) (f' := fun u => ContinuousLinearMap.id K Y - B.comp (D u))
      (fun u hu => (derivative u hu).hasFDerivWithinAt) control hz hy
  have solutions (x : X) (hx : x ∈ U) :
      ∃ y ∈ ball y₀ R, T x y = y ∧ ∀ z ∈ closedBall y₀ R, T x z = z → z = y := by
    apply fixedPointInInverseBall radius positive small _ (contracts x)
    change dist x (g y₀) < (1-q)*R/M at hx
    rw [dist_comm, dist_eq_norm, lt_div_iff₀ normBound, mul_comm] at hx
    unfold T
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact (size _).trans_lt hx
  choose! f near fixed unique using solutions
  have right (x : X) (hx : x ∈ U) : g (f x) = x := (equivalent _ _).mp (fixed x hx)
  have lipschitz (x : X) (hx : x ∈ U) (t : X) (ht : t ∈ U) :
      dist (f x) (f t) ≤ M / (1-q) * dist x t := by
    have first := contracts x _ (ball_subset_closedBall (near x hx)) _
      (ball_subset_closedBall (near t ht))
    rw [fixed x hx] at first
    have last : dist (T x (f t)) (f t) ≤ M * dist x t := by
      unfold T
      rw [right t ht, dist_eq_norm, sub_sub_cancel_left, norm_neg, dist_comm x, dist_eq_norm]
      exact size _
    have sum := (dist_triangle _ (T x (f t)) _).trans (add_le_add first last)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr small)]
    linarith
  have ratio := div_pos normBound (sub_pos.mpr small)
  have cf : ContinuousOn f U := by
    apply LipschitzOnWith.continuousOn (K := ⟨M / (1-q), ratio.le⟩)
    exact LipschitzOnWith.of_dist_le_mul lipschitz
  let V := ball y₀ R ∩ g ⁻¹' U
  have nearU : U ∈ 𝓝 (g y₀) :=
    ball_mem_nhds _ (div_pos (mul_pos (sub_pos.mpr small) radius) normBound)
  have onSource : V ⊆ G := fun _ hy => inside (ball_subset_closedBall hy.1)
  have nearV : V ∈ 𝓝 y₀ :=
    inter_mem (ball_mem_nhds _ radius)
      ((operatorDerivativeOfExpansion (derivatives _ (mem_of_mem_nhds around))).continuousAt.preimage_mem_nhds nearU)
  have openV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have cg := (operatorDerivativeOfExpansion (derivatives _ (onSource hy))).continuousAt
    exact inter_mem (isOpen_ball.mem_nhds hy.1) (cg.preimage_mem_nhds (isOpen_ball.mem_nhds hy.2))
  have inverse : InvOn f g V U :=
    ⟨fun y hy => (unique _ hy.2 y (ball_subset_closedBall hy.1)
      ((equivalent _ _).mpr rfl)).symm, fun x hx => right x hx⟩
  have maps : MapsTo f U V := fun x hx => ⟨near x hx, by
    change g (f x) ∈ U
    rwa [right x hx]⟩
  refine ⟨V, nearV, openV, onSource, inter_subset_left, f,
    inverse.bijOn (fun _ hy => hy.2) maps, maps, inverse, cf, ?_, lipschitz⟩
  obtain ⟨A, nearA, _, _, W, _, _, k, _, _, other, _, dk⟩ :=
    exercise_10_7_5_a around derivatives continuous regular
  have close : A ∈ 𝓝 (f (g y₀)) := by
    rw [inverse.1 (mem_of_mem_nhds nearV)]
    exact nearA
  have same : f =ᶠ[𝓝 (g y₀)] k := by
    filter_upwards [nearU, (cf.continuousAt nearU).preimage_mem_nhds close] with x hx ha
    exact ((congrArg k (right x hx)).symm.trans (other.1 ha)).symm
  have tangent := (operatorDerivativeOfExpansion dk).congr_of_eventuallyEq same
  exact ⟨mem_interior_iff_mem_nhds.mpr nearU,
    fun h => f (g y₀+h) - f (g y₀) - B h,
    fun _ _ => (add_sub_cancel _ _).symm,
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp tangent).mono nhdsWithin_le_nhds⟩

-- PDF 122:42–45. For any prescribed contraction factor q, choose
-- a ball where the variation of the derivative gives this bound.
-- Every smaller positive radius has the stated image ball.
theorem exercise_10_7_5_d (around : G ∈ 𝓝 y₀)
    (derivatives : ∀ y ∈ G, definition_10_3_2 G g y (textbookOperator (D y)))
    (continuous : ContinuousAt D y₀) (regular : D y₀ ∈ invertibleOperators K Y X)
    (positive : 0 < q) (small : q < 1) (normBound : 0 < M)
    (bound : ‖operatorInverse (D y₀)‖ ≤ M) :
    ∃ ρ > 0, ∀ R ∈ Ioc (0 : ℝ) ρ,
      closedBall y₀ R ⊆ G ∧
      (∀ y ∈ closedBall y₀ R,
        ‖ContinuousLinearMap.id K Y - (operatorInverse (D y₀)).comp (D y)‖ ≤ q) ∧
      inverseOnBall g y₀ G (operatorInverse (D y₀)) R q M := by
  let B := operatorInverse (D y₀)
  let change := fun y => ContinuousLinearMap.id K Y - B.comp (D y)
  have field : ContinuousAt change y₀ :=
    continuousAt_const.sub (continuousAt_const.clm_comp continuous)
  have center : change y₀ = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    exact sub_eq_zero.mpr ((operatorInverse_spec regular).1 y).symm
  have close : ∀ᶠ y in 𝓝 y₀, ‖change y‖ < q :=
    field.norm.eventually (gt_mem_nhds (by simpa [center] using positive))
  obtain ⟨ρ, width, inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem around (eventually_mem_set.mp close))
  refine ⟨ρ, width, ?_⟩
  intro R admissible
  have inclusion := closedBall_subset_closedBall (x := y₀) admissible.2
  have subset : closedBall y₀ R ⊆ G := fun _ hy => (inside (inclusion hy)).1
  have control (y : Y) (hy : y ∈ closedBall y₀ R) : ‖change y‖ ≤ q :=
    le_of_lt (inside (inclusion hy)).2
  exact ⟨subset, control, inverseRadiusEstimate around derivatives continuous regular
    positive small normBound bound admissible.1 subset control⟩

abbrev GuaranteedRadiusForLocalInverse := @exercise_10_7_5_d

end
end Zorich.MathematicalAnalysis2.Chapter10
