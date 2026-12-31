import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionData
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule
import Mathlib.Analysis.Calculus.MeanValue

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Topology Metric

variable {K : Type*} [RCLike K] {X Y Z : Type*} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedAddCommGroup Z] [NormedSpace K Z]

-- PDF 121:78–79. Step 3 only differentiates the map y ↦ gₓ(y).
-- The derivative I − CB(x,y) vanishes at the center. The product
-- topology gives a single ball in Y for all parameters in a neighborhood.
theorem topologicalImplicitContraction {W : Set (X × Y)} {p : X × Y}
    {F : X × Y → Z} {B : X × Y → Y →L[K] Z} {C : Z →L[K] Y}
    (around : W ∈ 𝓝 p)
    (vertical : ∀ q ∈ W, definition_10_3_2 {v | (q.1,v) ∈ W}
      (fun v => F (q.1,v)) q.2 (textbookOperator (B q)))
    (continuous : ContinuousAt B p) (left : Function.LeftInverse C (B p)) :
    ∃ U ∈ 𝓝 p.1, ∃ r > 0, U ×ˢ closedBall p.2 r ⊆ W ∧
      ∀ x ∈ U, ∀ y ∈ closedBall p.2 r, ∀ z ∈ closedBall p.2 r,
        dist (y - C (F (x,y))) (z - C (F (x,z))) ≤ (1 / 2 : ℝ) * dist y z := by
  let D := fun q => ContinuousLinearMap.id K Y - C.comp (B q)
  have field : ContinuousAt D p :=
    continuousAt_const.sub (continuousAt_const.clm_comp continuous)
  have center : D p = 0 := by
    ext v
    exact sub_eq_zero.mpr (left v).symm
  have small : ∀ᶠ q in 𝓝 p, ‖D q‖ < 1 / 2 :=
    field.norm.eventually (gt_mem_nhds (by norm_num [center]))
  have near : ∀ᶠ q in 𝓝 p, q ∈ W ∧ ‖D q‖ < 1 / 2 := (eventually_mem_set.mpr around).and small
  rw [nhds_prod_eq] at near
  obtain ⟨U, parameters, V, values, box⟩ := mem_prod_iff.mp near
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp values
  have included : U ×ˢ closedBall p.2 (r / 2) ⊆ U ×ˢ V := fun _ h =>
    ⟨h.1, inside (closedBall_subset_ball (half_lt_self positive) h.2)⟩
  refine ⟨U, parameters, r / 2, half_pos positive, fun _ h => (box (included h)).1, ?_⟩
  intro x hx y hy z hz
  let g := fun v => v - C (F (x,v))
  have derivative (v : Y) (hv : v ∈ closedBall p.2 (r / 2)) :
      HasFDerivAt g (D (x,v)) v := by
    have member : (x,v) ∈ W := (box (included ⟨hx,hv⟩)).1
    have slice : HasFDerivAt (fun w => F (x,w)) (B (x,v)) v := by
      obtain ⟨interiorPoint, remainder, expansion⟩ := vertical (x,v) member
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      apply (remainderLittleONhds interiorPoint expansion).congr' _ EventuallyEq.rfl
      have shift : Tendsto (fun h => v + h) (𝓝 0) (𝓝 v) := by
        simpa only [add_zero] using
          (show Tendsto (fun h : Y => h) (𝓝 0) (𝓝 0) from tendsto_id).const_add v
      filter_upwards [shift (mem_interior_iff_mem_nhds.mp interiorPoint)] with h allowed
      have equation : F (x,v+h) - F (x,v) = B (x,v) h + remainder h := expansion.1 h allowed
      rw [equation, add_sub_cancel_left]
    exact (hasFDerivAt_id (𝕜 := K) v).sub (C.hasFDerivAt.comp v slice)
  -- The segment and the mean value estimate involve Y alone.
  letI := NormedSpace.restrictScalars ℝ K Y
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall p.2 (r / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fun v => D (x,v))
    (fun v hv => (derivative v hv).hasFDerivWithinAt)
    (fun _ hv => (box (included ⟨hx,hv⟩)).2.le) hz hy

end Zorich.MathematicalAnalysis2.Chapter10
