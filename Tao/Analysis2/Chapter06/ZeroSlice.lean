import Tao.Analysis2.Chapter06.ConstraintDerivative

/-! PDF 156. The local inverse H preserves the independent
coordinates. Restrict H to the slice where the dependent
coordinate is zero. Its dependent coordinate gives the graph
function. Check both inclusions of the graph equality. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] (i : Fin (n+1))
variable {E V W : Set (RowVector (n+1))} {f : RowVector (n+1) → ℝ}
variable {H K : RowVector (n+1) → RowVector (n+1)}
variable {y z : RowVector (n+1)} {x : RowVector n}

theorem p156_l10 (h : InverseNeighborhoods E (constraintMap i f) y V W H) (hz : z ∈ W) :
    dropCoordinate i (H z) = dropCoordinate i z ∧
    f (H z) = z i ∧ H z = insertCoordinate i (dropCoordinate i z) (H z i) := by
  have he := h.inverse.2 hz
  have hu : dropCoordinate i (H z) = dropCoordinate i z := by
    ext j
    simpa only [dropCoordinate,WithLp.ofLp_toLp,constraintOther] using
      congrArg (fun t : RowVector (n+1) => t (i.succAbove j)) he
  have hv : f (H z) = z i := by
    simpa only [constraintValue] using congrArg (fun t : RowVector (n+1) => t i) he
  exact ⟨hu,hv,by rw [← hu,insertDropped]⟩

abbrev InversePreservesCoordinates := @p156_l10

omit [NeZero n] in
theorem p156_l13 (hd : HasTotalDerivative W H z K) :
    HasTotalDerivative W (scalarMap (fun t => H t i)) z (coordinateRow i ∘ K) := by
  have he : scalarMap (fun t => H t i) = coordinateRow i ∘ H := by
    funext t
    ext j
    fin_cases j
    rfl
  rw [he]
  exact relativeChain (mapsTo_univ H W) hd ((exercise_6_4_1 (coordinateRowLinear i)).2.1 _)

abbrev InverseCoordinateDerivative := @p156_l13

def p156_l14 (W : Set (RowVector (n+1))) := zeroSlice i ⁻¹' W

abbrev sliceDomain := @p156_l14

def p156_l15 (H : RowVector (n+1) → RowVector (n+1)) (x : RowVector n) :=
  H (zeroSlice i x) i

abbrev implicitValue := @p156_l15

theorem sliceOpen (hw : IsOpen W) : IsOpen (sliceDomain i W) :=
  hw.preimage (exercise_6_1_4 (sliceLinear i)).2

theorem p156_l16 (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hx : x ∈ sliceDomain i W) (hd : HasTotalDerivative W H (zeroSlice i x) K) :
    HasTotalDerivative (sliceDomain i W) (H ∘ zeroSlice i) x (K ∘ zeroSlice i) ∧
    HasTotalDerivative (sliceDomain i W) (scalarMap (implicitValue i H)) x
      (coordinateRow i ∘ (K ∘ zeroSlice i)) := by
  have ht : x ∈ interior (sliceDomain i W) := by rwa [(sliceOpen i h.target).interior_eq]
  have hs := totalDerivativeOfLinear (sliceLinear i) hx (interiorAccumulation ht)
  have hm : MapsTo (zeroSlice i) (sliceDomain i W) W := fun _ hu => hu
  have he : scalarMap (implicitValue i H) = scalarMap (fun t => H t i) ∘ zeroSlice i := by
    funext t
    ext j
    fin_cases j
    rfl
  rw [he,← Function.comp_assoc]
  exact ⟨relativeChain hm hs hd,relativeChain hm hs (p156_l13 i hd)⟩

abbrev ImplicitSliceDerivative := @p156_l16

theorem p156_l19 (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hz : z ∈ V) (hf : f z = 0) :
    dropCoordinate i z ∈ sliceDomain i W ∧ implicitValue i H (dropCoordinate i z) = z i := by
  have he := p155_l24 i hf
  exact ⟨show zeroSlice i (dropCoordinate i z) ∈ W by rw [← he]; exact h.bijection.1 hz,
    by rw [implicitValue,p156_l15,← he,h.inverse.1 hz]⟩

abbrev ZeroLiesOnImplicitGraph := @p156_l19

theorem p156_l23 (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hx : x ∈ sliceDomain i W) :
    H (zeroSlice i x) = insertCoordinate i x (implicitValue i H x) ∧
    H (zeroSlice i x) ∈ V ∧ f (H (zeroSlice i x)) = 0 := by
  obtain ⟨_,hu,hv⟩ := p156_l10 i h (show zeroSlice i x ∈ W from hx)
  refine ⟨?_,h.mapsBack hx,hu.trans (insertedValue _ _ _)⟩
  rw [show dropCoordinate i (zeroSlice i x) = x from dropInserted i x 0] at hv
  exact hv

abbrev ImplicitGraphLiesInZeroSet := @p156_l23

theorem p156_l17 (h : InverseNeighborhoods E (constraintMap i f) y V W H) :
    {z | z ∈ V ∧ f z = 0} = coordinateGraph i (sliceDomain i W) (implicitValue i H) := by
  apply Subset.antisymm
  · rintro z ⟨hz,hf⟩
    obtain ⟨hx,he⟩ := p156_l19 i h hz hf
    exact ⟨_,hx,by dsimp only; rw [he,insertDropped]⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨he,hv,hf⟩ := p156_l23 i h hx
    dsimp only
    rw [← he]
    exact ⟨hv,hf⟩

abbrev ImplicitGraphEquality := @p156_l17

end

end Tao.Analysis2.Chapter06
