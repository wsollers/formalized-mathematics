import Tao.Analysis2.Chapter06.ImplicitFunction

/-! Exercise 6.8.1, PDF 157. Shrink the constraint map using
Exercise 6.7.4. The inverse is then C¹ throughout its target
and the last partial of the original function cannot vanish
anywhere in the smaller source. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] (i : Fin (n+1))
variable {E V W : Set (RowVector (n+1))} {f : RowVector (n+1) → ℝ}
variable {A : RowVector (n+1) → RowVector (n+1) → RowVector 1}
variable {B : RowVector (n+1) → RowVector (n+1) → RowVector (n+1)}
variable {H : RowVector (n+1) → RowVector (n+1)} {y : RowVector (n+1)}

theorem constraintNonsingular {L : RowVector (n+1) → RowVector 1}
    (hl : LinearTransformation L) (hb : Bijective (constraintLinear i L)) :
    L (basisRow i) 0 ≠ 0 := by
  intro he
  have hz : constraintLinear i L (basisRow i) = 0 := by
    rw [constraintShift,he,basisRowValue]
    simp
  have hr : constraintLinear i L 0 = 0 := map_zero (asLinearMap (constraintLinearLaws i hl))
  have hu := hb.1 (hz.trans hr.symm)
  have hv := basisRowValue i i
  simp [hu] at hv

theorem smoothSlice (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hb : DerivativeField W H B) :
    ContinuouslyDifferentiable (sliceDomain i W) (scalarMap (implicitValue i H)) := by
  have hs := sliceOpen i h.target
  apply (continuousDerivativeField hs).mpr
  refine ⟨fun x => coordinateRow i ∘ (B (zeroSlice i x) ∘ zeroSlice i),hs,
    fun x hx => (p156_l16 i h hx (hb.derivative _ hx)).2,fun v => ?_⟩
  have hc := (exercise_6_1_4 (sliceLinear i)).2
  have hm : MapsTo (zeroSlice i) (sliceDomain i W) W := fun _ hx => hx
  exact (exercise_6_1_4 (coordinateRowLinear i)).2.comp_continuousOn
    ((hb.continuous (zeroSlice i v)).comp hc.continuousOn hm)

theorem p157_l37 (h : DerivativeField E (scalarMap f) A)
    (hy : y ∈ E) (hz : f y = 0) (hn : A y (basisRow i) 0 ≠ 0) :
    ∃ U V g, ImplicitPatch i E f y U V g ∧
      ContinuouslyDifferentiable U (scalarMap g) ∧ ∀ x ∈ U, ImplicitAt i A U g x := by
  obtain ⟨V,W,H,hi,_⟩ := p156_l04 i h hy hz hn
  have ht := p155_l23 i h
  have hd := ht.derivative y hy
  have hb := (p155_l65 i (h.derivative _ hy).2.2.1 hn).1
  obtain ⟨V',W',_,_,hk,hu,_,hc⟩ := exercise_6_7_4 h.domain
    ((continuousDerivativeField h.domain).mpr ⟨_,ht⟩) hd hb hi
  obtain ⟨B,hB⟩ := (continuousDerivativeField hk.target).mp hc
  refine ⟨_,_,_,implicitPatchOfInverse i hk hz,smoothSlice i hk hB,fun x hx => ?_⟩
  have hv := hk.mapsBack hx
  obtain ⟨T,hT,hb',_⟩ := hu _ hv
  have he := lemma_6_2_4 (by rw [h.domain.interior_eq]; exact hk.subset hv)
    hT (ht.derivative _ (hk.subset hv))
  rw [he] at hb'
  exact implicitAtOfInverse i hk h hx (hB.derivative _ hx)
    (constraintNonsingular i (h.derivative _ (hk.subset hv)).2.2.1 hb')

abbrev SmoothImplicitPatch := @p157_l37

end

end Tao.Analysis2.Chapter06
