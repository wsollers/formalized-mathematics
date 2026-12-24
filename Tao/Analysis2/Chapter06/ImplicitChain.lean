import Tao.Analysis2.Chapter06.ZeroSlice

/-! Remark 6.8.2 and the last step of Theorem 6.8.1.
Apply the chain rule to the constraint composed with the graph
map. Differentiating the projection of that graph back to its
independent coordinates gives the identity. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] (i : Fin (n+1))
variable {E V W : Set (RowVector (n+1))} {f : RowVector (n+1) → ℝ}
variable {U : Set (RowVector n)} {G B : RowVector n → RowVector (n+1)}
variable {H K : RowVector (n+1) → RowVector (n+1)}
variable {L : RowVector (n+1) → RowVector 1}
variable {y : RowVector (n+1)} {x : RowVector n}

theorem remark_6_8_2 (hx : x ∈ interior U) (hm : MapsTo G U E)
    (hp : ∀ t ∈ U, dropCoordinate i (G t) = t)
    (hz : ∀ t ∈ U, f (G t) = 0)
    (hg : HasTotalDerivative U G x B)
    (hf : HasTotalDerivative E (scalarMap f) (G x) L) (j : Fin n) :
    L (basisRow (i.succAbove j)) 0 + L (basisRow i) 0 * B (basisRow j) i = 0 := by
  have hu := relativeChain hm hg hf
  have hv := relativeChain (mapsTo_univ G U) hg ((exercise_6_4_1 (dropLinear i)).2.1 _)
  have he : dropCoordinate i ∘ B = id := p134_l48 hx
    (show EqOn (dropCoordinate i ∘ G) id U from fun _ ht => hp _ ht) hv (derivativeIdentity hx)
  have hd : HasTotalDerivative U (0 : RowVector n → RowVector 1) x 0 :=
    totalDerivativeOfLinear (zeroTransformation n 1) hg.1 hg.2.1
  have ht : L ∘ B = 0 := by
    apply p134_l48 hx _ hu hd
    intro t ht
    ext k
    fin_cases k
    simp [scalarMap,hz t ht]
  have hb : B (basisRow j) = basisRow (i.succAbove j) + B (basisRow j) i • basisRow i := by
    have hq : dropCoordinate i (B (basisRow j)) = basisRow j := congrFun he _
    rw [← sliceBasis,← insertByBasisRow]
    exact (insertDropped i (B (basisRow j))).symm.trans (by rw [hq])
  have heq : L (B (basisRow j)) 0 = 0 := congrArg (fun v : RowVector 1 => v 0)
    (congrFun ht (basisRow j))
  conv_lhs at heq => rw [hb,hf.2.2.1.1,hf.2.2.1.2,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rwa [mul_comm (L (basisRow i) 0)]

abbrev ImplicitDifferentiationIdentity := @remark_6_8_2

theorem p156_l27 (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hx : x ∈ sliceDomain i W) :
    f (insertCoordinate i x (implicitValue i H x)) = 0 := by
  obtain ⟨he,_,hf⟩ := p156_l23 i h hx
  rwa [← he]

abbrev ImplicitConstraint := @p156_l27

theorem p156_l29 (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hx : x ∈ sliceDomain i W) (hd : HasTotalDerivative W H (zeroSlice i x) K)
    (hf : HasTotalDerivative E (scalarMap f) (H (zeroSlice i x)) L) (j : Fin n) :
    L (basisRow (i.succAbove j)) 0 +
      L (basisRow i) 0 * K (zeroSlice i (basisRow j)) i = 0 := by
  have ht : x ∈ interior (sliceDomain i W) := by rwa [(sliceOpen i h.target).interior_eq]
  have hm : MapsTo (H ∘ zeroSlice i) (sliceDomain i W) E :=
    fun _ hu => h.subset (h.mapsBack hu)
  apply remark_6_8_2 i ht hm _ (fun t hu => (p156_l23 i h hu).2.2) (p156_l16 i h hx hd).1 hf j
  intro t hu
  rw [Function.comp_apply,(p156_l23 i h hu).1,dropInserted]

abbrev ImplicitDerivativeEquation := @p156_l29

theorem equation_6_1 (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hx : x ∈ sliceDomain i W) (hd : HasTotalDerivative W H (zeroSlice i x) K)
    (hf : HasTotalDerivative E (scalarMap f) (H (zeroSlice i x)) L)
    (hn : L (basisRow i) 0 ≠ 0) (j : Fin n) :
    HasPartial (sliceDomain i W) (scalarMap (implicitValue i H)) x j
      (oneRow (-L (basisRow (i.succAbove j)) 0/L (basisRow i) 0)) := by
  have he : K (zeroSlice i (basisRow j)) i = -L (basisRow (i.succAbove j)) 0/L (basisRow i) 0 :=
    (eq_div_iff hn).mpr (by linarith [p156_l29 i h hx hd hf j])
  rw [← he]
  exact (p137_l29 (by rwa [(sliceOpen i h.target).interior_eq]) (p156_l16 i h hx hd).2 j).1

abbrev ImplicitPartialFormula := @equation_6_1

end

end Tao.Analysis2.Chapter06
