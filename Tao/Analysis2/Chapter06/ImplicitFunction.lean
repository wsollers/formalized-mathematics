import Tao.Analysis2.Chapter06.ImplicitChain

/-! Theorem 6.8.1 (PDF 154–156). The chosen axis may be the
last axis or any other one. The conclusion keeps both open sets,
the prescribed value, the exact graph equality, differentiability
and all the partial derivative identities. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

variable {n : ℕ} [NeZero n] (i : Fin (n+1))
variable {E V W : Set (RowVector (n+1))} {f : RowVector (n+1) → ℝ}
variable {A : RowVector (n+1) → RowVector (n+1) → RowVector 1}
variable {U : Set (RowVector n)} {g : RowVector n → ℝ}
variable {H K : RowVector (n+1) → RowVector (n+1)}
variable {y : RowVector (n+1)} {x : RowVector n}

structure ImplicitPatch (E : Set (RowVector (n+1))) (f : RowVector (n+1) → ℝ)
    (y : RowVector (n+1)) (U : Set (RowVector n)) (V : Set (RowVector (n+1)))
    (g : RowVector n → ℝ) : Prop where
  domain : IsOpen U
  neighborhood : IsOpen V
  subset : V ⊆ E
  point : dropCoordinate i y ∈ U
  center : y ∈ V
  value : g (dropCoordinate i y) = y i
  graph : {z | z ∈ V ∧ f z = 0} = coordinateGraph i U g

def ImplicitAt (A : RowVector (n+1) → RowVector (n+1) → RowVector 1)
    (U : Set (RowVector n)) (g : RowVector n → ℝ) (x : RowVector n) :=
  let L := A (insertCoordinate i x (g x))
  (∃ B, HasTotalDerivative U (scalarMap g) x B) ∧ L (basisRow i) 0 ≠ 0 ∧
    ∀ j : Fin n, HasPartial U (scalarMap g) x j
      (oneRow (-L (basisRow (i.succAbove j)) 0/L (basisRow i) 0))

theorem implicitPatchOfInverse (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (hz : f y = 0) : ImplicitPatch i E f y (sliceDomain i W) V (implicitValue i H) := by
  obtain ⟨hu,he⟩ := p156_l19 i h h.point hz
  exact ⟨sliceOpen i h.target,h.source,h.subset,hu,h.point,he,p156_l17 i h⟩

theorem implicitAtOfInverse (h : InverseNeighborhoods E (constraintMap i f) y V W H)
    (ha : DerivativeField E (scalarMap f) A)
    (hx : x ∈ sliceDomain i W) (hd : HasTotalDerivative W H (zeroSlice i x) K)
    (hn : A (H (zeroSlice i x)) (basisRow i) 0 ≠ 0) :
    ImplicitAt i A (sliceDomain i W) (implicitValue i H) x := by
  obtain ⟨he,hv,_⟩ := p156_l23 i h hx
  unfold ImplicitAt
  dsimp only
  rw [← he]
  exact ⟨⟨_,(p156_l16 i h hx hd).2⟩,hn,equation_6_1 i h hx hd (ha.derivative _ (h.subset hv)) hn⟩

theorem implicitField (h : DerivativeField E (scalarMap f) A)
    (hy : y ∈ E) (hz : f y = 0) (hn : A y (basisRow i) 0 ≠ 0) :
    ∃ U V g, ImplicitPatch i E f y U V g ∧ ImplicitAt i A U g (dropCoordinate i y) := by
  obtain ⟨V,W,H,hi,hd⟩ := p156_l04 i h hy hz hn
  have hp := implicitPatchOfInverse i hi hz
  refine ⟨_,_,_,hp,implicitAtOfInverse i hi h hp.point hd ?_⟩
  rw [← p155_l24 i hz,hi.inverse.1 hi.point]
  exact hn

theorem theorem_6_8_1 (ho : IsOpen E) (hf : ContinuouslyDifferentiable E (scalarMap f))
    (hy : y ∈ E) (hz : f y = 0) {a : ℝ} (ha : HasPartial E (scalarMap f) y i (oneRow a))
    (hn : a ≠ 0) :
    ∃ U V g, ImplicitPatch i E f y U V g ∧
      (∃ B, HasTotalDerivative U (scalarMap g) (dropCoordinate i y) B) ∧
      ∀ j : Fin n, ∀ b : ℝ, HasPartial E (scalarMap f) y (i.succAbove j) (oneRow b) →
        HasPartial U (scalarMap g) (dropCoordinate i y) j (oneRow (-b/a)) := by
  obtain ⟨A,h⟩ := (continuousDerivativeField ho).mp hf
  have he (k) (t : ℝ) (ht : HasPartial E (scalarMap f) y k (oneRow t)) :
      A y (basisRow k) 0 = t := by
    have hu := (p137_l29 (by rwa [ho.interior_eq]) (h.derivative y hy) k).1
    rw [tendsto_nhds_unique hu.2 ht.2]
    rfl
  obtain ⟨U,V,g,hp,hd⟩ := implicitField i h hy hz (by rwa [he _ _ ha])
  unfold ImplicitAt at hd
  dsimp only at hd
  rw [hp.value,insertDropped,he _ _ ha] at hd
  refine ⟨U,V,g,hp,hd.1,fun j b hb => ?_⟩
  have ht := hd.2.2 j
  rwa [he _ _ hb] at ht

abbrev ImplicitFunctionTheorem := @theorem_6_8_1

end

end Tao.Analysis2.Chapter06
