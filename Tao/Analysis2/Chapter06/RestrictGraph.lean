import Tao.Analysis2.Chapter06.SmoothImplicit

/-! Exercise 6.8.1, PDF 157. Keep the originally chosen graph
function. Apply the smooth result within the old neighborhood,
then compare the two graphs pointwise on the smaller domain. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {n : ℕ} [NeZero n] (i : Fin (n+1))
variable {E V V' : Set (RowVector (n+1))} {f : RowVector (n+1) → ℝ}
variable {A : RowVector (n+1) → RowVector (n+1) → RowVector 1}
variable {U U' : Set (RowVector n)} {g g' : RowVector n → ℝ} {y : RowVector (n+1)}

theorem graphComparison (h : ImplicitPatch i E f y U V g)
    (hk : ImplicitPatch i V f y U' V' g') : U' ⊆ U ∧ EqOn g' g U' := by
  have he (x) (hx : x ∈ U') : x ∈ U ∧ g' x = g x := by
    have ht : insertCoordinate i x (g' x) ∈ {z | z ∈ V' ∧ f z = 0} := by
      rw [hk.graph]
      exact ⟨x,hx,rfl⟩
    have hu : insertCoordinate i x (g' x) ∈ {z | z ∈ V ∧ f z = 0} := ⟨hk.subset ht.1,ht.2⟩
    rw [h.graph] at hu
    obtain ⟨t,ht,hv⟩ := hu
    have hd := congrArg (dropCoordinate i) hv
    simp only [dropInserted] at hd
    subst t
    exact ⟨ht,by simpa using congrArg (fun z : RowVector (n+1) => z i) hv.symm⟩
  exact ⟨fun _ hx => (he _ hx).1,fun _ hx => (he _ hx).2⟩

theorem exercise_6_8_1 (ha : DerivativeField E (scalarMap f) A)
    (hz : f y = 0) (hn : A y (basisRow i) 0 ≠ 0) (h : ImplicitPatch i E f y U V g) :
    ∃ U' V', U' ⊆ U ∧ V' ⊆ V ∧ ImplicitPatch i E f y U' V' g ∧
      ContinuouslyDifferentiable U' (scalarMap g) ∧ ∀ x ∈ U', ImplicitAt i A U' g x := by
  obtain ⟨U',V',g',hk,hc,hd⟩ := p157_l37 i (ha.restrict h.neighborhood h.subset) h.center hz hn
  obtain ⟨hu,he⟩ := graphComparison i h hk
  have hs : EqOn (scalarMap g') (scalarMap g) U' := fun x hx =>
    congrArg oneRow (he hx)
  obtain ⟨B,hB⟩ := (continuousDerivativeField hk.domain).mp hc
  have ht : DerivativeField U' (scalarMap g) B :=
    ⟨hk.domain,fun x hx => transferTotalDerivative (hB.derivative _ hx) hs,hB.continuous⟩
  refine ⟨U',V',hu,hk.subset,⟨hk.domain,hk.neighborhood,hk.subset.trans h.subset,hk.point,
    hk.center,h.value,?_⟩,(continuousDerivativeField hk.domain).mpr ⟨B,ht⟩,fun x hx => ?_⟩
  · rw [hk.graph]
    exact image_congr fun x hx => congrArg (insertCoordinate i x) (he hx)
  · have hv := hd x hx
    unfold ImplicitAt at hv ⊢
    dsimp only at hv ⊢
    rw [he hx] at hv
    refine ⟨⟨_,ht.derivative _ hx⟩,hv.2.1,fun j => ?_⟩
    have hi : x ∈ interior U' := by rwa [hk.domain.interior_eq]
    have hj := (p137_l29 hi (hB.derivative _ hx) j).1
    rw [← tendsto_nhds_unique hj.2 (hv.2.2 j).2]
    exact (p137_l29 hi (ht.derivative _ hx) j).1

abbrev RestrictToSmoothImplicitFunction := @exercise_6_8_1

end

end Tao.Analysis2.Chapter06
