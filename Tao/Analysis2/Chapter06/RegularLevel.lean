import Tao.Analysis2.Chapter06.SmoothImplicit

/-! PDF 157, Remark 6.8.4. Use the graph description of a
manifold in this remark. At a noncritical point some partial is
nonzero. Choose its coordinate as the dependent variable and
apply the implicit theorem in that coordinate. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {n : ℕ} [NeZero n] {E : Set (RowVector (n+1))}
variable {f : RowVector (n+1) → ℝ} {y : RowVector (n+1)}

def p157_l26 (E : Set (RowVector (n+1))) (f : RowVector (n+1) → ℝ) (y : RowVector (n+1)) :=
  ∀ i, HasPartial E (scalarMap f) y i (oneRow 0)

abbrev CriticalPoint := @p157_l26

theorem p157_l21 (ho : IsOpen E) (hf : ContinuouslyDifferentiable E (scalarMap f))
    (hy : y ∈ E) (hz : f y = 0) (hn : ¬ CriticalPoint E f y) :
    ∃ i U V g, ImplicitPatch i E f y U V g ∧ ContinuouslyDifferentiable U (scalarMap g) := by
  obtain ⟨A,hA⟩ := (continuousDerivativeField ho).mp hf
  obtain ⟨i,hi⟩ : ∃ i, A y (basisRow i) 0 ≠ 0 := by
    by_contra! hs
    apply hn
    intro j
    have he : A y (basisRow j) = oneRow 0 := by
      ext k
      fin_cases k
      exact hs j
    rw [← he]
    exact (p137_l29 (by rwa [ho.interior_eq]) (hA.derivative y hy) j).1
  obtain ⟨U,V,g,hg,hc,_⟩ := p157_l37 i hA hy hz hi
  exact ⟨i,U,V,g,hg,hc⟩

abbrev NoncriticalPointIsLocalGraph := @p157_l21

def p157_l30 (S : Set (RowVector (n+1))) :=
  ∀ y ∈ S, ∃ (i : Fin (n+1)) (U : Set (RowVector n)) (V : Set (RowVector (n+1))) (g : RowVector n → ℝ),
    IsOpen U ∧ IsOpen V ∧ y ∈ V ∧ ContinuousOn g U ∧ S ∩ V = coordinateGraph i U g

abbrev LocallyContinuousGraph := @p157_l30

theorem remark_6_8_4 (ho : IsOpen E) (hf : ContinuouslyDifferentiable E (scalarMap f))
    (hn : ∀ y ∈ E, f y = 0 → ¬ CriticalPoint E f y) :
    LocallyContinuousGraph {y | y ∈ E ∧ f y = 0} := by
  rintro y ⟨hy,hz⟩
  obtain ⟨i,U,V,g,hg,hc⟩ := p157_l21 ho hf hy hz (hn _ hy hz)
  obtain ⟨_,hD⟩ := (continuousDerivativeField hg.domain).mp hc
  refine ⟨i,U,V,g,hg.domain,hg.neighborhood,hg.center,?_,?_⟩
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_continuousOn hD.continuousOn
  · rw [← hg.graph]
    ext z
    exact ⟨fun ⟨⟨_,h⟩,hv⟩ => ⟨hv,h⟩,fun ⟨hv,h⟩ => ⟨⟨hg.subset hv,h⟩,hv⟩⟩

abbrev RegularZeroSetIsManifold := @remark_6_8_4

end

end Tao.Analysis2.Chapter06
