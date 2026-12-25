import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Dirichlet

/-!
# The Szegő expansion on a smoothly bounded domain

Lebl states (5.2) without proof on p. 166. Choose the Poisson densities
constructed for p. 165. Any such choice gives the same Hardy evaluations
because the continuous holomorphic traces are dense. Use the Riesz
vectors and the compact convergence argument from the Bergman expansion,
then put the second argument in the conjugate domain as in print.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Filter Set
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {U : Set (Space n)}

section Uniqueness
variable {σ : Measure (Surface U)} {P Q : Space n → TraceL2 σ}

-- On continuous holomorphic traces the two values are the interior
-- value of the same function. Both functionals are continuous on L².
lemma hardy_value_unique (o : IsOpen U) (p : DirichletData P) (q : DirichletData Q)
    (F : H σ) {z : Space n} (hz : z ∈ U) : p165_l30 P F z = p165_l30 Q F z := by
  let S := {G : TraceL2 σ | ⟪P z, G⟫_ℂ = ⟪Q z, G⟫_ℂ}
  have closed : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have pair (R : Space n → TraceL2 σ) (G : H σ) : ⟪R z, G.val⟫_ℂ = p165_l30 R G z := by
    simp only [p165_l30, L2.inner_def, RCLike.inner_apply]
  have sub : (traces σ : Set (TraceL2 σ)) ⊆ S := by
    intro G hG
    let V : H σ := ⟨G, (traces σ).le_topologicalClosure hG⟩
    obtain ⟨f, hf, eq⟩ := hG
    change ⟪P z, V.val⟫_ℂ = ⟪Q z, V.val⟫_ℂ
    rw [pair P V, pair Q V, p165_l37 o p hf eq hz, p165_l37 o q hf eq hz]
  rw [← pair, ← pair]
  exact closure_minimal sub closed F.property

lemma szego_kernel_unique (o : IsOpen U) (p : DirichletData P) (q : DirichletData Q)
    {z w : Space n} (hz : z ∈ U) (hw : w ∈ U) : p166_l16 P z w = p166_l16 Q z w := by
  have vectors (x : Space n) (hx : x ∈ U) : p165_l41 P x = p165_l41 Q x := by
    apply (InnerProductSpace.toDual ℂ (H σ)).injective
    apply ContinuousLinearMap.ext
    intro F
    change ⟪p165_l41 P x, F⟫_ℂ = ⟪p165_l41 Q x, F⟫_ℂ
    rw [← p165_l42, ← p165_l42]
    exact hardy_value_unique o p q F hx
  rw [p166_l16, p166_l16, vectors z hz, vectors w hw]

end Uniqueness

variable [NeZero n]

def smoothPoisson (smooth : Chapter02.SmoothBoundary U) (bounded : Bornology.IsBounded U) :
    Space n → TraceL2 (smoothSurfaceMeasure U) := (p165_l35 smooth bounded).choose

-- The argument η of U* represents the complex conjugate of w in U.
def originalPoint (η : Space n) : Space n := fun j => conj (η j)

/-- Lebl, p. 166, lines 17–24. For every complete orthonormal system
the series for the interior Szegő kernel converges uniformly on compact
subsets of U × U*. The basis functions here are their Poisson extensions. -/
theorem equation_5_2_general (smooth : Chapter02.SmoothBoundary U)
    (bounded : Bornology.IsBounded U) {ι : Type*}
    (b : HilbertBasis ι ℂ (H (smoothSurfaceMeasure U))) :
    let P := smoothPoisson smooth bounded
    DirichletData P ∧
    (∀ F, DifferentiableOn ℂ (p165_l30 P F) U) ∧
    (∀ z ∈ U, ∀ η ∈ p162_l13 U,
      HasSum (fun i => p165_l30 P (b i) z * conj (p165_l30 P (b i) (originalPoint η)))
        (p166_l16 P z (originalPoint η))) ∧
    ∀ K : Set (Space n × Space n), IsCompact K → K ⊆ U ×ˢ p162_l13 U →
      TendstoUniformlyOn (fun t : Finset ι => fun p : Space n × Space n =>
        ∑ i ∈ t, p165_l30 P (b i) p.1 * conj (p165_l30 P (b i) (originalPoint p.2)))
        (fun p => p166_l16 P p.1 (originalPoint p.2)) atTop K := by
  let P := smoothPoisson smooth bounded
  have data : DirichletData P := (p165_l35 smooth bounded).choose_spec
  refine ⟨data, p166_l13 smooth.1 data, ?_, ?_⟩
  · intro z hz η hη
    have pair : {(z, originalPoint η)} ⊆ U ×ˢ U := singleton_subset_iff.mpr ⟨hz, hη⟩
    exact (equation_5_2 P data.1 b isCompact_singleton pair).1 z hz _ hη
  intro K compact sub
  let reflectPair (p : Space n × Space n) := (p.1, originalPoint p.2)
  have cont : Continuous reflectPair := by unfold reflectPair originalPoint; fun_prop
  have inside : reflectPair '' K ⊆ U ×ˢ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(sub hp).1, (sub hp).2⟩
  have uniform := (equation_5_2 P data.1 b (compact.image cont) inside).2
  exact (uniform.comp reflectPair).mono (subset_preimage_image _ _)

abbrev SmoothSzegoBasisExpansion := @equation_5_2_general

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
