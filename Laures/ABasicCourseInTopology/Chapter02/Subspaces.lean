import Laures.ABasicCourseInTopology.Chapter01.Metrics
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology TopologicalSpace Set
universe u

variable {M : Type u} {X Y : Type*} [tX : TopologicalSpace X] [TopologicalSpace Y]

theorem p029_l21 (f : M → X) (t : TopologicalSpace M) :
    (Continuous[t,tX] f ↔ ∀ U, IsOpen U → IsOpen[t] (f ⁻¹' U)) ∧
      Continuous[⊥,tX] f := ⟨continuous_def, continuous_iff_le_induced.mpr bot_le⟩
abbrev OpenTestsAndDiscreteSource := @p029_l21

abbrev definition_2_1_1 (f : M → X) := induced f tX
abbrev InducedTopology := @definition_2_1_1

theorem p030_l08 (f : M → X) (t : TopologicalSpace M) :
    (∀ s, IsOpen[InducedTopology f] s ↔ ∃ U, IsOpen U ∧ f ⁻¹' U = s) ∧
    (Continuous[t,tX] f ↔ t ≤ InducedTopology f) :=
  ⟨fun _ => isOpen_induced_iff, continuous_iff_le_induced⟩
abbrev CoarsestForOneMap := @p030_l08

theorem figure_2_1 (S : Set X) (s : Set S) :
    IsOpen s ↔ ∃ U : Set X, IsOpen U ∧ Subtype.val '' s = U ∩ S := by
  constructor
  · exact fun h => by
      obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp h
      refine ⟨U,hU,?_⟩
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨hz,z.property⟩
      · exact fun hx => ⟨⟨x,hx.2⟩,hx.1,rfl⟩
  · rintro ⟨U,hU,e⟩
    have he : s = Subtype.val ⁻¹' U := by
      ext x
      have hx := Set.ext_iff.mp e x.val
      simpa [x.property] using hx
    rw [he]
    exact hU.preimage continuous_subtype_val
abbrev RelativeOpensAsIntersections := @figure_2_1

abbrev isolatedInterval := Icc (0 : ℝ) 1 ∪ {2}

theorem example_2_1_2 :
    IsOpen ((Subtype.val : isolatedInterval → ℝ) ⁻¹' {2}) ∧
    ¬ IsOpen ({2} : Set ℝ) ∧
    IsOpen ((Subtype.val : isolatedInterval → ℝ) ⁻¹' Ioc 0 1) := by
  refine ⟨?_, not_isOpen_singleton _, ?_⟩
  · refine isOpen_induced_iff.mpr ⟨Ioo 1 3, isOpen_Ioo, ?_⟩
    ext x
    have hx := x.property
    simp only [isolatedInterval, mem_union, mem_Icc, mem_singleton_iff,
      mem_preimage, mem_Ioo] at hx ⊢
    rcases hx with h|h <;> constructor <;> intro h' <;> first | exact h | constructor <;> linarith | linarith
  · refine isOpen_induced_iff.mpr ⟨Ioo 0 2, isOpen_Ioo, ?_⟩
    ext x
    have hx := x.property
    simp only [isolatedInterval, mem_union, mem_Icc, mem_singleton_iff,
      mem_preimage, mem_Ioo, mem_Ioc] at hx ⊢
    rcases hx with h|h <;> constructor <;> intro h' <;> constructor <;> linarith
abbrev IsolatedPointAndHalfOpenInterval := example_2_1_2

theorem p030_l23 {A : Type*} [MetricSpace A] (S : Set A) (x : S) (r : ℝ) :
    Metric.ball x r = Subtype.val ⁻¹' Metric.ball x.val r := rfl
abbrev SubspaceBall := @p030_l23

theorem p030_l27 [TopologicalSpace M] (f : M → X) (g : Y → M)
    (hf : Continuous f) (hg : Continuous g) : Continuous (f ∘ g) := hf.comp hg
abbrev TestByComposition := @p030_l27

theorem theorem_2_1_3 (f : M → X) (t : TopologicalSpace M) :
    t = InducedTopology f ↔ ∀ (T : Type u) (s : TopologicalSpace T) (g : T → M),
      Continuous[s,t] g ↔ Continuous[s,tX] (f ∘ g) := by
  constructor
  · rintro rfl T s g
    exact continuous_induced_rng
  · intro h
    exact le_antisymm (continuous_iff_le_induced.mp ((h M t id).mp continuous_id))
      (continuous_id_iff_le.mp ((h M (InducedTopology f) id).mpr continuous_induced_dom))
abbrev InducedUniversalProperty := @theorem_2_1_3

theorem p032_l04 (S : Set X) :
    IsOpen (univ : Set S) ∧ IsClosed (univ : Set S) ∧
    ∃ A : Set ℝ, ¬ IsOpen A ∧ ¬ IsClosed A := by
  refine ⟨isOpen_univ, isClosed_univ, Ioc 0 1, ?_, ?_⟩
  · intro h
    have hm : (1 : ℝ) ∈ interior (Ioc 0 1) := h.interior_eq.symm ▸
      (show (1 : ℝ) ∈ Ioc 0 1 by simp)
    simp [interior_Ioc] at hm
  · intro h
    have hm : (0 : ℝ) ∈ closure (Ioc 0 1) := by rw [closure_Ioc (by norm_num)]; simp
    rw [h.closure_eq] at hm
    simp at hm
abbrev RelativeClopenNotAbsolute := @p032_l04

theorem p032_l07 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (V : Submodule ℝ E) : IsEmbedding (Subtype.val : V → E) := .subtypeVal
abbrev LinearSubspaceInclusion := @p032_l07

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev p032_l11 (n : ℕ) := {x : Rn (n+1) | ‖x‖ = 1}
abbrev UnitSphere := p032_l11

theorem p032_l09 (n : ℕ) : ¬ ∃ V : Submodule ℝ (Rn (n+1)), (V : Set _) = UnitSphere n := by
  rintro ⟨V,h⟩
  have hz : (0 : Rn (n+1)) ∈ UnitSphere n := h ▸ V.zero_mem
  simp [UnitSphere,p032_l11] at hz
abbrev SphereNotLinear := p032_l09

abbrev definition_2_1_4 (f : X → Y) := IsEmbedding f
abbrev EmbeddingCriterion := @definition_2_1_4

theorem remark_2_1_5 (f : X → Y) :
    IsEmbedding f ↔ ∃ e : X ≃ₜ range f, ∀ x, (e x).val = f x := by
  constructor
  · exact fun h => ⟨h.toHomeomorph, fun _ => rfl⟩
  · rintro ⟨e,he⟩
    have h : Subtype.val ∘ e = f := funext he
    exact h ▸ (IsEmbedding.subtypeVal.comp e.isEmbedding)
abbrev HomeomorphismOntoImage := @remark_2_1_5

abbrev example_2_1_6 := {f : UnitSphere 1 → Rn 3 // IsEmbedding f}
abbrev Knot := example_2_1_6

def circleSphere : Circle ≃ₜ ↥(UnitSphere 1) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere (0 : ℂ) 1 ↔ ‖Complex.orthonormalBasisOneI.repr z‖ = 1
    rw [mem_sphere_zero_iff_norm,Complex.orthonormalBasisOneI.repr.norm_map]

end Laures.ABasicCourseInTopology.Chapter02
