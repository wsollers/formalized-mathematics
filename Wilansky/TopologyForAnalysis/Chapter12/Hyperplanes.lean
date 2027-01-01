import Wilansky.TopologyForAnalysis.Chapter12.VectorConstructions
import Wilansky.TopologyForAnalysis.Chapter09.Category
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev problem_12_4_111_def (S : Submodule ℝ E) := IsCoatom S
abbrev MaximalProperSubspace := @problem_12_4_111_def -- 295:46-47 =IsCoatom

private theorem outsideVector {S : Submodule ℝ E} (proper : S ≠ ⊤) : ∃ x, x ∉ S := by
  by_contra! full
  exact proper (top_unique fun x _ => full x)

-- `S ≠ ⊤` added because of Errata Wilansky-078.
theorem problem_12_4_111_every (S : Submodule ℝ E) :
    IsCoatom S ↔ S ≠ ⊤ ∧ ∀ x ∉ S, S ⊔ Submodule.span ℝ {x} = ⊤ := by
  constructor
  · intro maximal
    refine ⟨maximal.1,fun x outside => maximal.lt_iff.mp (lt_of_le_not_ge le_sup_left ?_)⟩
    exact fun reverse => outside (reverse (Submodule.mem_sup_right
      (Submodule.subset_span (mem_singleton x))))
  rintro ⟨proper,spans⟩
  refine ⟨proper,fun T larger => ?_⟩
  obtain ⟨x,member,outside⟩ := Set.not_subset.mp
    (show ¬ (T : Set E) ⊆ S from larger.not_ge)
  apply top_unique
  rw [← spans x outside]
  exact sup_le larger.le (Submodule.span_le.mpr (singleton_subset_iff.mpr member))
abbrev HyperplaneGeneratedWithAnyExteriorVector := @problem_12_4_111_every -- 295:47-49

theorem problem_12_4_111_dim (S : Submodule ℝ E) :
    IsCoatom S ↔ Module.finrank ℝ (E ⧸ S) = 1 := by
  have nonzero (x : E) (outside : x ∉ S) : S.mkQ x ≠ 0 := by
    simpa [← LinearMap.mem_ker] using outside
  have criterion (x : E) (outside : x ∉ S) :
      Module.finrank ℝ (E ⧸ S) = 1 ↔ S ⊔ Submodule.span ℝ {x} = ⊤ := by
    rw [finrank_eq_one_iff_of_nonzero _ (nonzero x outside),← Submodule.map_mkQ_eq_top,
      Submodule.map_span,image_singleton]
  rw [problem_12_4_111_every]
  constructor
  · rintro ⟨proper,spans⟩
    obtain ⟨x,outside⟩ := outsideVector proper
    exact (criterion x outside).mpr (spans x outside)
  intro dimension
  refine ⟨?_,fun x outside => (criterion x outside).mp dimension⟩
  obtain ⟨v,nonzero,_⟩ := finrank_eq_one_iff'.mp dimension
  obtain ⟨x,rfl⟩ := S.mkQ_surjective v
  intro full
  apply nonzero
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ,full]
  trivial
abbrev HyperplaneByOneDimensionalQuotient := @problem_12_4_111_dim -- 295:49

theorem problem_12_4_111_some (S : Submodule ℝ E) :
    IsCoatom S ↔ ∃ x ∉ S, S ⊔ Submodule.span ℝ {x} = ⊤ := by
  constructor
  · intro maximal
    obtain ⟨x,outside⟩ := outsideVector maximal.1
    exact ⟨x,outside,((problem_12_4_111_every S).mp maximal).2 x outside⟩
  rintro ⟨x,outside,spans⟩
  have nonzero : S.mkQ x ≠ 0 := by simpa [← LinearMap.mem_ker] using outside
  rw [problem_12_4_111_dim,finrank_eq_one_iff_of_nonzero _ nonzero]
  rw [← Submodule.map_mkQ_eq_top,Submodule.map_span,image_singleton] at spans
  exact spans
abbrev HyperplaneByOneAdditionalGenerator := @problem_12_4_111_some -- 295:48-49

theorem problem_12_4_111_nonzero (f : E →ₗ[ℝ] ℝ) (nonzero : f ≠ 0) :
    IsCoatom f.ker := by
  rw [problem_12_4_111_every]
  refine ⟨mt LinearMap.ker_eq_top.mp nonzero,fun x outside => top_unique fun y _ => ?_⟩
  have unit : f x ≠ 0 := outside
  let a := f y / f x
  exact Submodule.mem_sup.mpr ⟨y - a • x,by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ unit,sub_self],
    a • x,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
abbrev KernelOfNonzeroFormIsMaximal := @problem_12_4_111_nonzero -- 295:50-51

-- `f ≠ 0` added because of Errata Wilansky-078.
theorem problem_12_4_111_kernel (S : Submodule ℝ E) :
    IsCoatom S ↔ ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ f.ker = S := by
  constructor
  · intro maximal
    obtain ⟨x,outside⟩ := outsideVector maximal.1
    obtain ⟨f,hit,included⟩ := Submodule.exists_le_ker_of_notMem outside
    have nonzero : f ≠ 0 := fun equal => hit (by rw [equal]; rfl)
    exact ⟨f,nonzero,(maximal.le_iff.mp included).resolve_left
      (problem_12_4_111_nonzero f nonzero).1⟩
  rintro ⟨f,nonzero,rfl⟩
  exact problem_12_4_111_nonzero f nonzero
abbrev HyperplanesAreNontrivialKernels := @problem_12_4_111_kernel -- 295:49-50

theorem problem_12_4_111_counterexample :
    ¬ IsCoatom (⊤ : Submodule ℝ E) ∧
    (∀ x ∉ (⊤ : Submodule ℝ E), (⊤ : Submodule ℝ E) ⊔ Submodule.span ℝ {x} = ⊤) ∧
    (0 : E →ₗ[ℝ] ℝ).ker = ⊤ := by
  exact ⟨fun maximal => maximal.1 rfl,by simp,LinearMap.ker_eq_top.mpr rfl⟩
abbrev WholeSpaceRefutesUnrestrictedHyperplaneTests := @problem_12_4_111_counterexample -- 295:48-51

variable [t : TopologicalSpace E]
theorem problem_12_4_203 (infinite : ¬ Module.Finite ℝ E)
    (large : ¬ IsMeagre (univ : Set E)) :
    ∃ S : Submodule ℝ E, IsCoatom S ∧ ¬ IsMeagre (S : Set E) := by
  classical
  let basis := Module.Free.chooseBasis ℝ E
  haveI : Infinite (Module.Free.ChooseBasisIndex ℝ E) :=
    ⟨fun finite => infinite (Module.Finite.of_basis basis)⟩
  let indices := Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℝ E)
  let coordinate := fun n => basis.coord (indices n)
  by_contra! small
  apply large
  have negligible (n : ℕ) : IsMeagre ((coordinate n).ker : Set E) := by
    apply small _ (problem_12_4_111_nonzero _ ?_)
    intro zero
    have value := DFunLike.congr_fun zero (basis (indices n))
    simp [coordinate,Module.Basis.coord_apply] at value
  apply (isMeagre_iUnion negligible).mono
  intro x _
  have missing : ∃ n, indices n ∉ (basis.repr x).support := by
    by_contra! included
    exact (Set.infinite_range_of_injective indices.injective)
      ((basis.repr x).support.finite_toSet.subset (range_subset_iff.mpr included))
  obtain ⟨n,absent⟩ := missing
  exact mem_iUnion.mpr ⟨n,show basis.repr x (indices n) = 0 by simpa using absent⟩
abbrev NonmeagreHyperplaneBySparseCoordinates := @problem_12_4_203 -- 297:19-23

theorem problem_12_4_204 [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (infinite : ¬ Module.Finite ℝ E) (large : ¬ IsMeagre (univ : Set E)) :
    ∃ f : E →ₗ[ℝ] ℝ, ¬ Continuous f := by
  obtain ⟨S,maximal,substantial⟩ := problem_12_4_203 infinite large
  obtain ⟨f,_,kernel⟩ := (problem_12_4_111_kernel S).mp maximal
  refine ⟨f,fun regular => substantial (IsNowhereDense.isMeagre ?_)⟩
  have closed := (problem_12_4_104 f).mp regular
  rw [kernel] at closed
  change interior (closure (S : Set E)) = ∅
  rw [closed.closure_eq,problem_12_4_110_b S maximal.1]
abbrev NonmeagreInfiniteSpacesHaveDiscontinuousForms := @problem_12_4_204 -- 297:24-25

theorem problem_12_4_205 (infinite : ¬ Module.Finite ℝ E) :
    letI : TopologicalSpace E := sInf {s | VectorTopology (E := E) s}
    IsMeagre (univ : Set E) := by
  let finest := sInf {s | VectorTopology (E := E) s}
  have valid : VectorTopology finest := problem_12_4_9_a _ (fun _ member => member)
  letI : TopologicalSpace E := finest
  haveI := valid.1
  haveI := valid.2
  by_contra large
  obtain ⟨f,irregular⟩ := problem_12_4_204 infinite large
  have induced : VectorTopology (TopologicalSpace.induced f inferInstance) :=
    ⟨topologicalAddGroup_induced f,continuousSMul_induced f⟩
  exact irregular (continuous_iff_le_induced.mpr (sInf_le induced))
abbrev FinestInfiniteVectorTopologyIsMeagre := @problem_12_4_205 -- 297:26-31

end Wilansky.TopologyForAnalysis.Chapter12
