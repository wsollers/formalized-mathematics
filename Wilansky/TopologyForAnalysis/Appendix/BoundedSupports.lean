import Wilansky.TopologyForAnalysis.Appendix.FiniteSequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter12
open scoped Pointwise

namespace BoundedSupports

abbrev V := ℝ →₀ ℝ

def active (S : Set V) := ⋃ x ∈ S, (↑x.support : Set ℝ)

private lemma coordinate {S : Set V} {i : ℝ} :
    i ∈ active S ↔ ∃ x ∈ S, x i ≠ 0 := by
  simp [active,Finsupp.mem_support_iff]

private def test (w : ℝ → ℝ) (i : ℝ) : Seminorm ℝ V :=
  (normSeminorm ℝ ℝ).comp (w i • (Finsupp.lapply i : V →ₗ[ℝ] ℝ))

-- The weights need not be bounded: each individual vector sees only
-- finitely many of them. Hence one seminorm dominates all the tests.
private lemma envelope (w : ℝ → ℝ) :
    ∃ p : Seminorm ℝ V, ∀ (i : ℝ) (x : V), ‖w i * x i‖ ≤ p x := by
  have bounded : BddAbove (range (test w)) := by
    apply Seminorm.bddAbove_range_iff.mpr
    intro x
    apply Set.Finite.bddAbove
    apply ((x.support.finite_toSet.image (fun i => test w i x)).insert 0).subset
    rintro _ ⟨i,rfl⟩
    by_cases hit : i ∈ x.support
    · exact Or.inr ⟨i,hit,rfl⟩
    · left
      change ‖w i * x i‖ = 0
      rw [Finsupp.notMem_support_iff.mp hit,mul_zero,norm_zero]
  obtain ⟨p,dominates⟩ := bounded
  exact ⟨p,fun i x => Seminorm.le_def.mp (dominates (mem_range_self i)) x⟩

variable [TopologicalSpace V]

private lemma finite {S : Set V} (continuous : ∀ p : Seminorm ℝ V, Continuous p)
    (bounded : VectorBounded S) : (active S).Finite := by
  classical
  by_contra infinite
  let e := Set.Infinite.natEmbedding (active S) infinite
  let i (n : ℕ) := (e n).val
  have one : Function.Injective i := Subtype.val_injective.comp e.injective
  choose x inside nonzero using fun n => coordinate.mp (e n).property
  let w := Function.extend i (fun n => (n : ℝ) / x n (i n)) (fun _ => 0)
  obtain ⟨p,dominates⟩ := envelope w
  have near : {x : V | p x < 1} ∈ 𝓝 0 :=
    (isOpen_lt (continuous p) continuous_const).mem_nhds (show p 0 < 1 by simp)
  obtain ⟨a,absorbs⟩ := bounded _ near
  obtain ⟨n,large⟩ := exists_nat_gt ‖a‖
  have lower := dominates (i n) (x n)
  rw [show w (i n) = (n : ℝ) / x n (i n) from one.extend_apply _ _ n,
    div_mul_cancel₀ _ (nonzero n),Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n)] at lower
  obtain ⟨y,small,eq⟩ := absorbs (inside n)
  change p y < 1 at small
  rw [← eq,map_smul_eq_mul] at lower
  exact large.not_ge (lower.trans (mul_le_of_le_one_right (norm_nonneg a) (le_of_lt small)))

private lemma notSeparable (continuous : ∀ p : Seminorm ℝ V, Continuous p) :
    ¬ SeparableSpace V := by
  intro separable
  obtain ⟨D,few,dense⟩ := exists_countable_dense V
  have small : (active D).Countable := few.biUnion fun x _ => x.support.finite_toSet.countable
  obtain ⟨i,miss⟩ := (ne_univ_iff_exists_notMem _).mp
    (show active D ≠ univ from fun eq => not_countable_univ (eq ▸ small))
  let p := test (fun _ => 1) i
  have zero : D ⊆ {x : V | p x = 0} := by
    intro x hit
    have vanishes : x i = 0 := Classical.byContradiction fun ne => miss (coordinate.mpr ⟨x,hit,ne⟩)
    change ‖(1 : ℝ) * x i‖ = 0
    rw [vanishes,mul_zero,norm_zero]
  have bad := closure_minimal zero (isClosed_eq (continuous p) continuous_const)
    (dense (Finsupp.single i 1))
  change ‖(1 : ℝ) * (Finsupp.single i (1 : ℝ)) i‖ = 0 at bad
  simp at bad

end BoundedSupports

open BoundedSupports in
theorem p379_l87 : ∃ t : TopologicalSpace V, letI := t
    VectorTopology (E := V) t ∧ T2Space V ∧
      (∀ S : Set V, VectorBounded S → SeparableSpace S) ∧ ¬ SeparableSpace V := by
  let tests : SeminormFamily ℝ V (Seminorm ℝ V) := id
  letI : TopologicalSpace V := tests.moduleFilterBasis.topology
  have generated : WithSeminorms tests := ⟨rfl⟩
  haveI := generated.topologicalAddGroup
  haveI := generated.continuousSMul
  haveI : T1Space V := generated.T1_of_separating (by
    intro x nonzero
    by_contra! vanishes
    apply nonzero
    apply Finsupp.ext
    intro i
    exact norm_eq_zero.mp (show ‖x i‖ = 0 from
      vanishes ((normSeminorm ℝ ℝ).comp (Finsupp.lapply i : V →ₗ[ℝ] ℝ))))
  have continuous : ∀ p : Seminorm ℝ V, Continuous p := fun p => generated.continuous_seminorm p
  refine ⟨inferInstance,⟨inferInstance,inferInstance⟩,inferInstance,?_,notSeparable continuous⟩
  intro S bounded
  let W : Submodule ℝ V := Finsupp.supported ℝ ℝ (active S)
  haveI : FiniteDimensional ℝ W := by
    unfold W
    rw [Finsupp.supported_eq_span_single]
    exact FiniteDimensional.span_of_finite ℝ ((BoundedSupports.finite continuous bounded).image _)
  have inside : S ⊆ (W : Set V) := fun x hx =>
    (Finsupp.mem_supported ℝ x).mpr fun _ hit => mem_iUnion₂.mpr ⟨x,hx,hit⟩
  let chart := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ↥W)
    (F := Fin (Module.finrank ℝ W) → ℝ) (Module.finrank_fin_fun ℝ).symm
  haveI : SecondCountableTopology W := chart.toHomeomorph.isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology S := (IsEmbedding.inclusion inside).secondCountableTopology
  infer_instance
abbrev BoundedSubsetsSeparableButNotTheVectorSpace := p379_l87

end Wilansky.TopologyForAnalysis.Appendix
