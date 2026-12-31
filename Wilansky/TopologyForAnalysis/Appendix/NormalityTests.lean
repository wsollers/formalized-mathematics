import Mathlib.Algebra.Group.Subgroup.Lattice
import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Wilansky.TopologyForAnalysis.Chapter12.GroupUniformities
import Wilansky.TopologyForAnalysis.Appendix.CompactTests
import Wilansky.TopologyForAnalysis.Appendix.NeighborhoodCriteria
import Wilansky.TopologyForAnalysis.Appendix.TopologyChanges
import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter05.Reversibility
import Wilansky.TopologyForAnalysis.Chapter12.NullSequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Topology TopologicalSpace Chapter05 Chapter08
open scoped ZeroAtInfty

-- The separation argument works for either topology on C₀. In the weak
-- topology it is the additive group, not the norm metric, giving regularity.
theorem p370_l29 (X : Type*) [TopologicalSpace X] :
    (LindelofSpace (WeakSpace ℝ C₀(X, ℝ)) → NormalSpace (WeakSpace ℝ C₀(X, ℝ))) ∧
    (LindelofSpace C₀(X, ℝ) → NormalSpace C₀(X, ℝ)) :=
  ⟨fun _ => theorem_5_3_5.1,fun _ => theorem_5_3_5.1⟩
abbrev LindelofFunctionsVanishingAtInfinityNormal := p370_l29

section FreeGroup
open Set Chapter04
variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {e : X → G}

-- A word uses only finitely many generators. Take the union of their
-- point closures so the argument works even without closed points.
private theorem wordSupport {p g : G} (outside : ∀ x, p ∉ closure {e x})
    (word : g ∈ Subgroup.closure (range e)) :
    ∃ K : Set G, IsClosed K ∧ p ∉ K ∧
      ∀ h : C(G,ℝ), (∀ a b, h (a * b) = h a + h b) →
        (∀ x, e x ∈ K → h (e x) = 0) → h g = 0 := by
  induction word using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨x,rfl⟩ := ha
    exact ⟨_,isClosed_closure,outside x,fun _ _ zero => zero x (subset_closure rfl)⟩
  | one =>
    refine ⟨∅,isClosed_empty,notMem_empty _,fun h add _ => ?_⟩
    have eq := add 1 1
    rw [one_mul] at eq
    linarith
  | mul a b _ _ left right =>
    obtain ⟨A,closedA,missA,first⟩ := left
    obtain ⟨B,closedB,missB,second⟩ := right
    refine ⟨A ∪ B,closedA.union closedB,fun hit => hit.elim missA missB,fun h add zero => ?_⟩
    rw [add,first h add (fun x hx => zero x (Or.inl hx)),
      second h add (fun x hx => zero x (Or.inr hx)),add_zero]
  | inv a _ ih =>
    obtain ⟨K,closed,miss,vanish⟩ := ih
    refine ⟨K,closed,miss,fun h add zero => ?_⟩
    have unit := add 1 1
    have eq := add a a⁻¹
    rw [one_mul] at unit
    rw [mul_inv_cancel,vanish h add zero] at eq
    linarith

-- Only the real-valued case of the free group's extension property is needed.
theorem p370_l74 (embedding : IsEmbedding e) (generated : Subgroup.closure (range e) = ⊤)
    (extend : ∀ f : C(X,ℝ), ∃ h : C(G,ℝ), (∀ a b, h (a * b) = h a + h b) ∧ h ∘ e = f)
    (bad : ¬ NormalSpace X) : ¬ NormalSpace G := by
  intro normal
  haveI := Chapter12.theorem_12_1_4_regular (G := G)
  apply bad
  constructor
  intro A B left right apart
  have separate : Disjoint (closure (e '' A)) (closure (e '' B)) := by
    refine disjoint_left.mpr fun p ha hb => ?_
    have outside (x : X) : p ∉ closure {e x} := by
      intro hit
      have back := specializes_iff_mem_closure.mp (specializes_iff_mem_closure.mpr hit).symm
      have belongs {S : Set X} (closed : IsClosed S) (near : p ∈ closure (e '' S)) : x ∈ S := by
        rw [← closed.closure_eq,embedding.closure_eq_preimage_closure_image]
        exact closure_minimal (singleton_subset_iff.mpr near) isClosed_closure back
      exact disjoint_left.mp apart (belongs left ha) (belongs right hb)
    obtain ⟨K,closed,miss,vanish⟩ := wordSupport outside
      (show p ∈ Subgroup.closure (range e) by rw [generated]; trivial)
    obtain ⟨f,zero,one,_⟩ := p081_l10.mp inferInstance p K closed miss
    let u : C(G,ℝ) := 1 - f
    obtain ⟨h,add,agrees⟩ := extend ⟨u ∘ e,u.continuous.comp embedding.continuous⟩
    have eq : h p = u p := by
      refine closure_minimal (s := e '' A) ?_ (isClosed_eq h.continuous u.continuous) ha
      rintro _ ⟨x,_,rfl⟩
      exact congrFun agrees x
    have hp : h p = 0 := vanish h add (by
      intro x hy
      rw [show h (e x) = u (e x) from congrFun agrees x]
      change 1 - f (e x) = 0
      exact sub_eq_zero.mpr (one hy).symm)
    have peak : u p = 1 := by
      change 1 - f p = 1
      rw [show f p = 0 from zero rfl,sub_zero]
    exact zero_ne_one (hp.symm.trans (eq.trans peak))
  obtain ⟨U,V,first,second,covers,includes,disjoint⟩ :=
    normal_separation isClosed_closure isClosed_closure separate
  exact ⟨e ⁻¹' U,e ⁻¹' V,first.preimage embedding.continuous,second.preimage embedding.continuous,
    fun _ h => covers (subset_closure (mem_image_of_mem _ h)),
    fun _ h => includes (subset_closure (mem_image_of_mem _ h)),disjoint.preimage e⟩
abbrev FreeGroupOnNonnormalSpaceNotNormal := @p370_l74

end FreeGroup

theorem p378_l82 :
    letI : TopologicalSpace ℕ := .cofinite
    LocallyCompactSpace ℕ ∧ LindelofSpace (WeakSpace ℝ C₀(ℕ, ℝ)) ∧
      ¬ PseudoMetrizableSpace ℕ := by
  letI : TopologicalSpace ℕ := .cofinite
  letI : CompactSpace ℕ := p378_l46.2.2.1
  refine ⟨p378_l46.2.1,?_,p378_l46.2.2.2⟩
  let unit : C₀(ℕ, ℝ) :=
    { toFun := fun _ => 1
      continuous_toFun := continuous_const
      zero_at_infty' := by simp }
  have constants : Continuous (fun r : ℝ => r • unit) := continuous_id.smul continuous_const
  have onto : Function.Surjective (fun r : ℝ => r • unit) := by
    intro f
    refine ⟨f 0,ZeroAtInftyContinuousMap.ext fun n => ?_⟩
    change f 0 * 1 = f n
    exact (mul_one _).trans (problem_5_1_209 (map := fun k => f k) f.continuous_toFun 0 n)
  exact LindelofSpace.of_continuous_surjective (Chapter12.p288_l47.comp constants)
    ((toWeakSpace ℝ C₀(ℕ, ℝ)).surjective.comp onto)
abbrev WeakLindelofFunctionsNeedNotGivePseudometrizableDomain := p378_l82

theorem p370_l89_counterexample :
    letI : TopologicalSpace ℕ := .cofinite
    T1Space ℕ ∧ Hemicompact ℕ ∧ ¬ NormalSpace (CompactCoherentification ℕ) := by
  letI : TopologicalSpace ℕ := .cofinite
  letI : CompactSpace ℕ := p378_l46.2.2.1
  letI : LocallyCompactSpace ℕ := p378_l46.2.1
  refine ⟨p378_l46.1,p363_l13,fun normal => ?_⟩
  let e : ℕ ≃ₜ CompactCoherentification ℕ := CompactCoherentification.homeo
  exact p370_l59.2 (p370_l94 e.isEmbedding.isInducing e.surjective)
abbrev CofiniteCompactRefinementNotNormal := p370_l89_counterexample

end Wilansky.TopologyForAnalysis.Appendix
