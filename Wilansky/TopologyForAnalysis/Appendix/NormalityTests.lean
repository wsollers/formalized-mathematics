import Mathlib.Algebra.Group.Subgroup.Lattice
import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Wilansky.TopologyForAnalysis.Chapter08.GluedExtension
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

open Set in
theorem p370_l89_corrected {X : Type*} [TopologicalSpace X] (hemi : Hemicompact X)
    -- T2Space X: added because of Errata Wilansky-103.
    [T2Space X] : NormalSpace (CompactCoherentification X) := by
  classical
  obtain ⟨family,countable,valid,dominates⟩ := hemi
  obtain ⟨member,start,_⟩ := dominates ∅ ⟨isClosed_empty,isCompact_empty⟩
  obtain ⟨enumerate,rfl⟩ := countable.exists_eq_range ⟨member,start⟩
  let K : ℕ → Set X := accumulate enumerate
  have grow : Monotone K := monotone_accumulate
  have compact (n : ℕ) : IsCompact (K n) :=
    isCompact_accumulate (fun k => (valid ⟨k,rfl⟩).2) n
  have catches {S : Set X} (hS : IsCompact S) : ∃ n, S ⊆ K n := by
    obtain ⟨_,⟨n,rfl⟩,inside⟩ := dominates S ⟨hS.isClosed,hS⟩
    exact ⟨n,inside.trans subset_accumulate⟩
  constructor
  intro A B left right apart
  have trace {S : Set (CompactCoherentification X)} (hS : IsClosed S) (n : ℕ) :
      IsClosed ((Subtype.val : K n → X) ⁻¹' (CompactCoherentification.mk X ⁻¹' S)) :=
    CompactCoherentification.isClosed_iff.mp hS (K n) (compact n)
  let A' : Set X := CompactCoherentification.mk X ⁻¹' A
  let B' : Set X := CompactCoherentification.mk X ⁻¹' B
  let Good (n : ℕ) (g : X → ℝ) :=
    ContinuousOn g (K n) ∧ (∀ x ∈ K n ∩ A', g x = 0) ∧ ∀ x ∈ K n ∩ B', g x = 1
  have extend (n : ℕ) (D : Set X) (hD : IsClosed D) (sub : D ⊆ K n) (g : X → ℝ)
      (regular : ContinuousOn g D) (zero : ∀ x ∈ D ∩ A', g x = 0) (one : ∀ x ∈ D ∩ B', g x = 1) :
      ∃ h, Good n h ∧ ∀ x ∈ D, h x = g x := by
    haveI : CompactSpace (K n) := isCompact_iff_compactSpace.mp (compact n)
    obtain ⟨F,agree,low,high⟩ := extendBetween (D := (Subtype.val : K n → X) ⁻¹' D)
      (hD.preimage continuous_subtype_val) (trace left n) (trace right n)
      ((apart.preimage (CompactCoherentification.mk X)).preimage _) (fun x => g x)
      (regular.comp continuous_subtype_val.continuousOn fun _ h => h)
      (fun x hx => zero x ⟨hx.2,hx.1⟩) (fun x hx => one x ⟨hx.2,hx.1⟩)
    let h : X → ℝ := fun x => if hx : x ∈ K n then F ⟨x,hx⟩ else 0
    have value (x : X) (hx : x ∈ K n) : h x = F ⟨x,hx⟩ := dif_pos hx
    refine ⟨h,⟨?_,fun x hx => (value x hx.1).trans (low _ hx.2),
      fun x hx => (value x hx.1).trans (high _ hx.2)⟩,
      fun x hx => (value x (sub hx)).trans (agree _ hx)⟩
    rw [continuousOn_iff_continuous_restrict,
      show (K n).restrict h = F from funext fun x => value x x.property]
    exact F.continuous
  obtain ⟨g0,good0,_⟩ := extend 0 ∅ isClosed_empty (empty_subset _) 0 (continuousOn_empty _)
    (fun _ h => h.1.elim) (fun _ h => h.1.elim)
  have next (n : ℕ) (g : {g // Good n g}) : ∃ h : {g // Good (n+1) g}, ∀ x ∈ K n, h.1 x = g.1 x := by
    obtain ⟨h,good,agree⟩ := extend (n+1) (K n) (compact n).isClosed (grow n.le_succ) g.1
      g.2.1 g.2.2.1 g.2.2.2
    exact ⟨⟨h,good⟩,agree⟩
  choose advance keeps using next
  let g (n : ℕ) : {g // Good n g} := Nat.rec ⟨g0,good0⟩ advance n
  have stable {m n : ℕ} (le : m ≤ n) : ∀ x ∈ K m, (g n).1 x = (g m).1 x := by
    induction n, le using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n le ih => exact fun x hx => (keeps n (g n) x (grow le hx)).trans (ih x hx)
  have located (x : X) : ∃ n, x ∈ K n :=
    (catches (isCompact_singleton (x := x))).imp fun n h => h rfl
  choose index located using located
  let limit : X → ℝ := fun x => (g (index x)).1 x
  have value (n : ℕ) (x : X) (hx : x ∈ K n) : limit x = (g n).1 x := by
    rcases le_total (index x) n with le | le
    · exact (stable le x (located x)).symm
    · exact stable le x hx
  let H : CompactCoherentification X → ℝ := limit ∘ (CompactCoherentification.mk X).symm
  have continuous : Continuous H := by
    rw [CompactCoherentification.continuous_dom_iff]
    intro S hS
    obtain ⟨n,inside⟩ := catches hS
    exact ((g n).2.1.congr (value n)).mono inside
  refine ⟨H ⁻¹' Iio (1/2),H ⁻¹' Ioi (1/2),isOpen_Iio.preimage continuous,
    isOpen_Ioi.preimage continuous,?_,?_,?_⟩
  · intro x hx
    have : H x = 0 := (g (index ((CompactCoherentification.mk X).symm x))).2.2.1 _ ⟨located _,hx⟩
    change H x < 1/2
    rw [this]; norm_num
  · intro x hx
    have : H x = 1 := (g (index ((CompactCoherentification.mk X).symm x))).2.2.2 _ ⟨located _,hx⟩
    change 1/2 < H x
    rw [this]; norm_num
  · exact disjoint_left.mpr fun x (h : H x < 1/2) (k : 1/2 < H x) => lt_asymm h k
abbrev HausdorffHemicompactAssociatedKTopologyNormal := @p370_l89_corrected

end Wilansky.TopologyForAnalysis.Appendix
