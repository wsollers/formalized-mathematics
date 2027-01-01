import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace
universe u
variable {X : Type u} [TopologicalSpace X] {S : Set X}

def p079_l37 (S : Set X) := ∃ f : C(X,ℝ), S = {x | f x = 0}
abbrev IsContinuousZeroSet := @p079_l37
theorem problem_4_2_107 (f : C(X,ℝ)) (a : ℝ) : IsContinuousZeroSet {x | f x ≤ a} := by
  refine ⟨⟨fun x => max (f x - a) 0,(f.continuous.sub continuous_const).max continuous_const⟩,?_⟩
  ext x
  change f x ≤ a ↔ max (f x - a) 0 = 0
  exact ⟨fun below => max_eq_right (sub_nonpos.2 below),
    fun equal => sub_nonpos.1 ((le_max_left ..).trans equal.le)⟩
abbrev SublevelZeroSet := @problem_4_2_107
theorem problem_4_3_4 (zero : IsContinuousZeroSet S) : IsGδ S := by
  obtain ⟨f,rfl⟩ := zero
  exact (isClosed_singleton (x := (0 : ℝ))).isGδ.preimage f.continuous
abbrev ZeroSetIsGDelta := @problem_4_3_4
theorem problem_4_3_4_hint (f : C(X,ℝ)) :
    {x | f x = 0} = ⋂ n : ℕ, {x | |f x| < 1 / ((n:ℝ) + 1)} := by
  ext x
  simp only [mem_setOf_eq,mem_iInter]
  constructor
  · intro zero n
    rw [zero,abs_zero]; positivity
  · intro small
    by_contra nonzero
    obtain ⟨n,bound⟩ := exists_nat_one_div_lt (abs_pos.2 nonzero)
    exact bound.not_gt (small n)
abbrev ZeroFiberByReciprocalThresholds := @problem_4_3_4_hint
theorem zeroInsideGDelta [CompletelyRegularSpace X] {x : X} (inside : x ∈ S)
    (countable : IsGδ S) : ∃ f : C(X,ℝ), f x = 0 ∧ ∀ y, f y = 0 → y ∈ S := by
  obtain ⟨U,opened,equal⟩ := countable.eq_iInter_nat
  have member (n : ℕ) : x ∈ U n := mem_iInter.1 (equal ▸ inside) n
  choose f zero one bounds using fun n => p081_l10.1 (inferInstanceAs (CompletelyRegularSpace X))
    x (U n)ᶜ (opened n).isClosed_compl (not_not.2 (member n))
  let term := fun (n : ℕ) (y : X) => min |f n y| ((1 / 2 : ℝ) ^ n)
  have nonnegative (n : ℕ) (y : X) : 0 ≤ term n y := le_min (abs_nonneg _) (by positivity)
  have majorant (n : ℕ) (y : X) : ‖term n y‖ ≤ (1 / 2 : ℝ) ^ n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative n y)]
    exact min_le_right ..
  have continuous := continuous_tsum (f := term)
    (fun n => (f n).continuous.abs.min continuous_const) summable_geometric_two majorant
  refine ⟨⟨_,continuous⟩,?_,?_⟩
  · change ∑' n, term n x = 0
    have vanishes (n : ℕ) : term n x = 0 := by
      have atCenter : f n x = 0 := zero n rfl
      simp [term,atCenter,min_eq_left (by positivity : (0 : ℝ) ≤ (1/2)^n)]
    simp [vanishes]
  · intro y vanishes
    change ∑' n, term n y = 0 at vanishes
    rw [equal,mem_iInter]
    intro n
    by_contra outside
    have atPoint : f n y = 1 := one n outside
    have positive : 0 < term n y := lt_min (abs_pos.2 (by rw [atPoint]; norm_num)) (by positivity)
    have finite : Summable (fun k => term k y) :=
      Summable.of_norm_bounded summable_geometric_two fun k => majorant k y
    exact positive.not_ge ((finite.le_tsum n fun k _ => nonnegative k y).trans vanishes.le)

theorem problem_4_3_5 [T35Space X] (x : X) : IsContinuousZeroSet {x} ↔ IsGδ ({x} : Set X) := by
  refine ⟨problem_4_3_4,fun countable => ?_⟩
  obtain ⟨f,zero,only⟩ := zeroInsideGDelta (mem_singleton x) countable
  exact ⟨f,Subset.antisymm (singleton_subset_iff.mpr zero) (fun y => only y)⟩
abbrev TychonoffZeroSingletonCriterion := @problem_4_3_5

def p083_l39 (S : Set X) := IsContinuousZeroSet Sᶜ
abbrev CozeroSet := @p083_l39
theorem problem_4_3_6 [CompletelyRegularSpace X] : IsTopologicalBasis {U : Set X | CozeroSet U} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨f,equal⟩
    rw [← isClosed_compl_iff,equal]
    exact isClosed_eq f.continuous continuous_const
  · intro x U member opened
    obtain ⟨f,zero,one,_⟩ := problem_4_3_1.1 inferInstance x U (opened.mem_nhds member)
    refine ⟨{y | f y = 0}ᶜ,⟨f,compl_compl _⟩,?_,?_⟩
    · exact fun atZero => one_ne_zero ((show f x = 1 from one rfl).symm.trans atZero)
    · intro y inside
      exact Classical.byContradiction fun outside => inside (zero outside)
abbrev CozeroBasis := @problem_4_3_6
theorem problem_4_3_6_hint_counterexample : ∃ f : C(ℝ,ℝ), f 0 = 0 ∧
    EqOn f 1 (univ : Set ℝ)ᶜ ∧ (0 : ℝ) ∉ {y | 0 < f y} := ⟨0,by simp⟩
abbrev ZeroAtCenterCannotBePositive := problem_4_3_6_hint_counterexample
-- The values 0 and 1 are interchanged because of Errata Wilansky-021.
theorem problem_4_3_6_hint_corrected {x : X} {N : Set X} {f : C(X,ℝ)}
    (center : f x = 1) (outside : EqOn f 0 Nᶜ) (nonnegative : ∀ y, 0 ≤ f y) :
    x ∈ {y | 0 < f y} ∧ {y | 0 < f y} ⊆ N ∧ CozeroSet {y | 0 < f y} := by
  refine ⟨by simp [center],fun y positive => Classical.byContradiction fun absent =>
    (show 0 < f y from positive).ne' (outside absent),f,?_⟩
  ext y
  exact not_lt.trans ⟨fun below => le_antisymm below (nonnegative y),fun equal => equal.le⟩
abbrev PositiveBumpCozeroNeighborhood := @problem_4_3_6_hint_corrected

theorem problem_4_3_107 {M : Type*} [PseudoMetricSpace M] {A : Set M} (closed : IsClosed A) :
    IsContinuousZeroSet A := by
  rcases A.eq_empty_or_nonempty with rfl | inhabited
  · exact ⟨1,by ext; simp⟩
  · exact ⟨⟨_,problem_4_2_12_b A⟩,Set.ext fun _ => closed.mem_iff_infDist_zero inhabited⟩
abbrev ClosedPseudometricZeroSet := @problem_4_3_107

def p084_l21 {n : ℕ} (U : Fin n → Set X) (f : Fin n → C(X,ℝ)) :=
  (∀ i x, 0 ≤ f i x) ∧ (∀ x, ∑ i, f i x = 1) ∧ ∀ i x, x ∉ U i → f i x = 0
abbrev SubordinatePartition := @p084_l21
theorem problem_4_3_109 [NormalSpace X] {n : ℕ} {U : Fin n → Set X}
    (opened : ∀ i, IsOpen (U i)) (covers : iUnion U = univ) :
    ∃ f : Fin n → C(X,ℝ), SubordinatePartition U f := by
  obtain ⟨V,cover,_,smaller⟩ := problem_4_1_122 opened covers
  choose g zero one bounds using fun i => theorem_4_2_11 (opened i).isClosed_compl isClosed_closure
    (show Disjoint (U i)ᶜ (closure (V i)) from disjoint_left.2 fun _ outside member =>
      outside (smaller i member))
  let total := fun x => ∑ i, g i x
  have continuous : Continuous total := continuous_finsetSum _ fun i _ => (g i).continuous
  have positive (x : X) : 0 < total x := by
    obtain ⟨i,inside⟩ := mem_iUnion.1 (show x ∈ iUnion V by rw [cover]; trivial)
    have full : g i x = 1 := one i (subset_closure inside)
    exact lt_of_lt_of_le (by rw [full]; norm_num : 0 < g i x)
      (Finset.single_le_sum (f := fun j => g j x) (fun j _ => (bounds j x).1) (Finset.mem_univ i))
  let f : Fin n → C(X,ℝ) := fun i =>
    ⟨fun x => g i x / total x,(g i).continuous.div continuous fun x => (positive x).ne'⟩
  refine ⟨f,fun i x => div_nonneg (bounds i x).1 (positive x).le,fun x => ?_,fun i x outside => ?_⟩
  · change (∑ i, g i x / total x) = 1
    rw [← Finset.sum_div]
    exact div_self (positive x).ne'
  · change g i x / total x = 0
    rw [zero i outside]; simp
abbrev FinitePartitionOfUnity := @problem_4_3_109

def p084_l29 (family : SpaceProperty.{u}) (Y : Type*) [TopologicalSpace Y] :=
  ∀ (X : Type u) [TopologicalSpace X], family X → ∀ S : Set X, ¬ Dense S →
    ∃ f g : C(X,Y), f ≠ g ∧ EqOn f g S
abbrev DetectsNondensity := @p084_l29
theorem p084_l33_real : DetectsNondensity (@T35Space.{u}) ℝ := by
  intro X topology separated S missing
  obtain ⟨x,outside⟩ := not_forall.mp missing
  obtain ⟨f,zero,one,_⟩ := p081_l10.1 inferInstance x _ isClosed_closure outside
  refine ⟨f,1,fun equal => ?_,fun y inside => one (subset_closure inside)⟩
  have value : f x = 0 := zero rfl
  simp [equal] at value
abbrev RealsDetectTychonoffNondensity := p084_l33_real
theorem p084_l33_discrete (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] :
    ¬ DetectsNondensity (@ConnectedSpace.{0}) Y := by
  intro detects
  obtain ⟨f,g,different,agree⟩ := detects ℝ inferInstance {0}
    (by intro dense; have := dense 1; rw [isClosed_singleton.closure_eq] at this; norm_num at this)
  apply different
  ext x
  exact (isPreconnected_univ.constant f.continuous.continuousOn (mem_univ x) (mem_univ 0)).trans
    ((agree rfl).trans (isPreconnected_univ.constant g.continuous.continuousOn (mem_univ 0) (mem_univ x)))
abbrev DiscreteTargetsMissConnectedNondensity := p084_l33_discrete
theorem problem_4_3_201_a : Nontrivial Bool ∧ ¬ DetectsNondensity (@T35Space.{0}) Bool := by
  refine ⟨inferInstance,fun detects => ?_⟩
  obtain ⟨f,g,different,agree⟩ := detects ℝ inferInstance {0}
    (by intro dense; have := dense 1; rw [isClosed_singleton.closure_eq] at this; norm_num at this)
  apply different
  ext x
  exact (isPreconnected_univ.constant f.continuous.continuousOn (mem_univ x) (mem_univ 0)).trans
    ((agree rfl).trans (isPreconnected_univ.constant g.continuous.continuousOn (mem_univ 0) (mem_univ x)))
abbrev BooleanTargetFailsTychonoffTest := problem_4_3_201_a
theorem problem_4_3_201_b (Y : Type*) [TopologicalSpace Y] :
    ¬ DetectsNondensity (@DiscreteTopology.{0}) Y ↔ Subsingleton Y := by
  classical
  constructor
  · intro fails
    by_contra! nontrivial
    obtain ⟨a,b,different⟩ := exists_pair_ne Y
    apply fails
    intro X topology discrete S missing
    obtain ⟨x,outside⟩ := not_forall.mp missing
    have absent : x ∉ S := fun member => outside (subset_closure member)
    refine ⟨ContinuousMap.const X a,⟨fun y => if y ∈ S then a else b,continuous_of_discreteTopology⟩,
      fun equal => ?_,fun y member => by simp [member]⟩
    exact different (by simpa [absent] using DFunLike.congr_fun equal x)
  · intro small detects
    obtain ⟨f,g,different,_⟩ := detects Unit inferInstance ∅ (by simp [Dense])
    exact different (Subsingleton.elim _ _)
abbrev SubsingletonExactlyFailsDiscreteTest := problem_4_3_201_b

end Wilansky.TopologyForAnalysis.Chapter04
