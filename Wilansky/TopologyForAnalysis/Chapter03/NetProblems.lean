import Wilansky.TopologyForAnalysis.Chapter03.Nets

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
universe u v
variable {X : Type u} {D : Type v} [Preorder D] [IsDirectedOrder D] [Nonempty D]

def PreservesNetLimits (first second : TopologicalSpace X) :=
  ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X) (x : X),
    Tendsto u atTop (@nhds X first x) → Tendsto u atTop (@nhds X second x)

theorem problem_3_4_1_a (first second : TopologicalSpace X) :
    first ≤ second ↔ PreservesNetLimits first second := by
  refine ⟨fun finer _ _ _ _ _ _ limit => limit.mono_right (nhds_mono finer),fun preserves => ?_⟩
  apply (theorem_3_2_2_a first second).2
  intro F proper x limit
  let base := p052_l50 F
  obtain ⟨inhabited,directed⟩ := example_3_4_6_a base
  have recovers := (example_3_4_6_b base).trans (originalBase F)
  rw [← recovers] at limit ⊢
  exact preserves _ CanonicalNet x limit
abbrev RefinementByNetLimits := @problem_3_4_1_a

theorem problem_3_4_1_b (first second : TopologicalSpace X) : first = second ↔
    PreservesNetLimits first second ∧ PreservesNetLimits second first := by
  rw [← problem_3_4_1_a,← problem_3_4_1_a,le_antisymm_iff]
abbrev EqualityByNetLimits := @problem_3_4_1_b

theorem problem_3_4_2 [TopologicalSpace X] {S : Set X} (u : Net D S) (x : S) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun i => (u i : X)) atTop (𝓝 (x : X)) :=
  tendsto_subtype_rng
abbrev NetSubspaceCriterion := @problem_3_4_2

theorem problem_3_4_101 :
    map (fun n : ℕ => (n : ℝ)+1) atTop = map (fun n : ℕ => ((n/2 : ℕ) : ℝ)+1) atTop := by
  ext U
  rw [mem_map,mem_map,mem_atTop_sets,mem_atTop_sets]
  constructor
  · rintro ⟨n,tail⟩
    exact ⟨2*n,fun m late => tail (m/2) (by omega)⟩
  · rintro ⟨n,tail⟩
    refine ⟨n,fun m late => ?_⟩
    simpa [mem_preimage] using tail (2*m) (by omega)
abbrev DuplicatedTermsSameFilter := problem_3_4_101

theorem problem_3_4_102 {B : Set (Set X)} (base : IsFilterBase B) {S : Set X} (member : S ∈ B) :
    ∀ᶠ i : CanonicalIndex B in atTop, CanonicalNet i ∈ S := by
  change S ∈ map (CanonicalNet (B := B)) atTop
  rw [example_3_4_6_b base]
  exact ⟨S,member,Subset.rfl⟩
abbrev CanonicalNetEventuallyInside := @problem_3_4_102

theorem problem_3_4_103 (F : Filter X) [F.NeBot] :
    map (CanonicalNet (B := F.sets)) atTop = F :=
  (example_3_4_6_b (p052_l50 F)).trans (originalBase F)
abbrev CanonicalNetRecoversFilter := @problem_3_4_103

theorem problem_3_4_104_a (F : Filter X) [F.NeBot] {u : F.setsᵒᵈ → X}
    (chosen : Associated (p052_l50 F) u) : map u atTop ≤ F :=
  (associatedLe _ chosen).trans (originalBase F).le
abbrev SelectedNetRefinesFilter := @problem_3_4_104_a

abbrev TrivialIndex (X : Type*) := (⊤ : Filter X).setsᵒᵈ

theorem trivialSelection (x : X) (i : TrivialIndex X) : x ∈ i.val :=
  mem_top_iff_forall.1 i.property x

theorem p061_l29 : ∃ u v : TrivialIndex Bool → Bool, u ≠ v ∧
    Associated (p052_l50 ⊤) u ∧ Associated (p052_l50 ⊤) v := by
  refine ⟨fun _ => false,fun _ => true,?_,trivialSelection _,trivialSelection _⟩
  intro equal
  exact Bool.noConfusion (congrFun equal ⟨univ,univ_mem⟩)
abbrev AssociatedSelectionsNotUnique := p061_l29

theorem p061_l43_counterexample : ∃ B : Set (Set ℕ), IsFilterBase B ∧
    ∃ U ∈ B, ∃ V ∈ B, U ∩ V ∉ B := by
  let U : Set ℕ := {0,1,2}
  let V : Set ℕ := {0,1,3}
  let B : Set (Set ℕ) := {{0},U,V}
  have common (W : Set ℕ) (member : W ∈ B) : 0 ∈ W := by
    rcases member with rfl | rfl | rfl <;> simp [U,V]
  refine ⟨B,⟨⟨_,Or.inl rfl⟩,fun W h => ⟨0,common W h⟩,fun W h Z k =>
    ⟨{0},Or.inl rfl,singleton_subset_iff.2 ⟨common W h,common Z k⟩⟩⟩,
    U,Or.inr (Or.inl rfl),V,Or.inr (Or.inr rfl),?_⟩
  rintro (small | left | right)
  · have h : 1 ∈ ({0} : Set ℕ) := (show U ∩ V = {0} from small) ▸ (by simp [U,V] : 1 ∈ U ∩ V)
    simp at h
  · have h : 2 ∈ U ∩ V := (show U ∩ V = U from left).symm ▸ (by simp [U] : 2 ∈ U)
    simp [U,V] at h
  · have h : 3 ∈ U ∩ V := (show U ∩ V = V from right).symm ▸ (by simp [V] : 3 ∈ V)
    simp [U,V] at h
abbrev BaseIntersectionNeedNotBeMember := p061_l43_counterexample

theorem p061_l66 : ¬ Countable (CanonicalIndex ({univ} : Set (Set ℝ))) := by
  intro small
  let encode := fun r : ℝ => (⟨r,univ,rfl,trivial⟩ : CanonicalIndex ({univ} : Set (Set ℝ)))
  have injective : Function.Injective encode := by
    intro r s same
    exact congrArg CanonicalNet same
  exact not_countable_univ (α := ℝ) (countable_univ_iff.2 injective.countable)
abbrev CanonicalIndexNeedNotBeSequential := p061_l66

theorem problem_3_4_104_b :
    ∃ u : TrivialIndex Bool → Bool, Associated (p052_l50 ⊤) u ∧ map u atTop ≠ ⊤ := by
  letI : IsDirectedOrder (TrivialIndex Bool) := example_3_3_5 (p052_l50 ⊤)
  letI : Nonempty (TrivialIndex Bool) := ⟨⟨univ,univ_mem⟩⟩
  refine ⟨fun _ => true,trivialSelection _,?_⟩
  rw [Filter.map_const]
  intro equal
  have member : ({true} : Set Bool) ∈ (⊤ : Filter Bool) := by
    rw [← equal]
    exact singleton_mem_pure
  exact Bool.noConfusion (show false = true from mem_top_iff_forall.1 member false)
abbrev SelectedNetStrictRefinement := problem_3_4_104_b

theorem problem_3_4_105 :
    ∃ u : TrivialIndex Bool → Bool, Associated (p052_l50 ⊤) u ∧
      Tendsto u atTop (@nhds Bool ⊥ true) ∧ ¬ ∃ x, (⊤ : Filter Bool) ≤ @nhds Bool ⊥ x := by
  letI : TopologicalSpace Bool := ⊥
  refine ⟨fun _ => true,trivialSelection _,tendsto_const_nhds,?_⟩
  rintro ⟨x,limit⟩
  rw [example_3_2_2_a,le_pure_iff,mem_top_iff_forall] at limit
  cases x
  · simpa using limit true
  · simpa using limit false
abbrev SelectionConvergesBaseDoesNot := problem_3_4_105

def EveryNetConverges [TopologicalSpace X] (x : X) :=
  ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X), Tendsto u atTop (𝓝 x)

theorem problem_3_4_106 [TopologicalSpace X] {x : X} (all : EveryNetConverges x) :
    𝓝 x = ⊤ ∧ ∃ u : TrivialIndex X → X, ∀ i, u i ∈ i.val := by
  letI : Nonempty X := ⟨x⟩
  letI : IsDirectedOrder (TrivialIndex X) := example_3_3_5 (p052_l50 ⊤)
  letI : Nonempty (TrivialIndex X) := ⟨⟨univ,univ_mem⟩⟩
  refine ⟨top_unique ?_,fun _ => x,trivialSelection x⟩
  intro N near
  apply mem_top_iff_forall.2
  intro y
  exact ((all (TrivialIndex X) (fun _ => y)).eventually (eventually_mem_set.mpr near)).exists.choose_spec
abbrev IndiscreteSelectionTest := @problem_3_4_106

theorem problem_3_4_107 [TopologicalSpace X] {x : X} (all : EveryNetConverges x) : 𝓝 x = ⊤ := by
  apply top_unique
  intro N near
  apply mem_top_iff_forall.2
  intro y
  by_cases equal : y = x
  · exact equal.symm ▸ mem_of_mem_nhds near
  let B : Set (Set X) := {{y}}
  have base : IsFilterBase B := singleBase (singleton_nonempty y)
  letI : IsDirectedOrder Bᵒᵈ := example_3_3_5 base
  letI : Nonempty Bᵒᵈ := base.inhabited.to_subtype
  have selected : Associated base (fun _ => y) := by
    intro i
    rw [show i.val = {y} from i.property]
    exact rfl
  obtain ⟨_,inside⟩ := ((all Bᵒᵈ (fun _ => y)).eventually (eventually_mem_set.mpr near)).exists
  exact inside
abbrev PointBaseSelectionTest := @problem_3_4_107

theorem problem_3_4_108 [TopologicalSpace X] (x : X) :
    (fun N : Set X => N ∩ {x}) '' (𝓝 x).sets = {{x}} ∧
      ∀ u : ({{x}} : Set (Set X))ᵒᵈ → X, (∀ i, u i ∈ i.val) → ∀ i, u i = x := by
  constructor
  · ext A
    constructor
    · rintro ⟨N,near,rfl⟩
      exact inter_eq_right.mpr (singleton_subset_iff.2 (mem_of_mem_nhds near))
    · rintro rfl
      exact ⟨univ,univ_mem,univ_inter _⟩
  · intro u chosen i
    have inside := chosen i
    rw [show i.val = {x} from i.property] at inside
    exact inside
abbrev SingletonTraceConstantNet := @problem_3_4_108

def p062_l27 (u : Net D ℝ) (a : ℝ) := ∀ ε > 0,
  (∀ᶠ i in atTop, a-ε < u i) ∧ ∃ᶠ i in atTop, u i < a+ε
abbrev NetLiminf := @p062_l27
def p062_l30 (u : Net D ℝ) (a : ℝ) := ∀ ε > 0,
  (∃ᶠ i in atTop, a-ε < u i) ∧ ∀ᶠ i in atTop, u i < a+ε
abbrev NetLimsup := @p062_l30

theorem problem_3_4_109_a {u : Net D ℝ} {a b : ℝ} (first : NetLiminf u a)
    (second : NetLiminf u b) : a = b := by
  have bound {s t : ℝ} (left : NetLiminf u s) (right : NetLiminf u t) : s ≤ t := by
    by_contra! larger
    have positive : 0 < (s-t)/2 := by linarith
    obtain ⟨i,below,above⟩ := ((right _ positive).2.and_eventually (left _ positive).1).exists
    linarith
  exact le_antisymm (bound first second) (bound second first)
abbrev NetLiminfUnique := @problem_3_4_109_a

theorem problem_3_4_109_c (u : Net D ℝ) (a : ℝ) :
    NetLimsup u a ↔ NetLiminf (fun i => -u i) (-a) := by
  constructor <;> intro limit ε positive
  · exact ⟨(limit ε positive).2.mono (fun _ h => by linarith),
      (limit ε positive).1.mono (fun _ h => by linarith)⟩
  · exact ⟨(limit ε positive).2.mono (fun _ h => by linarith),
      (limit ε positive).1.mono (fun _ h => by linarith)⟩
abbrev NegationExchangesExtremalLimits := @problem_3_4_109_c

theorem problem_3_4_109_b {u : Net D ℝ} {a b : ℝ} (first : NetLimsup u a)
    (second : NetLimsup u b) : a = b :=
  neg_injective (problem_3_4_109_a ((problem_3_4_109_c _ _).1 first)
    ((problem_3_4_109_c _ _).1 second))
abbrev NetLimsupUnique := @problem_3_4_109_b

theorem problem_3_4_201 [TopologicalSpace X] (u : Net D X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ ∀ f : D → D, IsCofinal (range f) → x ∈ closure (range (u ∘ f)) := by
  constructor
  · intro limit f cofinal
    apply mem_closure_iff_nhds.2
    intro N near
    obtain ⟨i,tail⟩ := tendsto_atTop'.1 limit N near
    obtain ⟨_,⟨j,rfl⟩,late⟩ := cofinal i
    exact ⟨_,tail _ late,j,rfl⟩
  · intro adheres N near
    change ∀ᶠ i in atTop, u i ∈ N
    by_contra misses
    have often : ∃ᶠ i in atTop, u i ∉ N := not_eventually.mp misses
    choose f later outside using frequently_atTop.1 often
    obtain ⟨_,inside,j,rfl⟩ := mem_closure_iff_nhds.1
      (adheres f fun i => ⟨_,mem_range_self i,later i⟩) N near
    exact outside j inside
abbrev CofinalImagesDetectLimits := @problem_3_4_201

theorem problem_3_4_204 {I : Type*} [LinearOrder I] [Uncountable I]
    (segments : ∀ i : I, (Iio i).Countable) {u : I → ℝ} (positive : ∀ i, 0 < u i) :
    ¬ Tendsto u atTop (𝓝 0) := by
  intro limit
  choose start tail using fun n => eventually_atTop.1 (limit.eventually (gt_mem_nhds (reciprocalPositive n)))
  apply not_countable_univ (α := I)
  apply (countable_iUnion fun n => segments (start n)).mono
  intro i _
  obtain ⟨n,small⟩ := smallReciprocal (positive i)
  exact mem_iUnion.mpr ⟨n,lt_of_not_ge fun late => small.not_ge (tail n i late).le⟩
abbrev UncountableOrderNoPositiveNullNet := @problem_3_4_204

end Wilansky.TopologyForAnalysis.Chapter03
