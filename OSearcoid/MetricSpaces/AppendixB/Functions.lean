import OSearcoid.MetricSpaces.AppendixB.Sets
import OSearcoid.MetricSpaces.AppendixB.Families

noncomputable section
namespace OSearcoid.MetricSpaces.AppendixB

open Function Set
variable {X Y Z W : Type*}

def definition_b_12_1 (graph : RelationGraph X Y) : Prop :=
  ∀ x ∈ RelationDomain graph, ∃! y, (x, y) ∈ graph
abbrev FunctionalGraph {X Y : Type*} := @definition_b_12_1 X Y

def notation_b_12_2 {graph : RelationGraph X Y} (single : FunctionalGraph graph)
    (x : RelationDomain graph) : Y := Classical.choose (single x x.property).exists
abbrev ValueOnGraphDomain {X Y : Type*} {graph : RelationGraph X Y} :=
  @notation_b_12_2 X Y graph

theorem p278_l34 :
    (∃ graph : RelationGraph ℕ ℕ, FunctionalGraph graph ∧
      RelationDomain graph = RelationRange graph) ∧
    (∃ graph : RelationGraph ℕ ℕ, FunctionalGraph graph ∧
      (RelationDomain graph ∩ RelationRange graph).Nonempty ∧
      RelationDomain graph ≠ RelationRange graph) ∧
    (∃ graph : RelationGraph ℕ ℕ, FunctionalGraph graph ∧
      (RelationDomain graph).Nonempty ∧ Disjoint (RelationDomain graph) (RelationRange graph)) := by
  let graph (D : Set ℕ) (value : ℕ) : RelationGraph ℕ ℕ :=
    {p | p.1 ∈ D ∧ p.2 = value}
  have single (D : Set ℕ) (value : ℕ) : FunctionalGraph (graph D value) :=
    fun _ ⟨_, member, _⟩ => ⟨value, ⟨member, rfl⟩, fun _ pair => pair.2⟩
  refine ⟨⟨graph {0} 0, single _ _, ?_⟩, ⟨graph univ 0, single _ _,
    ⟨0, ⟨0, trivial, rfl⟩, ⟨0, trivial, rfl⟩⟩, ?_⟩,
    ⟨graph {0} 1, single _ _, ⟨0, 1, mem_singleton _, rfl⟩, ?_⟩⟩
  · ext; simp [RelationDomain, RelationRange, definition_b_5_2_domain,
      definition_b_5_2_range, graph]
  · intro equal
    have one : 1 ∈ RelationDomain (graph univ 0) := ⟨0, trivial, rfl⟩
    rw [equal] at one
    obtain ⟨_, _, impossible⟩ := one
    exact one_ne_zero impossible
  · apply Set.disjoint_left.mpr
    rintro x ⟨_, member, _⟩ ⟨_, _, equal⟩
    exact zero_ne_one ((mem_singleton_iff.mp member).symm.trans equal)
abbrev DomainAndRangeMayVaryWithTheGraph := p278_l34

def definition_b_12_3 (S : Set (X → Y)) (x : X) (f : S) : Y := f.val x
abbrev PointEvaluationOnFamily {X Y : Type*} := @definition_b_12_3 X Y

theorem p279_l22 (S : Set (X → Y)) (x : X) (f : S) :
    PointEvaluationOnFamily S x f = f.val x := rfl
abbrev EvaluateFamilyMember := @p279_l22

def definition_b_13_1 {A B : Set X} (f : A → Y) (g : B → Y) : Prop :=
  ∃ included : A ⊆ B, ∀ x : A, f x = g ⟨x, included x.property⟩
abbrev RestrictionAndExtension := @definition_b_13_1

def definition_b_13_2 {D : Set Y} (f : X → Y) (g : D → Z)
    (compatible : range f ⊆ D) (x : X) := g ⟨f x, compatible (mem_range_self x)⟩
abbrev ComposeOnSmallerDomain := @definition_b_13_2

theorem p279_l33 : ∃ f g : Bool → Bool, f ∘ g ≠ g ∘ f :=
  ⟨fun _ => false, fun _ => true, fun equal => Bool.false_ne_true (congrFun equal false)⟩
abbrev CompositionNeedNotCommute := p279_l33

theorem p279_l35 (f : X → Y) (g : Y → Z) (h : Z → W) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl
abbrev CompositionAssociates := @p279_l35

theorem p280_l03 (f : X → X) (n : ℕ) :
    f^[0] = id ∧ f^[2] = f ∘ f ∧ f^[n + 1] = f^[n] ∘ f := ⟨rfl, rfl, rfl⟩
abbrev IterationIncludesIdentity := @p280_l03

theorem p280_l07 (X Y : Type*) : Nonempty (X → X) ∧ ∃! _f : Empty → Y, True :=
  ⟨⟨id⟩, Empty.elim, trivial, fun _ _ => funext fun x => x.elim⟩
abbrev EverySetAdmitsAMapAndEmptyDomainsGiveUniqueMaps := p280_l07

theorem p280_l09 : ∃ add multiply : ℝ × ℝ → ℝ, ∀ a b,
    add (a, b) = a + b ∧ multiply (a, b) = a * b :=
  ⟨uncurry (· + ·), uncurry (· * ·), fun _ _ => ⟨rfl, rfl⟩⟩
abbrev RealOperationsOnPairs := p280_l09

section
variable {n : ℕ+} {E : Fin n.val → Type*} (sets : ∀ i, Set (E i))

def definition_b_13_3 (i : Fin n.val) (point : TupleProduct sets) : sets i :=
  ⟨point.val i, point.property i (mem_univ _)⟩
abbrev NaturalProjection := @definition_b_13_3

theorem p280_l18 (i : Fin n.val) (inhabited : (TupleProduct sets).Nonempty) :
    Surjective (definition_b_13_3 sets i) := by
  intro y
  have member : y.val ∈ (fun x : ∀ j, E j => x i) '' TupleProduct sets := by
    rw [TupleProduct, definition_b_9_1, eval_image_univ_pi inhabited]
    exact y.property
  obtain ⟨x, inside, value⟩ := member
  exact ⟨⟨x, inside⟩, Subtype.ext value⟩
abbrev ProjectionOfInhabitedProductIsOnto := @p280_l18

theorem p280_l19 (i j : Fin n.val) (target : (sets i).Nonempty) (empty : sets j = ∅) :
    TupleProduct sets = ∅ ∧ range (definition_b_13_3 sets i) = ∅ ∧
      ¬Surjective (definition_b_13_3 sets i) := by
  have absent (point : TupleProduct sets) : False := by
    have impossible := point.property j (mem_univ _)
    rw [empty] at impossible
    exact impossible
  refine ⟨(p276_l15 sets).mpr ⟨j, empty⟩, eq_empty_of_forall_notMem
    (fun _ ⟨point, _⟩ => absent point), fun onto => ?_⟩
  obtain ⟨value, member⟩ := target
  exact absent (onto ⟨value, member⟩).choose
abbrev ProjectionFailsWithAnEmptyOtherFactor := @p280_l19
end

variable (f : X → Y)

theorem p280_l23 {graph : RelationGraph X Y} (single : FunctionalGraph graph) :
    graph = range (fun x : RelationDomain graph => (x.val, ValueOnGraphDomain single x)) := by
  ext ⟨x, y⟩
  constructor
  · intro pair
    let input : RelationDomain graph := ⟨x, y, pair⟩
    exact ⟨input, Prod.ext rfl ((single x input.property).unique
      (Classical.choose_spec (single x input.property).exists) pair)⟩
  · rintro ⟨input, equal⟩
    rw [← equal]
    exact Classical.choose_spec (single _ input.property).exists
abbrev GraphRecoveredByEvaluation := @p280_l23

theorem p280_l29 (B : Set Y) : range f ⊆ B ↔ ∃ g : X → B, ∀ x, (g x).val = f x := by
  constructor
  · exact fun included => ⟨fun x => ⟨f x, included (mem_range_self _)⟩, fun _ => rfl⟩
  · rintro ⟨g, agrees⟩ _ ⟨x, rfl⟩
    rw [← agrees x]; exact (g x).property
abbrev CodomainMayContainTheRange := @p280_l29

theorem definition_b_14_1 : (Injective f ↔ ∀ ⦃x y⦄, f x = f y → x = y) ∧
    (Surjective f ↔ range f = univ) ∧ (Bijective f ↔ Injective f ∧ Surjective f) :=
  ⟨Iff.rfl, range_eq_univ.symm, Iff.rfl⟩
abbrev InjectionSurjectionAndBijection := @definition_b_14_1

def definition_b_14_2 (injective : Injective f) : range f ≃ X :=
  (Equiv.ofInjective f injective).symm
abbrev InverseOnRange {X Y : Type*} := @definition_b_14_2 X Y

theorem p281_l13 (injective : Injective f) :
    Bijective (InverseOnRange f injective) ∧
    (∀ x, ((InverseOnRange f injective).symm x).val = f x) ∧
    (∀ x, InverseOnRange f injective ⟨f x, mem_range_self x⟩ = x) ∧
    (∀ y, f (InverseOnRange f injective y) = y.val) :=
  ⟨(InverseOnRange f injective).bijective, fun _ => rfl,
    Equiv.ofInjective_symm_apply injective, Equiv.apply_ofInjective_symm injective⟩
abbrev RangeInverseIsBijectiveAndCancels := @p281_l13

theorem definition_b_14_3 (A : Set X) (B : Set Y) (x : X) (y : Y) :
    (y ∈ f '' A ↔ ∃ a ∈ A, f a = y) ∧ (x ∈ f ⁻¹' B ↔ f x ∈ B) := ⟨Iff.rfl, Iff.rfl⟩
abbrev DirectAndInverseImageMembership := @definition_b_14_3

theorem theorem_b_14_4_i (A : Set X) :
    A ⊆ f ⁻¹' (f '' A) ∧ (Injective f → f ⁻¹' (f '' A) = A) :=
  ⟨subset_preimage_image f A, preimage_image_eq A⟩
abbrev PreimageOfImageContainsInput := @theorem_b_14_4_i

theorem theorem_b_14_4_ii (B : Set Y) :
    f '' (f ⁻¹' B) ⊆ B ∧ (Surjective f → f '' (f ⁻¹' B) = B) :=
  ⟨image_preimage_subset f B, image_preimage_eq B⟩
abbrev ImageOfPreimageContainedInTarget := @theorem_b_14_4_ii

theorem theorem_b_14_4_iii (family : Set (Set Y)) :
    f ⁻¹' ⋃₀ family = ⋃₀ (preimage f '' family) := by rw [preimage_sUnion, sUnion_image]
abbrev PreimagesPreserveUnions := @theorem_b_14_4_iii

theorem theorem_b_14_4_iv (family : Set (Set Y)) (_defined : family.Nonempty) :
    f ⁻¹' ⋂₀ family = ⋂₀ (preimage f '' family) := by rw [preimage_sInter, sInter_image]
abbrev PreimagesPreserveIntersections := @theorem_b_14_4_iv

theorem theorem_b_14_4_v (family : Set (Set X)) :
    f '' ⋃₀ family = ⋃₀ (image f '' family) := image_sUnion
abbrev ImagesPreserveUnions := @theorem_b_14_4_v

theorem theorem_b_14_4_vi (family : Set (Set X)) (defined : family.Nonempty) :
    f '' ⋂₀ family ⊆ ⋂₀ (image f '' family) ∧
    (Injective f → f '' ⋂₀ family = ⋂₀ (image f '' family)) := by
  rw [sInter_image]
  have forward := image_sInter_subset family f
  refine ⟨forward, fun injective => Subset.antisymm forward ?_⟩
  obtain ⟨first, belongs⟩ := defined
  intro y all
  obtain ⟨x, _, rfl⟩ := mem_iInter₂.mp all first belongs
  refine ⟨x, mem_sInter.mpr fun U member => ?_, rfl⟩
  obtain ⟨other, inside, same⟩ := mem_iInter₂.mp all U member
  exact injective same ▸ inside
abbrev ImagesOfIntersectionsAndInjectiveEquality := @theorem_b_14_4_vi

theorem p281_l50 (injective : Injective f) (B : Set Y) :
    InverseOnRange f injective '' {y : range f | y.val ∈ B} = f ⁻¹' B := by
  ext x
  constructor
  · rintro ⟨y, member, rfl⟩
    rw [mem_preimage, (p281_l13 f injective).2.2.2 y]
    exact member
  · exact fun member => ⟨⟨f x, mem_range_self x⟩, member, (p281_l13 f injective).2.2.1 x⟩
abbrev InverseImageAgreesWithRangeInverse := @p281_l50

theorem p282_l11 : ∃ f : Bool → Bool, ∃ A B : Set Bool,
    A ⊂ f ⁻¹' (f '' A) ∧ f '' (f ⁻¹' B) ⊂ B ∧
    f '' (A ∩ B) ⊂ (f '' A) ∩ (f '' B) := by
  refine ⟨fun _ => false, {false}, {true}, ?_, ?_, ?_⟩
  · exact ⟨subset_preimage_image _ _, fun reverse => by
      have := reverse (show true ∈ (fun _ : Bool => false) ⁻¹' ((fun _ => false) '' {false})
        from ⟨false, by simp, rfl⟩)
      simp at this⟩
  · refine ⟨image_preimage_subset _ _, fun reverse => ?_⟩
    obtain ⟨_, _, impossible⟩ := reverse (mem_singleton true)
    exact Bool.false_ne_true impossible
  · constructor
    · rintro _ ⟨x, inside, rfl⟩
      exact ⟨⟨x, inside.1, rfl⟩, ⟨x, inside.2, rfl⟩⟩
    · intro reverse
      obtain ⟨x, inside, _⟩ := reverse (a := false)
        ⟨⟨false, mem_singleton _, rfl⟩, ⟨true, mem_singleton _, rfl⟩⟩
      exact Bool.false_ne_true ((mem_singleton_iff.mp inside.1).symm.trans
        (mem_singleton_iff.mp inside.2))
abbrev ThreeStrictImageInclusions := p282_l11

theorem definition_b_14_5 [LinearOrder Y] {A : Set X} {z : X} (member : z ∈ A) :
    (IsLUB (f '' A) (f z) ↔ ∀ x ∈ A, f x ≤ f z) ∧
    (IsGLB (f '' A) (f z) ↔ ∀ x ∈ A, f z ≤ f x) := by
  constructor
  · refine ⟨fun sharp x inside => sharp.1 (mem_image_of_mem _ inside), fun bound => ?_⟩
    apply IsGreatest.isLUB
    exact ⟨mem_image_of_mem _ member, fun _ ⟨x, inside, equal⟩ => equal ▸ bound x inside⟩
  · refine ⟨fun sharp x inside => sharp.1 (mem_image_of_mem _ inside), fun bound => ?_⟩
    apply IsLeast.isGLB
    exact ⟨mem_image_of_mem _ member, fun _ ⟨x, inside, equal⟩ => equal ▸ bound x inside⟩
abbrev AttainmentAtSpecifiedArgument := @definition_b_14_5

end OSearcoid.MetricSpaces.AppendixB
