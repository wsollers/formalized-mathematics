import Tao.Analysis1.Chapter03.Functions

/-! §3.3. Cancellation, inversion and gluing. -/

namespace Tao.Analysis1.Chapter03

open Function
variable {X Y Z : Type*} {f f' : X → Y} {g g' : Y → Z}

theorem exercise_3_3_1 (u v w : X → Y) :
    (∀ x, u x = u x) ∧ ((∀ x, u x = v x) → ∀ x, v x = u x) ∧
    ((∀ x, u x = v x) → (∀ x, v x = w x) → ∀ x, u x = w x) :=
  ⟨fun _ => rfl, fun h x => (h x).symm, fun h k x => (h x).trans (k x)⟩

abbrev PointwiseEquivalence := @exercise_3_3_1

theorem exercise_3_3_1_substitution (h : f = f') (k : g = g') : g ∘ f = g' ∘ f' := by
  rw [h, k]

abbrev ComposeEqualMaps := @exercise_3_3_1_substitution

theorem exercise_3_3_2 :
    (Injective f → Injective g → Injective (g ∘ f)) ∧
    (Surjective f → Surjective g → Surjective (g ∘ f)) :=
  ⟨fun h k => k.comp h, fun h k => k.comp h⟩

abbrev CompositionPreservesBothProperties := @exercise_3_3_2

theorem exercise_3_3_3 (e : Empty → X) :
    Injective e ∧ (Surjective e ↔ IsEmpty X) ∧ (Bijective e ↔ IsEmpty X) := by
  have hi : Injective e := fun a => nomatch a
  have hs : Surjective e ↔ IsEmpty X :=
    ⟨fun h => ⟨fun x => (h x).elim fun a _ => nomatch a⟩, fun h x => (h.false x).elim⟩
  exact ⟨hi, hs, ⟨fun h => hs.mp h.2, fun h => ⟨hi, hs.mpr h⟩⟩⟩

abbrev EmptyMapClassification := @exercise_3_3_3

theorem exercise_3_3_4_left (h : g ∘ f = g ∘ f') (k : Injective g) : f = f' :=
  funext fun x => k (congrFun h x)

abbrev CancelInjection := @exercise_3_3_4_left

theorem exercise_3_3_4_left_counterexample :
    ∃ (u v : Unit → Bool) (w : Bool → Unit),
      ¬Injective w ∧ w ∘ u = w ∘ v ∧ u ≠ v :=
  ⟨fun _ => false, fun _ => true, fun _ => (),
   fun h => (by decide : false ≠ true) (h rfl), rfl,
   fun h => (by decide : false ≠ true) (congrFun h ())⟩

abbrev ConstantOuterMapLosesInputs := exercise_3_3_4_left_counterexample

theorem exercise_3_3_4_right (h : g ∘ f = g' ∘ f) (k : Surjective f) : g = g' := by
  funext y
  obtain ⟨x, rfl⟩ := k y
  exact congrFun h x

abbrev CancelSurjection := @exercise_3_3_4_right

theorem exercise_3_3_4_right_counterexample :
    ∃ (u : Unit → Bool) (v w : Bool → Bool),
      ¬Surjective u ∧ v ∘ u = w ∘ u ∧ v ≠ w :=
  ⟨fun _ => false, id, fun _ => false,
    fun h => (h true).elim fun _ e => (by decide : false ≠ true) e, rfl,
    fun h => (by decide : true ≠ false) (congrFun h true)⟩

abbrev UnvisitedInputBreaksCancellation := exercise_3_3_4_right_counterexample

theorem exercise_3_3_5 : (Injective (g ∘ f) → Injective f) ∧
    (Surjective (g ∘ f) → Surjective g) :=
  ⟨fun h => h.of_comp, fun h => h.of_comp⟩

abbrev NecessaryFactorProperties := @exercise_3_3_5

theorem exercise_3_3_5_counterexamples :
    ∃ (u : Unit → Bool) (v : Bool → Unit),
      Bijective (v ∘ u) ∧ ¬Injective v ∧ ¬Surjective u :=
  ⟨fun _ => false, fun _ => (), ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, rfl⟩⟩,
    fun h => (by decide : false ≠ true) (h rfl),
    fun h => (h true).elim fun _ e => (by decide : false ≠ true) e⟩

abbrev NeitherOppositeFactorIsForced := exercise_3_3_5_counterexamples

theorem remark_3_3_19 (u : X → Y) :
    (Injective u ↔ Injective (fun v : Unit → X => u ∘ v)) ∧
    (Surjective u ↔ Injective (fun v : Y → Prop => v ∘ u)) := by
  constructor
  · refine ⟨fun h _ _ e => exercise_3_3_4_left e h, fun h x y e => ?_⟩
    have k : u ∘ (fun _ : Unit => x) = u ∘ (fun _ => y) := funext fun _ => e
    exact congrFun (h k) ()
  · refine ⟨fun h _ _ e => exercise_3_3_4_right e h, fun h y => ?_⟩
    have k : (fun z => z ∈ Set.range u) ∘ u = (fun _ => True) ∘ u :=
      funext fun x => propext ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
    exact (congrFun (h k) y).mpr trivial

abbrev DualCancellationCriteria := @remark_3_3_19

theorem exercise_3_3_6 (h : Bijective f) :
    LeftInverse (p072_l25 h) f ∧ RightInverse (p072_l25 h) f := by
  have k : RightInverse (p072_l25 h) f :=
    fun y => (definition_3_3_1_spec (P := fun y x => f x = y)
      ((remark_3_3_23 f).mp h) y _).mp rfl
  exact ⟨fun x => h.1 (k (f x)), k⟩

abbrev InverseCancellation := @exercise_3_3_6

theorem exercise_3_3_6_involutive (h : Bijective f) :
    ∃ k : Bijective (p072_l25 h), p072_l25 k = f := by
  obtain ⟨left, right⟩ := exercise_3_3_6 h
  have k : Bijective (p072_l25 h) := ⟨right.injective, left.surjective⟩
  exact ⟨k, funext fun x => k.1 (((exercise_3_3_6 k).2 x).trans (left x).symm)⟩

abbrev DoubleInverse := @exercise_3_3_6_involutive

theorem exercise_3_3_7 (h : Bijective f) (k : Bijective g) :
    ∃ b : Bijective (g ∘ f), p072_l25 b = p072_l25 h ∘ p072_l25 k := by
  have b := k.comp h
  refine ⟨b, funext fun z => b.1 ?_⟩
  exact ((exercise_3_3_6 b).2 z).trans
    (((congrArg g ((exercise_3_3_6 h).2 (p072_l25 k z))).trans ((exercise_3_3_6 k).2 z)).symm)

abbrev ReverseInverseOrder := @exercise_3_3_7

abbrev exercise_3_3_8 {A B : Set X} (h : A ⊆ B) := Set.inclusion h

abbrev Inclusion := @exercise_3_3_8

theorem exercise_3_3_8_a {A B C : Set X} (h : A ⊆ B) (k : B ⊆ C) :
    Set.inclusion k ∘ Set.inclusion h = Set.inclusion (h.trans k) := rfl

abbrev InclusionTransitive := @exercise_3_3_8_a

theorem exercise_3_3_8_b (A : Set X) (u : X → Y) :
    Set.inclusion (Set.Subset.refl A) = id ∧ u = u ∘ id ∧ u = id ∘ u := ⟨rfl, rfl, rfl⟩

abbrev IdentityOnBothSides := @exercise_3_3_8_b

theorem exercise_3_3_8_c (h : Bijective f) :
    f ∘ p072_l25 h = id ∧ p072_l25 h ∘ f = id :=
  ⟨funext (exercise_3_3_6 h).2, funext (exercise_3_3_6 h).1⟩

abbrev InverseCompositesAreIdentities := @exercise_3_3_8_c

theorem exercise_3_3_8_d {A B : Set X} (d : Disjoint A B) (u : A → Z) (v : B → Z) :
    ∃! w : ↥(A ∪ B) → Z, w ∘ Set.inclusion (Set.subset_union_left : A ⊆ A ∪ B) = u ∧
      w ∘ Set.inclusion (Set.subset_union_right : B ⊆ A ∪ B) = v := by
  classical
  let w : ↥(A ∪ B) → Z := fun x =>
    if h : x.val ∈ A then u ⟨x.val, h⟩ else v ⟨x.val, Or.resolve_left x.property h⟩
  have l : w ∘ Set.inclusion (Set.subset_union_left : A ⊆ A ∪ B) = u := by
    funext x; simp [w, Set.inclusion, x.property]
  have r : w ∘ Set.inclusion (Set.subset_union_right : B ⊆ A ∪ B) = v := by
    funext x
    have hn : x.val ∉ A := fun h => Set.disjoint_left.mp d h x.property
    simp [w, Set.inclusion, hn]
  refine ⟨w, ⟨l, r⟩, fun t ht => ?_⟩
  funext x
  rcases x.property with ha | hb
  · exact congrFun (ht.1.trans l.symm) ⟨x, ha⟩
  · exact congrFun (ht.2.trans r.symm) ⟨x, hb⟩

abbrev GlueOnDisjointDomains := @exercise_3_3_8_d

end Tao.Analysis1.Chapter03
