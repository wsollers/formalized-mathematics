import Wilansky.TopologyForAnalysis.Chapter14.Arrows

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory
universe u
variable {X Y T : Type u}

theorem problem_14_3_1_a (f : X ⟶ Y) :
    (Epi f ↔ Function.Surjective f) ∧ (Epi f ↔ IsSplitEpi f) := by
  refine ⟨epi_iff_surjective f,⟨fun epic => ?_,fun split => inferInstance⟩⟩
  obtain ⟨s,right⟩ := (epi_iff_surjective f |>.mp epic).hasRightInverse
  exact ⟨⟨⟨TypeCat.ofHom s,by ext y; exact right y⟩⟩⟩
abbrev SetEpimorphismsSplit := @problem_14_3_1_a -- 333:13-14 | Surjectivity, epicity and splitting in sets. | CategoryTheory.epi_iff_surjective

abbrev problem_14_3_1_b := @CategoryTheory.mono_iff_injective
abbrev SetMonicIffInjective := @problem_14_3_1_b -- 333:14-15 | Monomorphisms of sets are exactly injections. | CategoryTheory.mono_iff_injective
theorem problem_14_3_1_c_counterexample :
    ∃ f : Empty ⟶ Unit, Mono f ∧ ¬ IsSplitMono f := by
  refine ⟨TypeCat.ofHom isEmptyElim,(mono_iff_injective _).mpr (fun x => isEmptyElim x),?_⟩
  rintro ⟨⟨inverse⟩⟩
  exact (inverse.retraction ()).elim
abbrev EmptySourceObstructsCoretraction := problem_14_3_1_c_counterexample -- 333:15 | No function from a singleton to the empty set exists.
-- `[Nonempty X]` added because of Errata Wilansky-088.
theorem problem_14_3_1_c_corrected [Nonempty X] (f : X ⟶ Y) : Mono f ↔ IsSplitMono f := by
  refine ⟨fun monic => ?_,fun split => inferInstance⟩
  obtain ⟨r,left⟩ := ((mono_iff_injective f).mp monic).hasLeftInverse
  exact ⟨⟨⟨TypeCat.ofHom r,by ext x; exact left x⟩⟩⟩
abbrev InhabitedSetMonomorphismsSplit := @problem_14_3_1_c_corrected -- 333:15 | For nonempty source every injection splits.

theorem problem_14_3_1_d (X : Type u) : Projective X := by
  constructor
  intro Y Z f e epic
  haveI := (problem_14_3_1_a e).2.mp epic
  exact ⟨f ≫ section_ e,by simp⟩
abbrev SetsProjective := problem_14_3_1_d -- 333:16 | All sets lift through surjections.
theorem problem_14_3_1_e_counterexample : ¬ CategoryTheory.Injective Empty := by
  intro injective
  obtain ⟨f,monic,fails⟩ := problem_14_3_1_c_counterexample
  exact fails (problem_14_3_105_a f)
abbrev EmptyNotInjectiveObject := problem_14_3_1_e_counterexample -- 333:16 | Extension to a singleton would supply an element of the empty set.
-- `[Nonempty X]` added because of Errata Wilansky-088.
theorem problem_14_3_1_e_corrected (X : Type u) [Nonempty X] : CategoryTheory.Injective X := by
  constructor
  intro Y Z f i monic
  obtain ⟨extension,agrees⟩ := ((mono_iff_injective i).mp monic).surjective_comp_right (⇑f)
  exact ⟨TypeCat.ofHom extension,by ext y; exact congrFun agrees y⟩
abbrev InhabitedSetsInjective := problem_14_3_1_e_corrected -- 333:16 | Maps into nonempty targets extend over injections.

theorem problem_14_3_101_sets : Balanced (Type u) := by
  constructor
  intro X Y f monic epic
  exact (isIso_iff_bijective f).mpr ⟨(mono_iff_injective f).mp monic,(epi_iff_surjective f).mp epic⟩
abbrev SetsBalanced := problem_14_3_101_sets -- 334:18-21 | Bimorphisms of sets are bijections. | CategoryTheory.isIso_iff_bijective

def pretest (T : Type*) (f : X → Y) (test : Y → T) := test ∘ f

theorem problem_14_3_106 (T : Type*) [Nontrivial T] {f g : X → Y}
    (same : pretest T f = pretest T g) : f = g := by
  classical
  obtain ⟨a,b,different⟩ := exists_pair_ne T
  ext x
  by_contra unequal
  have hit := congrFun (congrFun same (fun y => if f x = y then a else b)) x
  exact different (by simpa [pretest,unequal] using hit)
abbrev TwoValuesDetectMaps := @problem_14_3_106 -- 334:33-34 | Two distinct test values suffice to recover the map.
theorem problem_14_3_107_a (T : Type*) [Nontrivial T] (f : X → Y) :
    Function.Surjective (pretest T f) ↔ Function.Injective f :=
  Function.surjective_comp_right_iff_injective
abbrev SurjectivePullbackIffInjection := @problem_14_3_107_a -- 334:35-39 | Onto on tests exactly for injections. | Function.surjective_comp_right_iff_injective
theorem problem_14_3_107_b (T : Type*) [Nontrivial T] (f : X → Y) :
    Function.Injective (pretest T f) ↔ Function.Surjective f :=
  Function.injective_comp_right_iff_surjective
abbrev InjectivePullbackIffSurjection := @problem_14_3_107_b -- 334:35-39 | Injective on tests exactly for surjections. | Function.injective_comp_right_iff_surjective
theorem problem_14_3_110 {S : Set X} (test : X → T) :
    pretest T (Subtype.val : S → X) test = S.restrict test := rfl
abbrev PullbackAlongInclusion := @problem_14_3_110 -- 334:49-51 | The underlying function of the composite is restriction.
theorem problem_14_3_121 (T : Type*) [Nontrivial T] {S : Set Y} (proper : S ≠ Set.univ)
    {f : X → S} (onto : Function.Surjective f) :
    Function.Injective (pretest T f) ∧ ¬ Function.Injective (pretest T (Subtype.val ∘ f)) := by
  refine ⟨(problem_14_3_107_b _ _).mpr onto,fun one => proper (Set.eq_univ_of_forall ?_)⟩
  intro y
  obtain ⟨x,rfl⟩ := (problem_14_3_107_b _ _).mp one y
  exact (f x).property
abbrev ChangingCodomainChangesPullback := @problem_14_3_121 -- 335:40-44 | Enlarging the codomain of a surjection strictly destroys monicity of pullback.

def folding (n : Fin 3) : Bool := decide (n.val ≠ 0)
def smallArrows (f : Bool → Fin 3) := f = (fun _ => 0) ∨ f = (fun _ => 1)
def largeArrows (f : Fin 3 → Fin 3) := f = id ∨ f = (fun _ => 0) ∨ f = (fun _ => 1)

theorem problem_14_3_4_cancel :
    (∀ f g, smallArrows f → smallArrows g → folding ∘ f = folding ∘ g → f = g) ∧
    (∀ f g, largeArrows f → largeArrows g → folding ∘ f = folding ∘ g → f = g) ∧
    ¬ Function.Injective folding := by
  refine ⟨?_,?_,fun one => absurd (one (show folding 1 = folding 2 by decide)) (by decide)⟩
  · rintro _ _ (rfl | rfl) (rfl | rfl) same <;> first | rfl | exact False.elim (by
      have := congrFun same true; simp [folding] at this)
  rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) same <;>
    first | rfl | exact False.elim (by
      have first := congrFun same 0; have second := congrFun same 1
      simp [folding] at first second)
abbrev FoldCancelsListedTests := problem_14_3_4_cancel -- 333:23-28 | Folding cancels on the listed probes despite identifying the last two elements.
theorem problem_14_3_4_counterexample :
    ∃ f, largeArrows f ∧ folding ∘ f ≠ folding := by
  exact ⟨fun _ => 0,.inr (.inl rfl),fun same => by
    have := congrFun same 1; simp [folding] at this⟩
abbrev ListedHomSetsNotClosed := problem_14_3_4_counterexample -- 333:23-28 | Composing with a constant forces another reverse arrow, absent from the list.

inductive FoldObject
  | pair
  | triple

def foldCarrier : FoldObject → Type
  | .pair => Bool
  | .triple => Fin 3

-- Closing the given list under composition adds exactly the two constant maps back.
def permitted : (A B : FoldObject) → (foldCarrier A → foldCarrier B) → Prop
  | .pair, .pair, f => f = id ∨ f = (fun _ => false) ∨ f = (fun _ => true)
  | .pair, .triple, f => smallArrows f
  | .triple, .pair, f => f = folding ∨ f = (fun _ => false) ∨ f = (fun _ => true)
  | .triple, .triple, f => largeArrows f

private theorem permittedComp {A B D : FoldObject}
    {f : foldCarrier A → foldCarrier B} {g : foldCarrier B → foldCarrier D}
    (first : permitted A B f) (second : permitted B D g) : permitted A D (g ∘ f) := by
  cases A <;> cases B <;> cases D <;> simp only [permitted,smallArrows,largeArrows] at *
  all_goals first | (rcases first with rfl | rfl | rfl) | (rcases first with rfl | rfl)
  all_goals first | (rcases second with rfl | rfl | rfl) | (rcases second with rfl | rfl)
  all_goals first | exact .inl rfl | exact .inr rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

instance : Category FoldObject where
  Hom A B := {f : foldCarrier A → foldCarrier B // permitted A B f}
  id A := ⟨id,by cases A <;> exact .inl rfl⟩
  comp f g := ⟨g.val ∘ f.val,permittedComp f.property g.property⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

-- Two constant maps from `Y` to `X` added because of Errata Wilansky-089.
theorem problem_14_3_4_corrected :
    ∃ f : FoldObject.triple ⟶ FoldObject.pair, Mono f ∧ ¬ Function.Injective f.val := by
  refine ⟨⟨folding,.inl rfl⟩,⟨?_⟩,problem_14_3_4_cancel.2.2⟩
  intro source g h same
  cases source with
  | pair =>
    exact Subtype.ext (problem_14_3_4_cancel.1 g.val h.val g.property h.property
      (congrArg Subtype.val same))
  | triple =>
    exact Subtype.ext (problem_14_3_4_cancel.2.1 g.val h.val g.property h.property
      (congrArg Subtype.val same))
abbrev ClosedFoldCategoryHasNoninjectiveMono := problem_14_3_4_corrected -- 333:23-28 | Adding the forced constants repairs composition without introducing new incoming probes for the fold.
abbrev p330_l11 := problem_14_3_4_corrected
abbrev MonicMapMayIdentifyPoints := p330_l11 -- 330:10-12 | Monicity in a concrete category need not imply pointwise injectivity.

end Wilansky.TopologyForAnalysis.Chapter14
