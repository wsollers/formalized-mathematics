import Zorich.MathematicalAnalysis2.Chapter09.Weight

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace

-- PDF 28:24–30. Equivalence at a point means literal equality
-- on some open neighborhood. Local representatives will also use it.
def p028_l26 (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ U, definition_9_2_5 a U ∧ EqOn f g U

namespace p028_l26

variable {a : ℝ} {f g h : ℝ → ℝ}

theorem refl (a : ℝ) (f : ℝ → ℝ) : p028_l26 a f f :=
  ⟨univ, ⟨isOpen_univ, mem_univ _⟩, fun _ _ => rfl⟩

theorem symm (first : p028_l26 a f g) : p028_l26 a g f := by
  obtain ⟨U, around, agree⟩ := first
  exact ⟨U, around, agree.symm⟩

theorem trans (first : p028_l26 a f g) (second : p028_l26 a g h) : p028_l26 a f h := by
  obtain ⟨U, ⟨opened, member⟩, left⟩ := first
  obtain ⟨V, ⟨opened', member'⟩, right⟩ := second
  exact ⟨U ∩ V, ⟨opened.inter opened', member, member'⟩,
    fun _ inside => (left inside.1).trans (right inside.2)⟩

end p028_l26

theorem p028_l28 (a : ℝ) : Equivalence (fun f g : C(ℝ, ℝ) => p028_l26 a f g) :=
  ⟨fun f => p028_l26.refl a f, fun h => h.symm, fun first second => first.trans second⟩

def germRelation (a : ℝ) : Setoid C(ℝ, ℝ) :=
  ⟨fun f g => p028_l26 a f g, p028_l28 a⟩

-- PDF 28:30–33. Keep the base point together with the class there.
def p028_l30 := Σ a : ℝ, Quotient (germRelation a)

def p028_l33 (a : ℝ) (f : C(ℝ, ℝ)) : p028_l30 := ⟨a, Quotient.mk _ f⟩

theorem p028_l31 (a b : ℝ) (f g : C(ℝ, ℝ)) :
    p028_l33 a f = p028_l33 b g ↔ a = b ∧ p028_l26 a f g := by
  constructor
  · intro equality
    have same : a = b := congrArg (fun z : p028_l30 => z.1) equality
    subst b
    have classes : Quotient.mk (germRelation a) f = Quotient.mk (germRelation a) g :=
      eq_of_heq (Sigma.mk.inj equality).2
    exact ⟨rfl, Quotient.exact classes⟩
  · rintro ⟨rfl, agree⟩
    exact congrArg (fun c => (⟨a,c⟩ : p028_l30)) (Quotient.sound agree)

private theorem representsGerm (z : p028_l30) : ∃ a f, z = p028_l33 a f := by
  obtain ⟨a, c⟩ := z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  exact ⟨a, f, rfl⟩

-- PDF 28:33–36. A representative may be given only on U. About
-- each x in U restrict it to a smaller closed interval and extend
-- by constants on the two exterior rays. Its germ at x is unchanged.
theorem p028_l34 {U : Set ℝ} {x : ℝ} (around : definition_9_2_5 x U)
    {f : ℝ → ℝ} (continuous : ContinuousOn f U) :
    ∃ g : C(ℝ, ℝ), p028_l26 x g f := by
  obtain ⟨r, positive, inside⟩ := (definition_9_1_3 U).mp around.1 x around.2
  let left := x-r/2
  let right := x+r/2
  let clamp (y : ℝ) := max left (min right y)
  have between : left < x ∧ x < right := by unfold left right; constructor <;> linarith
  have maps (y) : clamp y ∈ U := by
    apply inside
    rw [mem_ball, Real.dist_eq, abs_lt]
    have lower : left ≤ clamp y := le_max_left _ _
    have upper : clamp y ≤ right := max_le (between.1.trans between.2).le (min_le_left _ _)
    unfold left at lower
    unfold right at upper
    constructor <;> linarith
  have extension : Continuous (f ∘ clamp) :=
    continuous.comp_continuous (by unfold clamp; fun_prop) maps
  refine ⟨⟨_, extension⟩, Ioo left right, ⟨isOpen_Ioo, between⟩, ?_⟩
  intro y member
  change f (max left (min right y)) = f y
  rw [min_eq_right member.2.le, max_eq_right member.1.le]

-- Each x in the open set contributes precisely the germ of f at x,
-- independent of the continuous extension used to represent it.
def p028_l36 (U : Set ℝ) (f : ℝ → ℝ) : Set p028_l30 :=
  {z | ∃ x ∈ U, ∃ g : C(ℝ, ℝ), z = p028_l33 x g ∧ p028_l26 x g f}

private lemma inSection {x : ℝ} {g : C(ℝ, ℝ)} {U : Set ℝ} {f : ℝ → ℝ} :
    p028_l33 x g ∈ p028_l36 U f ↔ x ∈ U ∧ p028_l26 x g f := by
  constructor
  · rintro ⟨y, member, h, equality, same⟩
    obtain ⟨rfl, agree⟩ := (p028_l31 _ _ _ _).mp equality
    exact ⟨member, agree.trans same⟩
  · exact fun pair => ⟨x, pair.1, g, rfl, pair.2⟩

theorem p028_l35 {U : Set ℝ} {x : ℝ} (around : definition_9_2_5 x U)
    {f : ℝ → ℝ} (continuous : ContinuousOn f U) :
    ∃! z : p028_l30, z.1 = x ∧ z ∈ p028_l36 U f := by
  obtain ⟨g, same⟩ := p028_l34 around continuous
  refine ⟨p028_l33 x g, ⟨rfl, inSection.mpr ⟨around.2, same⟩⟩, ?_⟩
  intro z pair
  obtain ⟨y, h, rfl⟩ := representsGerm z
  obtain ⟨base, member⟩ := pair
  change y = x at base
  subst y
  exact (p028_l31 _ _ _ _).mpr ⟨rfl, (inSection.mp member).2.trans same.symm⟩

-- PDF 28:37–39. Allow every local continuous representative on
-- a nonempty open domain, as in the book.
def p028_l37 : Set (Set p028_l30) :=
  {S | ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ ∃ f : ℝ → ℝ, ContinuousOn f U ∧ S = p028_l36 U f}

instance germTopology : TopologicalSpace p028_l30 := generateFrom p028_l37

-- At a given germ, a basic set can be shrunk to one generated
-- by any chosen representative of that germ.
private lemma shrinkSection {S : Set p028_l30} (basic : S ∈ p028_l37)
    {a : ℝ} {g : C(ℝ, ℝ)} (member : p028_l33 a g ∈ S) :
    ∃ U : Set ℝ, definition_9_2_5 a U ∧ p028_l36 U g ⊆ S := by
  obtain ⟨V, opened, _, f, _, rfl⟩ := basic
  obtain ⟨inside, W, ⟨openW, contains⟩, agree⟩ := inSection.mp member
  refine ⟨V ∩ W, ⟨opened.inter openW, inside, contains⟩, ?_⟩
  rintro _ ⟨x, pair, h, rfl, same⟩
  exact inSection.mpr ⟨pair.1, same.trans ⟨W, ⟨openW, pair.2⟩, agree⟩⟩

private lemma globalSection {U : Set ℝ} {a : ℝ} (around : definition_9_2_5 a U)
    (f : C(ℝ, ℝ)) : p028_l36 U f ∈ p028_l37 ∧ p028_l33 a f ∈ p028_l36 U f :=
  ⟨⟨U, around.1, ⟨a,around.2⟩, f, f.continuous.continuousOn, rfl⟩,
    inSection.mpr ⟨around.2, p028_l26.refl _ _⟩⟩

theorem p028_l38 : IsTopologicalBasis p028_l37 := by
  refine ⟨?_, ?_, rfl⟩
  · intro S first T second z member
    obtain ⟨a, g, rfl⟩ := representsGerm z
    obtain ⟨U, left, sub⟩ := shrinkSection first member.1
    obtain ⟨V, right, sub'⟩ := shrinkSection second member.2
    obtain ⟨basic, contains⟩ := globalSection
      (show definition_9_2_5 a (U ∩ V) from ⟨left.1.inter right.1, left.2, right.2⟩) g
    refine ⟨_, basic, contains, ?_⟩
    rintro _ ⟨x, both, h, rfl, same⟩
    exact ⟨sub (inSection.mpr ⟨both.1, same⟩), sub' (inSection.mpr ⟨both.2, same⟩)⟩
  · apply eq_univ_of_forall
    intro z
    obtain ⟨a, g, rfl⟩ := representsGerm z
    obtain ⟨basic, contains⟩ := globalSection
      (show definition_9_2_5 a univ from ⟨isOpen_univ, mem_univ _⟩) g
    exact mem_sUnion.mpr ⟨_, basic, contains⟩

private lemma representativeNeighborhood {a : ℝ} {f : C(ℝ, ℝ)} {S : Set p028_l30}
    (around : definition_9_2_5 (p028_l33 a f) S) :
    ∃ U : Set ℝ, definition_9_2_5 a U ∧ ∀ x ∈ U, p028_l33 x f ∈ S := by
  obtain ⟨T, basic, contains, sub⟩ := p028_l38.isOpen_iff.mp around.1 _ around.2
  obtain ⟨U, neighborhood, smaller⟩ := shrinkSection basic contains
  exact ⟨U, neighborhood, fun x member =>
    sub (smaller (inSection.mpr ⟨member, p028_l26.refl x f⟩))⟩

-- PDF 28:39–29:7. Figure 9.1 shows two graphs coinciding to
-- the left of a and separating to the right. Take a = 0 and
-- the two slopes +1 and −1 to the right of a.
def upperBranch : C(ℝ, ℝ) := ⟨fun x => max x 0, by fun_prop⟩
def lowerBranch : C(ℝ, ℝ) := ⟨fun x => -max x 0, by fun_prop⟩

theorem example_9_2_4 :
    p028_l33 0 upperBranch ≠ p028_l33 0 lowerBranch ∧
    ∀ S T, definition_9_2_5 (p028_l33 0 upperBranch) S →
      definition_9_2_5 (p028_l33 0 lowerBranch) T → (S ∩ T).Nonempty := by
  constructor
  · intro equality
    obtain ⟨U, around, agreement⟩ := ((p028_l31 _ _ _ _).mp equality).2
    obtain ⟨r, positive, sub⟩ := (definition_9_1_3 U).mp around.1 _ around.2
    have near : r/2 ∈ ball (0 : ℝ) r := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos positive)]
      linarith
    have same : max (r/2) 0 = -max (r/2) 0 := agreement (sub near)
    rw [max_eq_left (half_pos positive).le] at same
    linarith
  · intro S T first second
    obtain ⟨U, left, graph⟩ := representativeNeighborhood first
    obtain ⟨V, right, graph'⟩ := representativeNeighborhood second
    obtain ⟨r, positive, sub⟩ := (definition_9_1_3 (U ∩ V)).mp
      (left.1.inter right.1) 0 ⟨left.2, right.2⟩
    let x := -(r/2)
    have negative : x < 0 := neg_neg_of_pos (half_pos positive)
    have near : x ∈ ball (0 : ℝ) r := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg negative]
      unfold x
      linarith
    have equal : p028_l33 x upperBranch = p028_l33 x lowerBranch := by
      refine (p028_l31 _ _ _ _).mpr ⟨rfl, Iio 0, ⟨isOpen_Iio, negative⟩, ?_⟩
      intro y member
      change max y 0 = -max y 0
      rw [max_eq_right (le_of_lt member), neg_zero]
    refine ⟨_, graph x (sub near).1, ?_⟩
    rw [equal]
    exact graph' x (sub near).2

-- PDF 29:8–9. Use open neighborhoods as in Definition 5.
theorem definition_9_2_6 (X : Type*) [TopologicalSpace X] :
    T2Space X ↔ ∀ x y : X, x ≠ y → ∃ U V,
      definition_9_2_5 x U ∧ definition_9_2_5 y V ∧ Disjoint U V := by
  constructor
  · intro hausdorff x y distinct
    obtain ⟨U, V, opened, opened', first, second, disjoint⟩ := hausdorff.t2 distinct
    exact ⟨U, V, ⟨opened, first⟩, ⟨opened', second⟩, disjoint⟩
  · intro separation
    constructor
    intro x y distinct
    obtain ⟨U, V, first, second, disjoint⟩ := separation x y distinct
    exact ⟨U, V, first.1, second.1, first.2, second.2, disjoint⟩

-- PDF 29:10–12. Balls of half the distance cannot share a point.
theorem p029_l11 {X : Type*} [MetricSpace X] {a b : X} (positive : 0 < dist a b) :
    definition_9_2_5 a (ball a (dist a b / 2)) ∧
    definition_9_2_5 b (ball b (dist a b / 2)) ∧
    Disjoint (ball a (dist a b / 2)) (ball b (dist a b / 2)) := by
  refine ⟨⟨p022_l29 _ _, mem_ball_self (half_pos positive)⟩,
    ⟨p022_l29 _ _, mem_ball_self (half_pos positive)⟩, disjoint_left.mpr ?_⟩
  intro x first second
  linarith [mem_ball'.mp first, mem_ball.mp second, dist_triangle a x b]

theorem example_9_2_5 (X : Type*) [MetricSpace X] : T2Space X := by
  apply (definition_9_2_6 X).mpr
  intro a b distinct
  exact ⟨_, _, p029_l11 (dist_pos.mpr distinct)⟩

-- PDF 29:13–18. The two examples of failure of separation.
theorem p029_l13 : ¬ T2Space p028_l30 := by
  intro separation
  obtain ⟨S,T,left,right,disjoint⟩ :=
    (definition_9_2_6 _).mp separation _ _ example_9_2_4.1
  obtain ⟨z, first, second⟩ := example_9_2_4.2 S T left right
  exact disjoint_left.mp disjoint first second

theorem p029_l15 (X : Type*) [Nontrivial X] : ¬ @T2Space X ⊤ := by
  intro separation
  obtain ⟨x, y, distinct⟩ := exists_pair_ne X
  obtain ⟨U, V, first, second, inside, inside', disjoint⟩ := separation.t2 distinct
  have whole : U = univ := (isOpen_top_iff U).mp first |>.resolve_left
    (show U.Nonempty from ⟨x,inside⟩).ne_empty
  rw [whole] at disjoint
  exact disjoint_left.mp disjoint (mem_univ _) inside'

theorem p029_l17 {X : Type*} [Nontrivial X] (x : X) : ¬ @IsOpen X ⊤ ({x}ᶜ) := by
  intro opened
  obtain ⟨y, distinct⟩ := exists_ne x
  rcases (isOpen_top_iff _).mp opened with empty | whole
  · exact (show ({x}ᶜ : Set X).Nonempty from ⟨y,distinct⟩).ne_empty empty
  · have member : x ∈ ({x}ᶜ : Set X) := whole.symm ▸ mem_univ _
    exact member rfl

abbrev LocalAgreement := @p028_l26
abbrev GermEquivalence := @p028_l28
abbrev ContinuousGerms := p028_l30
abbrev GermAtPoint := @p028_l33
abbrev EqualityOfGerms := @p028_l31
abbrev LocalRepresentativeExtension := @p028_l34
abbrev GermSection := @p028_l36
abbrev UniqueGermInSection := @p028_l35
abbrev BasicGermNeighborhoods := p028_l37
abbrev GermBasis := @p028_l38
abbrev InseparableBranches := @example_9_2_4
abbrev HausdorffAxiom := @definition_9_2_6
abbrev HalfDistanceBalls := @p029_l11
abbrev MetricHausdorff := @example_9_2_5
abbrev GermSpaceNotHausdorff := @p029_l13
abbrev IndiscreteNotHausdorff := @p029_l15
abbrev IndiscretePointComplement := @p029_l17

end
end Zorich.MathematicalAnalysis2.Chapter09
