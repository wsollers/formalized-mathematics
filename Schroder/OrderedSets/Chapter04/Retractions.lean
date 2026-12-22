import Schroder.OrderedSets.Chapter03.Bounds

namespace Schroder.OrderedSets.Chapter04

open Set Chapter01
variable {P : Type*} [PartialOrder P]

def definition_4_1 (r : P → P) : Prop := Monotone r ∧ (∀ x, r (r x) = r x)
abbrev Retraction := @definition_4_1

def p092_l15 (A : Set P) : Prop := ∃ r : P → P, definition_4_1 r ∧ range r = A
abbrev Retract := @p092_l15

theorem proposition_4_2 (f : P → P) (h : Monotone f) :
    definition_4_1 f ↔ ∀ y ∈ range f, f y = y := by
  constructor
  · rintro ⟨_, hi⟩ _ ⟨x, rfl⟩
    exact hi x
  · exact fun k => ⟨h, fun x => k _ ⟨x, rfl⟩⟩
abbrev IdentityOnImage := @proposition_4_2

theorem example_4_3_1 : definition_4_1 (id : P → P) := ⟨monotone_id, fun _ => rfl⟩
abbrev IdentityRetraction := @example_4_3_1

def definition_4_51 (X Y : Set P) (y : P) : Prop := IsLeast (Y ∩ upperBounds X) y
abbrev RelativeSupremum := @definition_4_51

theorem proposition_4_6 {r : P → P} (hr : definition_4_1 r) {A : Set P} (hA : A ⊆ range r)
    {a : P} (ha : IsLUB A a) : definition_4_51 A (range r) (r a) := by
  have fixed := (proposition_4_2 r hr.1).1 hr
  refine ⟨⟨⟨a, rfl⟩, ?_⟩, ?_⟩
  · intro x hx
    exact (fixed x (hA hx)).ge.trans (hr.1 (ha.1 hx))
  · intro x hx
    exact (hr.1 (ha.2 hx.2)).trans (fixed x hx.1).le
abbrev RetractSupremum := @proposition_4_6

def definition_4_7 (P : Type*) [PartialOrder P] : Prop :=
  definition_1_23 P ∧ ∀ A : Set P, p092_l15 A → A ≠ univ → definition_1_18 A
abbrev MinimalAutomorphic := @definition_4_7

theorem theorem_4_8_1 (h : definition_1_18 P) {r : P → P} (hr : definition_4_1 r) :
    definition_1_18 (range r) := by
  intro f hf
  let q : P → range r := fun x => ⟨r x, x, rfl⟩
  have fixed (y : range r) : q y = y :=
    Subtype.ext ((proposition_4_2 r hr.1).1 hr y y.property)
  have hm : Monotone (fun x => (f (q x) : P)) := fun x y e => hf (show q x ≤ q y from hr.1 e)
  obtain ⟨x, hx⟩ := h _ hm
  change (f (q x) : P) = x at hx
  exact ⟨q x, (fixed (f (q x))).symm.trans (congrArg q hx)⟩
abbrev RetractsInheritFixedPoints := @theorem_4_8_1

def definition_4_9_1 (r : P → P) : Prop := definition_4_1 r ∧ ∀ x, p019_l20 (r x) x
abbrev ComparativeRetraction := @definition_4_9_1

def definition_4_9_2 (r : P → P) : Prop := definition_4_1 r ∧ ∀ x, x ≤ r x
abbrev UpRetraction := @definition_4_9_2

def definition_4_9_3 (r : P → P) : Prop := definition_4_1 r ∧ ∀ x, r x ≤ x
abbrev DownRetraction := @definition_4_9_3

def definition_4_14 (P : Type*) [PartialOrder P] : Prop :=
  ∀ f : P → P, Monotone f → ∃ p, p019_l20 (f p) p
abbrev ComparablePointProperty := @definition_4_14

def definition_4_15 (L U : Set P) (_hl : IsChain (· ≤ ·) L) (_hu : IsChain (· ≤ ·) U)
    (_h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) := upperBounds L ∩ lowerBounds U
abbrev BetweenChains := @definition_4_15

def definition_4_22 (R : Set (P → P)) : Prop := ∀ r ∈ R, definition_4_1 r → r = id
abbrev RetractionCore := @definition_4_22

def definition_4_32 (P : Type*) [PartialOrder P] : Prop :=
  ∃ t : ℕ, ∃ e : Fin (t + 1) × Bool ≃ P, ∀ i j, e i < e j ↔ i.1 < j.1
abbrev FourCrownTower := @definition_4_32

def definition_4_40 (F : P → Set P) : Prop :=
  (∀ p, (F p).Nonempty) ∧ ∀ p q, p ≤ q → p020_l45 (F p) (F q)
abbrev IsotoneRelation := @definition_4_40

def definition_4_41 (P : Type*) [PartialOrder P] : Prop :=
  ∀ F : P → Set P, definition_4_40 F → ∃ p, p ∈ F p
abbrev RelationalFixedPointProperty := @definition_4_41

theorem proposition_4_43_1 (h : definition_4_41 P) : definition_1_18 P := by
  intro f hf
  obtain ⟨p, hp⟩ := h (fun x => {f x}) (by
    refine ⟨fun x => ⟨f x, rfl⟩, ?_⟩
    intro x y xy
    constructor
    · rintro a (rfl : a = f x)
      exact ⟨f y, rfl, hf xy⟩
    · rintro b (rfl : b = f y)
      exact ⟨f x, rfl, hf xy⟩)
  exact ⟨p, (show p = f p from hp).symm⟩
abbrev SingletonValuedFixedPoint := @proposition_4_43_1

theorem proposition_4_43_2 (h : definition_4_41 P) {r : P → P} (hr : definition_4_1 r) :
    definition_4_41 (range r) := by
  intro F hF
  let q : P → range r := fun x => ⟨r x, x, rfl⟩
  let G : P → Set P := fun x => Subtype.val '' F (q x)
  have hg : definition_4_40 G := by
    refine ⟨fun x => (hF.1 (q x)).image Subtype.val, ?_⟩
    intro x y xy
    have k := hF.2 (q x) (q y) (hr.1 xy)
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, ab⟩ := k.1 a ha
      exact ⟨b, ⟨b, hb, rfl⟩, ab⟩
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, ab⟩ := k.2 b hb
      exact ⟨a, ⟨a, ha, rfl⟩, ab⟩
  obtain ⟨_, a, ha, rfl⟩ := h G hg
  have eq : q a = a := Subtype.ext ((proposition_4_2 r hr.1).1 hr a a.property)
  exact ⟨a, by rw [eq] at ha; exact ha⟩
abbrev RelationalPropertyOfRetracts := @proposition_4_43_2

theorem example_4_3_3 {a b : P} (hu : Ioi a ⊆ Ici b) (hl : Iio a ⊆ Iic b)
    [DecidableEq P] : definition_4_1 (fun x => if x = a then b else x) := by
  constructor
  · intro x y e
    by_cases hx : x = a
    · subst x
      rcases e.eq_or_lt with rfl | lt
      · exact le_rfl
      · simpa only [if_pos rfl, if_neg lt.ne.symm] using (show b ≤ y from hu lt)
    · by_cases hy : y = a
      · subst y
        simpa only [if_neg hx, if_pos rfl] using (show x ≤ b from hl (lt_of_le_of_ne e hx))
      · simpa only [if_neg hx, if_neg hy] using e
  · intro x
    by_cases hx : x = a <;> simp [hx]
abbrev RetractOnePoint := @example_4_3_3

theorem proposition_4_5 {r : P → P} (hr : definition_4_1 r)
    {s : range r → range r} (hs : definition_4_1 s) :
    definition_4_1 (fun x => (s ⟨r x, x, rfl⟩ : P)) := by
  let q : P → range r := fun x => ⟨r x, x, rfl⟩
  have eq (z : range r) : q z = z := Subtype.ext ((proposition_4_2 r hr.1).mp hr z z.property)
  refine ⟨fun x y h => hs.1 (show q x ≤ q y from hr.1 h), ?_⟩
  intro x
  change (s (q (s (q x))) : P) = (s (q x) : P)
  rw [eq, hs.2]
abbrev CompositeRetraction := @proposition_4_5

inductive Collapse (allowEmpty : Prop) : Set P → Prop where
  | empty : allowEmpty → Collapse allowEmpty ∅
  | point (x : P) : Collapse allowEmpty {x}
  | erase (S : Set P) (x : S) : p092_l15 ({x}ᶜ : Set S) →
      Collapse allowEmpty (S \ {x.val}) →
      Collapse allowEmpty {y ∈ S | y ≠ x.val ∧ p019_l20 y x.val} → Collapse allowEmpty S

def definition_4_28 (P : Type*) [PartialOrder P] [Finite P] := Collapse True (univ : Set P)
abbrev Collapsible := @definition_4_28

def definition_4_29 (P : Type*) [PartialOrder P] [Finite P] := Collapse False (univ : Set P)
abbrev ConnectedlyCollapsible := @definition_4_29

theorem p106_l14 [Finite P] (h : definition_4_29 P) : definition_4_28 P := by
  have aux (S : Set P) (hs : Collapse False S) : Collapse True S := by
    induction hs with
    | empty h => exact h.elim
    | point x => exact .point x
    | erase S x r _ _ ih ik => exact .erase S x r ih ik
  exact aux univ h
abbrev ConnectedCollapseImpliesCollapse := @p106_l14

theorem p109_l68 (h : definition_1_18 P) {r : P → P} (hr : definition_4_1 r) :
    ¬definition_1_23 (range r) := by
  rintro ⟨e, free⟩
  obtain ⟨x, hx⟩ := theorem_4_8_1 h hr e e.monotone
  exact free x hx
abbrev FixedPointCoreObstruction := @p109_l68

theorem p111_l15 {r : P → P} (hr : ∀ x ∈ range r, r x = x) : ∀ x, r (r x) = r x :=
  fun x => hr (r x) ⟨x, rfl⟩
abbrev CrownProjectionIdempotence := @p111_l15

theorem proposition_4_38_restrict (e : P ≃o P) (free : ∀ x, e x ≠ x) (rank : P → ℕ)
    (pres : ∀ x, rank (e x) = rank x) (k l : ℕ) :
    definition_1_23 {x : P | rank x = k ∨ rank x = l} := by
  let S := {x : P | rank x = k ∨ rank x = l}
  have mem (x : P) : e x ∈ S ↔ x ∈ S := by simp only [S, mem_setOf_eq, pres]
  let f : S → S := fun x => ⟨e x, (mem x).mpr x.property⟩
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := e.surjective y.val
    exact ⟨⟨x, (mem x).mp (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
  obtain ⟨g, he⟩ := (proposition_1_15 f).mpr ⟨bij, fun _ _ => e.le_iff_le.symm⟩
  refine ⟨g, fun x hx => free x ?_⟩
  exact congrArg Subtype.val ((congrFun he x).symm.trans hx)
abbrev RestrictFixedFreeAutomorphism := @proposition_4_38_restrict

theorem exercise_4_1 {Q : Type*} [PartialOrder Q] (r : Q →o P) (c : P →o Q)
    (h : Function.LeftInverse r c) : p092_l15 (range c) ∧ Nonempty (P ≃o range c) := by
  refine ⟨⟨c ∘ r, ⟨c.monotone.comp r.monotone, fun x => congrArg c (h (r x))⟩, ?_⟩, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨r x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c x, congrArg c (h x)⟩
  · let i : P → range c := fun x => ⟨c x, x, rfl⟩
    have bij : Function.Bijective i := by
      refine ⟨fun _ _ e => h.injective (congrArg Subtype.val e), ?_⟩
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
    have cmp (x y : P) : x ≤ y ↔ i x ≤ i y := by
      refine ⟨fun e => c.monotone e, fun e => ?_⟩
      have k := r.monotone (show c x ≤ c y from e)
      rwa [h x, h y] at k
    obtain ⟨e, _⟩ := (proposition_1_15 i).mpr ⟨bij, cmp⟩
    exact ⟨e⟩
abbrev SplittingGivesIsomorphicRetract := @exercise_4_1

end Schroder.OrderedSets.Chapter04
