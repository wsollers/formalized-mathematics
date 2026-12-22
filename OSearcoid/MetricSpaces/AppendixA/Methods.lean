import OSearcoid.MetricSpaces.AppendixA.Statements
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic.NormNum

namespace OSearcoid.MetricSpaces.AppendixA

variable {P Q R : Prop}

/-! A.4. A cycle generates all six directions. -/

theorem p263_l27 (P Q R : Prop) :
    ((P ↔ Q) ∧ (Q ↔ R) ∧ (R ↔ P)) ↔
    ((P → Q) ∧ (Q → P)) ∧ ((Q → R) ∧ (R → Q)) ∧ ((R → P) ∧ (P → R)) :=
  and_congr (p263_l08 P Q) (and_congr (p263_l08 Q R) (p263_l08 R P))
abbrev ThreeEquivalencesGiveSixImplications := @p263_l27

theorem p263_l30 (first : P → Q) (second : Q → R) : P → R :=
  fun premise => second (first premise)
abbrev ImplicationIsTransitive := @p263_l30

theorem p263_l31 (forward : P → Q) (onward : Q → R) (back : R → P) :
    (P ↔ Q) ∧ (Q ↔ R) ∧ (R ↔ P) :=
  ⟨⟨forward, p263_l30 onward back⟩, ⟨onward, p263_l30 back forward⟩,
   ⟨back, p263_l30 forward onward⟩⟩
abbrev ThreeImplicationsInACycleSuffice := @p263_l31

theorem p263_l33 (firstSource firstTarget secondSource secondTarget : Fin 3) :
    ∃ statement : Fin 3 → Prop,
      (statement firstSource → statement firstTarget) ∧
      (statement secondSource → statement secondTarget) ∧
      ¬ ∀ i j, statement i ↔ statement j := by
  have unusedSource : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨unused, notFirst, notSecond⟩ := unusedSource firstSource secondSource
  refine ⟨fun index => unused = index, fun same => (notFirst same).elim,
    fun same => (notSecond same).elim, ?_⟩
  intro allEquivalent
  exact notFirst ((allEquivalent unused firstSource).mp rfl)
abbrev NoTwoDirectedComparisonsForceThreeWayEquivalence := @p263_l33

/-! A.5–A.6. The quantified domain can be a proper subset or even empty. -/

variable {α Color : Type*} {domain : Set α} {property : α → Prop}

theorem p263_l37 (witness : α) (belongs : witness ∈ domain) (failure : ¬property witness) :
    ¬ ∀ element ∈ domain, property element :=
  fun universal => failure (universal witness belongs)
abbrev OneCounterexampleRefutesAUniversal := @p263_l37

theorem p264_l10 (carsInIreland : Set α) (paint : α → Color) (black green : Color)
    (distinct : black ≠ green) (car : α) (localCar : car ∈ carsInIreland)
    (paintedBlack : paint car = black) :
    ¬ ∀ vehicle ∈ carsInIreland, paint vehicle = green :=
  p263_l37 (property := fun vehicle => paint vehicle = green) car localCar
    (fun paintedGreen => distinct (paintedBlack.symm.trans paintedGreen))
abbrev OneBlackCarRefutesUniversalGreenPaint := @p264_l10

theorem p264_l20 (emptyDomain : domain = ∅) (property : α → Prop) :
    ∀ element ∈ domain, property element := by
  subst domain
  exact Set.forall_mem_empty.mpr trivial
abbrev EveryPredicateHoldsOnAnEmptyDomain := @p264_l20

theorem p264_l23 (inhabitants : Set α) (deserted : inhabitants = ∅)
    (blue wearsSilkHat : α → Prop) :
    ∀ resident ∈ inhabitants, blue resident → wearsSilkHat resident :=
  p264_l20 deserted (fun resident => blue resident → wearsSilkHat resident)
abbrev EmptyPopulationSatisfiesTheHatCondition := @p264_l23

theorem p264_l26_empty (inhabitants : Set α) (deserted : inhabitants = ∅) (blue : α → Prop) :
    ¬ ∃ resident ∈ inhabitants, blue resident := by
  rintro ⟨resident, livesThere, isBlue⟩
  exact (p264_l20 deserted (fun person => ¬blue person) resident livesThere) isBlue
abbrev NoBlueResidentsInAnEmptyPopulation := @p264_l26_empty

theorem p264_l26 (inhabitants : Set α) (deserted : inhabitants = ∅)
    (blue wearsSilkHat : α → Prop) :
    ¬ ∃ resident ∈ inhabitants, blue resident ∧ ¬wearsSilkHat resident := by
  rintro ⟨resident, livesThere, isBlue, hatMissing⟩
  exact hatMissing (p264_l23 inhabitants deserted blue wearsSilkHat resident livesThere isBlue)
abbrev NoBlueResidentCanWitnessAHatViolation := @p264_l26

theorem p264_l29 (domain : Set α) (property : α → Prop) :
    (∀ element ∈ domain, property element) ↔ ¬∃ element ∈ domain, ¬property element := by
  constructor
  · rintro universal ⟨witness, belongs, failure⟩
    exact p263_l37 (property := property) witness belongs failure universal
  · intro noCounterexample element belongs
    exact Classical.byContradiction fun failure =>
      noCounterexample ⟨element, belongs, failure⟩
abbrev UniversalExactlyWhenNoCounterexampleExists := @p264_l29

theorem p264_l31 (emptyDomain : domain = ∅) (property : α → Prop) :
    ¬ ∃ element ∈ domain, ¬property element :=
  (p264_l29 domain property).mp (p264_l20 emptyDomain property)
abbrev EmptyDomainHasNoCounterexample := @p264_l31

/-! A.7–A.8. Distinguish defeating a negation from reversing a conditional. -/

theorem p264_l35 (contradiction : ¬P → False) : P :=
  Classical.byContradiction contradiction
abbrev EliminateAnImpossibleNegation := @p264_l35

theorem p264_l37 (impossibleEquality : ¬P → (1 : ℤ) = 0) : P :=
  p264_l35 fun denial => one_ne_zero (impossibleEquality denial)
abbrev ContradictionByEquatingOneAndZero := @p264_l37

theorem p264_l38 (opposingConclusions : ¬P → Q ∧ ¬Q) : P := by
  apply p264_l35
  intro denial
  obtain ⟨positive, negative⟩ := opposingConclusions denial
  exact negative positive
abbrev ContradictionByOpposingConclusions := @p264_l38

theorem p265_l03 (recover : ¬P → P) : P := _root_.not_imp_self.mp recover
abbrev RecoverTheGoalFromItsOwnNegation := @p265_l03

theorem p265_l05 (consequence : ¬P → Q) (knownFalse : ¬Q) : P :=
  p264_l35 fun denial => knownFalse (consequence denial)
abbrev ContradictionByAnyKnownFalseConsequence := @p265_l05

theorem p265_l10 : ∃ P Q : Prop, (P → Q) ∧ ¬P ∧ ¬Q :=
  ⟨False, False, fun premise => premise, fun premise => premise, fun result => result⟩
abbrev ATrueImplicationCanHaveTwoFalseSides := p265_l10

theorem p265_l11 (conditional : P → Q) (premise : P) : Q := conditional premise
abbrev ApplyImplicationToItsPremise := @p265_l11

theorem p265_l12 (P Q : Prop) : (P → Q) ↔ (¬Q → ¬P) := not_imp_not.symm
abbrev ImplicationExactlyWhenContrapositive := @p265_l12

theorem p265_l16 (P Q : Prop) : (P → Q) ↔ ¬(P ∧ ¬Q) := not_and_not_right.symm
abbrev ProveImplicationByExcludingTheBadPair := @p265_l16

/-! A.9. The induction invariant remembers the entire closed integer prefix. -/

theorem p265_l22 (property : ℤ → Prop) (start : ℤ) (base : property start)
    (step : ∀ k : ℤ, start ≤ k →
      (∀ index : ℤ, start ≤ index → index ≤ k → property index) → property (k + 1)) :
    ∀ n : ℤ, start ≤ n → property n := by
  have prefixes : ∀ k : ℤ, start ≤ k →
      ∀ index : ℤ, start ≤ index → index ≤ k → property index := by
    refine Int.leInduction (m := start)
      (motive := fun k _ => ∀ index : ℤ, start ≤ index → index ≤ k → property index) ?_ ?_
    · intro index lower upper
      exact (le_antisymm lower upper) ▸ base
    · intro k afterStart previous index lower upper
      by_cases earlier : index ≤ k
      · exact previous index lower earlier
      · have endpoint : index = k + 1 := by omega
        rw [endpoint]
        exact step k afterStart previous
  intro n afterStart
  exact prefixes n afterStart n afterStart le_rfl
abbrev StrongIntegerInductionFromAnyLowerBound := @p265_l22

theorem p265_l33 :
    ∃ property : ℚ → Prop, property 0 ∧
      (∀ k : ℚ, 0 ≤ k →
        (∀ index : ℚ, 0 ≤ index → index ≤ k → property index) → property (k + 1)) ∧
      ¬ ∀ index : ℚ, 0 ≤ index → property index := by
  refine ⟨fun index => index = 0 ∨ 1 ≤ index, Or.inl rfl, ?_, ?_⟩
  · intro k nonnegative _
    exact Or.inr (le_add_of_nonneg_left nonnegative)
  · intro universal
    have atHalf := universal (1 / 2) (by norm_num)
    norm_num at atHalf
abbrev TheIntegerInductionRuleFailsOnTheRationalRay := p265_l33

theorem p265_l41 (start cutoff : ℤ) (ordered : start ≤ cutoff) :
    ∃ property : ℤ → Prop, (∀ n : ℤ, start ≤ n → n ≤ cutoff → property n) ∧
      ¬ ∀ n : ℤ, start ≤ n → property n := by
  refine ⟨fun n => n ≤ cutoff, fun _ _ checked => checked, ?_⟩
  intro universal
  have beyond : cutoff + 1 ≤ cutoff := universal (cutoff + 1) (by omega)
  omega
abbrev FiniteObservationsDoNotProveAnIntegerTail := @p265_l41

end OSearcoid.MetricSpaces.AppendixA
