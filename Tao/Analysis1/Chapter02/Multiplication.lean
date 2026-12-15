import Tao.Analysis1.Chapter02.Induction

/-! §2.3. Derive the product laws from repeated addition. -/

namespace Tao.Analysis1.Chapter02

theorem p046_l34 (a b c : ℕ) : a + b + c = c + b + a := by
  rw [proposition_2_2_4 (a + b) c, proposition_2_2_4 a b, proposition_2_2_5 c b a]

abbrev ReverseThreeSummands := p046_l34

def definition_2_3_1 (n m : ℕ) : ℕ :=
  RecursiveSequence 0 (fun _ x => x + m) n

abbrev MultiplyByAdding := definition_2_3_1

theorem p046_l40 (n m : ℕ) :
    MultiplyByAdding 0 m = 0 ∧ MultiplyByAdding n.succ m = MultiplyByAdding n m + m :=
  ⟨rfl, rfl⟩

abbrev MultiplicationRecursion := p046_l40

theorem p047_l06 (m : ℕ) :
    MultiplyByAdding 0 m = 0 ∧ MultiplyByAdding 1 m = 0 + m ∧
    MultiplyByAdding 2 m = 0 + m + m := ⟨rfl, rfl, rfl⟩

abbrev FirstProducts := p047_l06

theorem p047_l07 (n m : ℕ) : Generated (MultiplyByAdding n m) := by
  induction n with
  | zero => exact axiom_2_1
  | succ n _ =>
    have h := p041_l38 (MultiplyByAdding n m) m
    rw [definition_2_2_1_eq] at h
    exact h

abbrev MultiplicationClosed := p047_l07

theorem exercise_2_3_1_zero (n : ℕ) : MultiplyByAdding n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

abbrev ProductWithZeroOnRight := exercise_2_3_1_zero

theorem exercise_2_3_1_succ (n m : ℕ) :
    MultiplyByAdding n m.succ = MultiplyByAdding n m + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change MultiplyByAdding n m.succ + m.succ = (MultiplyByAdding n m + m) + n.succ
    rw [ih]
    change Nat.succ (MultiplyByAdding n m + n + m) = Nat.succ (MultiplyByAdding n m + m + n)
    apply congrArg Nat.succ
    rw [proposition_2_2_5, proposition_2_2_4 n m, proposition_2_2_5]

abbrev ProductWithSuccessorOnRight := exercise_2_3_1_succ

theorem exercise_2_3_1 (n m : ℕ) : MultiplyByAdding n m = MultiplyByAdding m n := by
  induction n with
  | zero => exact (exercise_2_3_1_zero m).symm
  | succ n ih =>
    exact (congrArg (fun x => x + m) ih).trans (exercise_2_3_1_succ m n).symm

abbrev ProductSymmetryByInduction := exercise_2_3_1

theorem definition_2_3_1_eq (n m : ℕ) : MultiplyByAdding n m = n * m := by
  induction m with
  | zero => exact exercise_2_3_1_zero n
  | succ m ih =>
    exact (exercise_2_3_1_succ n m).trans
      ((congrArg (fun x => x + n) ih).trans (Nat.mul_succ n m).symm)

abbrev RepeatedAdditionEqualsNatMul := definition_2_3_1_eq

theorem p047_l05 (n m : ℕ) : 0 * m = 0 ∧ n.succ * m = n * m + m :=
  ⟨(definition_2_3_1_eq 0 m).symm, (definition_2_3_1_eq n.succ m).symm.trans
    (congrArg (fun x => x + m) (definition_2_3_1_eq n m))⟩

abbrev LeftMultiplicationEquations := p047_l05

theorem lemma_2_3_2 (n m : ℕ) : n * m = m * n :=
  (definition_2_3_1_eq n m).symm.trans ((exercise_2_3_1 n m).trans (definition_2_3_1_eq m n))

abbrev MultiplicationCommutative := lemma_2_3_2

theorem p047_l14 :
    (∀ a b c : ℕ, a * b + c = (a * b) + c) ∧
    (∃ a b c : ℕ, a * b + c ≠ a * (b + c)) := ⟨fun _ _ _ => rfl, 2, 3, 4, by decide⟩

abbrev ProductPrecedence := p047_l14

theorem exercise_2_3_2_positive (n m : ℕ) (hn : Positive n) (hm : Positive m) :
    Positive (n * m) := by
  obtain ⟨k, hk, _⟩ := lemma_2_2_10 n hn
  rw [← hk, (p047_l05 k m).2]
  exact (proposition_2_2_8 m (k * m) hm).2

abbrev ProductPositiveFirst := exercise_2_3_2_positive

theorem exercise_2_3_2 (n m : ℕ) : n * m = 0 ↔ n = 0 ∨ m = 0 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      by_contra hm
      exact exercise_2_3_2_positive n m hn hm h
  · rintro (rfl | rfl)
    · exact (p047_l05 0 m).1
    · rfl

abbrev ZeroProductCriterion := exercise_2_3_2

theorem lemma_2_3_3 (n m : ℕ) :
    (n * m = 0 ↔ n = 0 ∨ m = 0) ∧ (Positive n → Positive m → Positive (n * m)) :=
  ⟨exercise_2_3_2 n m, exercise_2_3_2_positive n m⟩

abbrev NoZeroDivisors := lemma_2_3_3

theorem proposition_2_3_4_left (a b c : ℕ) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a * (b + c).succ = a * b + a * c.succ
    rw [Nat.mul_succ, ih, Nat.mul_succ, proposition_2_2_5]

abbrev LeftDistributivity := proposition_2_3_4_left

theorem proposition_2_3_4_right (a b c : ℕ) : (b + c) * a = b * a + c * a := by
  rw [lemma_2_3_2 (b + c) a, proposition_2_3_4_left, lemma_2_3_2 a b, lemma_2_3_2 a c]

abbrev RightDistributivity := proposition_2_3_4_right

theorem p030_l10 (a b c : ℕ) :
    MultiplyByAdding a (b + c) = MultiplyByAdding a b + MultiplyByAdding a c := by
  simp only [definition_2_3_1_eq, proposition_2_3_4_left]

abbrev RepeatedAdditionDistributes := p030_l10

theorem exercise_2_3_3 (a b c : ℕ) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [(p047_l05 0 b).1, (p047_l05 0 c).1, (p047_l05 0 (b * c)).1]
  | succ a ih =>
    rw [(p047_l05 a b).2, proposition_2_3_4_right, ih, (p047_l05 a (b * c)).2]

abbrev AssociateProductsByInduction := exercise_2_3_3

theorem proposition_2_3_5 (a b c : ℕ) : (a * b) * c = a * (b * c) :=
  exercise_2_3_3 a b c

abbrev MultiplicationAssociative := proposition_2_3_5

theorem proposition_2_3_6 (a b c : ℕ) (h : a < b) (hc : Positive c) : a * c < b * c := by
  obtain ⟨d, hd, he⟩ := (exercise_2_2_3_f a b).mp h
  refine (exercise_2_2_3_f _ _).mpr ⟨d * c, (lemma_2_3_3 d c).2 hd hc, ?_⟩
  rw [he, proposition_2_3_4_right]

abbrev PositiveFactorPreservesStrictOrder := proposition_2_3_6

theorem corollary_2_3_7 (a b c : ℕ) (he : a * c = b * c) (hc : c ≠ 0) : a = b := by
  rcases (proposition_2_2_13 a b).1 with h | h | h
  · exact (((p044_l32 _ _).mp (proposition_2_3_6 a b c h hc)).2 he.symm).elim
  · exact h
  · exact (((p044_l32 _ _).mp (proposition_2_3_6 b a c h hc)).2 he).elim

abbrev CancelNonzeroRightFactor := corollary_2_3_7

theorem remark_2_3_8 (a c : ℕ) (hc : c ≠ 0) : ∃! b, b * c = a * c :=
  ⟨a, rfl, fun b e => corollary_2_3_7 b a c e hc⟩

abbrev UniqueMissingFactor := remark_2_3_8

theorem p048_l28 (n : ℕ) : n.succ = n + 1 :=
  (p043_l04 n).trans (definition_2_2_1_eq n 1)

abbrev ReplaceIncrementByAddition := p048_l28

theorem p033_l16 :
    (¬ ∃ x : ℕ, 1 + x = 0) ∧ (¬ ∃ y : ℕ, y * 2 = 1) := by
  constructor
  · rintro ⟨x, hx⟩
    exact axiom_2_3 0 (corollary_2_2_9 1 x hx).1
  · rintro ⟨y, hy⟩
    cases y with
    | zero => exact (show (0 : ℕ) ≠ 1 by decide) hy
    | succ y =>
      rw [(p047_l05 y 2).2] at hy
      change Nat.succ (Nat.succ (y * 2)) = Nat.succ 0 at hy
      exact axiom_2_3 _ (axiom_2_4 hy)

abbrev SubtractionAndExactDivisionObstructions := p033_l16

end Tao.Analysis1.Chapter02
