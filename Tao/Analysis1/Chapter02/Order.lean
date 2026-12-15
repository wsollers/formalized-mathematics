import Tao.Analysis1.Chapter02.Addition

/-! §2.2. Establish the order laws on gap witnesses before transferring to ℕ. -/

namespace Tao.Analysis1.Chapter02

def definition_2_2_11_le (m n : ℕ) : Prop := ∃ d : ℕ, n = m + d

abbrev GapLe := definition_2_2_11_le

def definition_2_2_11_lt (m n : ℕ) : Prop := GapLe m n ∧ n ≠ m

abbrev GapLt := definition_2_2_11_lt

theorem p044_l34 : GapLt 5 8 := ⟨⟨3, rfl⟩, by decide⟩

abbrev EightExceedsFive := p044_l34

theorem p044_l35 (n : ℕ) : GapLt n n.succ :=
  ⟨⟨1, rfl⟩, fun e => axiom_2_3 0 (proposition_2_2_6 n 1 0 e)⟩

abbrev SuccessorStrictlyGreater := p044_l35

theorem proposition_2_2_12_a (a : ℕ) : GapLe a a := ⟨0, rfl⟩

abbrev GapOrderReflexive := proposition_2_2_12_a

theorem proposition_2_2_12_b (a b c : ℕ) (h : GapLe b a) (k : GapLe c b) : GapLe c a := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  exact ⟨y + x, by rw [hx, hy, proposition_2_2_5]⟩

abbrev GapOrderTransitive := proposition_2_2_12_b

theorem proposition_2_2_12_c (a b : ℕ) (h : GapLe b a) (k : GapLe a b) : a = b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  have e : b + (x + y) = b := by rw [← proposition_2_2_5, ← hx, ← hy]
  have hx0 := (corollary_2_2_9 x y (proposition_2_2_6 b (x + y) 0 e)).1
  exact hx.trans (congrArg (fun d => b + d) hx0)

abbrev GapOrderAntisymmetric := proposition_2_2_12_c

theorem p044_l36 : ¬ ∃ n : ℕ, ∀ m, GapLe m n := by
  rintro ⟨n, h⟩
  exact (p044_l35 n).2 (proposition_2_2_12_c n.succ n (p044_l35 n).1 (h _))

abbrev NoLargestNatural := p044_l36

theorem proposition_2_2_12_d (a b c : ℕ) : GapLe b a ↔ GapLe (b + c) (a + c) := by
  rw [proposition_2_2_4 b c, proposition_2_2_4 a c]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, by rw [hd, proposition_2_2_5]⟩
  · rintro ⟨d, hd⟩
    rw [proposition_2_2_5] at hd
    exact ⟨d, proposition_2_2_6 c _ _ hd⟩

abbrev GapOrderTranslation := proposition_2_2_12_d

theorem proposition_2_2_12_f (a b : ℕ) :
    GapLt a b ↔ ∃ d, Positive d ∧ b = a + d := by
  constructor
  · rintro ⟨⟨d, hd⟩, hne⟩
    refine ⟨d, ?_, hd⟩
    intro e
    rw [e] at hd
    exact hne hd
  · rintro ⟨d, hp, hd⟩
    exact ⟨⟨d, hd⟩, fun e => hp (proposition_2_2_6 a d 0 (hd.symm.trans e))⟩

abbrev StrictOrderPositiveGap := proposition_2_2_12_f

theorem proposition_2_2_12_e (a b : ℕ) : GapLt a b ↔ GapLe a.succ b := by
  rw [proposition_2_2_12_f]
  constructor
  · rintro ⟨d, hp, hd⟩
    obtain ⟨k, hk, _⟩ := lemma_2_2_10 d hp
    refine ⟨k, ?_⟩
    exact (hd.trans (congrArg (fun t => a + t) hk.symm)).trans (p041_l41 a k).2.symm
  · rintro ⟨k, hk⟩
    refine ⟨k.succ, axiom_2_3 k, ?_⟩
    exact hk.trans (p041_l41 a k).2

abbrev StrictOrderSuccessorGap := proposition_2_2_12_e

theorem definition_2_2_11_le_iff (a b : ℕ) : GapLe a b ↔ a ≤ b := by
  constructor
  · rintro ⟨d, rfl⟩
    induction d with
    | zero => exact Nat.le.refl
    | succ d ih => exact Nat.le.step ih
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | step _ ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d.succ, congrArg Nat.succ hd⟩

abbrev GapLeIsNatLe := definition_2_2_11_le_iff

theorem definition_2_2_11_lt_iff (a b : ℕ) : GapLt a b ↔ a < b :=
  (proposition_2_2_12_e a b).trans (definition_2_2_11_le_iff a.succ b)

abbrev GapLtIsNatLt := definition_2_2_11_lt_iff

theorem p044_l32 (a b : ℕ) : a < b ↔ a ≤ b ∧ b ≠ a :=
  (definition_2_2_11_lt_iff a b).symm.trans
    (and_congr (definition_2_2_11_le_iff a b) Iff.rfl)

abbrev StrictIffWeakAndDistinct := p044_l32

theorem exercise_2_2_3_a (a : ℕ) : a ≥ a :=
  (definition_2_2_11_le_iff a a).mp (proposition_2_2_12_a a)

abbrev NaturalOrderReflexive := exercise_2_2_3_a

theorem exercise_2_2_3_b (a b c : ℕ) (h : a ≥ b) (k : b ≥ c) : a ≥ c :=
  (definition_2_2_11_le_iff c a).mp (proposition_2_2_12_b a b c
    ((definition_2_2_11_le_iff b a).mpr h) ((definition_2_2_11_le_iff c b).mpr k))

abbrev NaturalOrderTransitive := exercise_2_2_3_b

theorem exercise_2_2_3_c (a b : ℕ) (h : a ≥ b) (k : b ≥ a) : a = b :=
  proposition_2_2_12_c a b ((definition_2_2_11_le_iff b a).mpr h)
    ((definition_2_2_11_le_iff a b).mpr k)

abbrev NaturalOrderAntisymmetric := exercise_2_2_3_c

theorem exercise_2_2_3_d (a b c : ℕ) : a ≥ b ↔ a + c ≥ b + c :=
  (definition_2_2_11_le_iff b a).symm.trans
    ((proposition_2_2_12_d a b c).trans (definition_2_2_11_le_iff _ _))

abbrev NaturalOrderTranslation := exercise_2_2_3_d

theorem exercise_2_2_3_e (a b : ℕ) : a < b ↔ a.succ ≤ b :=
  (definition_2_2_11_lt_iff a b).symm.trans
    ((proposition_2_2_12_e a b).trans (definition_2_2_11_le_iff _ _))

abbrev NaturalStrictOrderSuccessor := exercise_2_2_3_e

theorem exercise_2_2_3_f (a b : ℕ) : a < b ↔ ∃ d, Positive d ∧ b = a + d :=
  (definition_2_2_11_lt_iff a b).symm.trans (proposition_2_2_12_f a b)

abbrev NaturalStrictOrderPositiveGap := exercise_2_2_3_f

theorem exercise_2_2_4_i (b : ℕ) : 0 ≤ b :=
  (definition_2_2_11_le_iff 0 b).mp ⟨b, (p041_l41 0 b).1.symm⟩

abbrev ZeroIsLeast := exercise_2_2_4_i

theorem definition_2_2_7_iff (n : ℕ) : Positive n ↔ 0 < n :=
  ⟨fun hp => (p044_l32 0 n).mpr ⟨exercise_2_2_4_i n, hp⟩, fun h => ((p044_l32 0 n).mp h).2⟩

abbrev PositiveIffNatPositive := definition_2_2_7_iff

theorem exercise_2_2_4_ii (a b : ℕ) (h : a > b) : a.succ > b :=
  (exercise_2_2_3_e b _).mpr ((exercise_2_2_3_d a b 1).mp ((p044_l32 b a).mp h).1)

abbrev SuccessorStillGreater := exercise_2_2_4_ii

theorem exercise_2_2_4_iii (a b : ℕ) (h : a = b) : a.succ > b := by
  subst b
  exact (definition_2_2_11_lt_iff a _).mp (p044_l35 a)

abbrev SuccessorExceedsEqual := exercise_2_2_4_iii

theorem p045_l18 (a b : ℕ) :
    ¬ (a < b ∧ a = b) ∧ ¬ (a = b ∧ b < a) ∧ ¬ (a < b ∧ b < a) := by
  refine ⟨fun h => ((p044_l32 a b).mp h.1).2 h.2.symm,
    fun h => ((p044_l32 b a).mp h.2).2 h.1, ?_⟩
  rintro ⟨hab, hba⟩
  obtain ⟨hle, hne⟩ := (p044_l32 a b).mp hab
  exact hne (exercise_2_2_3_c b a hle ((p044_l32 b a).mp hba).1)

abbrev ComparisonsMutuallyExclusive := p045_l18

theorem p045_l23 (a b : ℕ) : a < b ∨ a = b ∨ b < a := by
  have splitLe : ∀ x : ℕ, x ≤ b → x < b ∨ x = b ∨ b < x := by
    intro x hx
    by_cases e : b = x
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inl ((p044_l32 x b).mpr ⟨hx, e⟩)
  induction a with
  | zero => exact splitLe 0 (exercise_2_2_4_i b)
  | succ a ih =>
    rcases ih with h | h | h
    · exact splitLe _ ((exercise_2_2_3_e a b).mp h)
    · exact Or.inr (Or.inr (exercise_2_2_4_iii a b h))
    · exact Or.inr (Or.inr (exercise_2_2_4_ii a b h))

abbrev ComparisonsExhaustive := p045_l23

theorem proposition_2_2_13 (a b : ℕ) :
    (a < b ∨ a = b ∨ b < a) ∧
      ¬ (a < b ∧ a = b) ∧ ¬ (a = b ∧ b < a) ∧ ¬ (a < b ∧ b < a) :=
  ⟨p045_l23 a b, p045_l18 a b⟩

abbrev NaturalTrichotomy := proposition_2_2_13

end Tao.Analysis1.Chapter02
