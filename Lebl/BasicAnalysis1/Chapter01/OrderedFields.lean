import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! §1.1. The least-upper-bound property is a proposition, not a choice
of a supremum for every set (in particular not for the empty set). -/

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

variable {S : Type*} [LinearOrder S]

abbrev definition_1_1_1 := LinearOrder
abbrev OrderedSet := definition_1_1_1

theorem p023_l13 (x y z : S) :
    ((x < y ∨ x = y ∨ y < x) ∧ (x < y → x ≠ y ∧ ¬ y < x) ∧ (y < x → x ≠ y)) ∧
    (x < y → y < z → x < z) ∧ (x ≤ y ↔ x < y ∨ x = y) :=
  ⟨⟨lt_trichotomy _ _, fun h => ⟨h.ne, h.not_gt⟩, fun h => h.ne'⟩,
    lt_trans, le_iff_lt_or_eq⟩
abbrev OrderedSetLaws := @p023_l13

theorem p023_l16 (x y : ℚ) :
    x < y ↔ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ y - x = (p : ℚ) / q := by
  rw [← sub_pos]
  generalize y - x = r
  constructor
  · intro h
    have hp := Rat.num_pos.mpr h
    refine ⟨r.num.toNat, r.den, by omega, r.den_pos, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le, Rat.num_div_den]
  · rintro ⟨p, q, hp, hq, rfl⟩
    positivity
abbrev RationalDifferenceCriterion := p023_l16

theorem p023_l19 {C : Type*} (area : C → ℝ) (hi : Function.Injective area)
    (india liechtenstein : C) (h : area liechtenstein < area india) :
    Nonempty (LinearOrder ℕ) ∧ Nonempty (LinearOrder ℤ) ∧
    Nonempty (LinearOrder (List (Fin 26))) ∧
    (letI := LinearOrder.lift' area hi; liechtenstein < india) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, h⟩
abbrev ExamplesOfLinearOrders := @p023_l19

theorem definition_1_1_2 (A : Set S) (b : S) :
    (b ∈ upperBounds A ↔ ∀ x ∈ A, x ≤ b) ∧
    (b ∈ lowerBounds A ↔ ∀ x ∈ A, b ≤ x) ∧
    (BddAbove A ↔ ∃ y, y ∈ upperBounds A) ∧ (BddBelow A ↔ ∃ y, y ∈ lowerBounds A) ∧
    (IsLUB A b ↔ b ∈ upperBounds A ∧ ∀ y ∈ upperBounds A, b ≤ y) ∧
    (IsGLB A b ↔ b ∈ lowerBounds A ∧ ∀ y ∈ lowerBounds A, y ≤ b) :=
  ⟨⟨fun h x hx => h hx, fun h _ hx => h _ hx⟩,
    ⟨fun h x hx => h hx, fun h _ hx => h _ hx⟩, Iff.rfl, Iff.rfl,
    ⟨fun h => ⟨h.1, fun _ hy => h.2 hy⟩, fun h => ⟨h.1, fun _ hy => h.2 _ hy⟩⟩,
    ⟨fun h => ⟨h.1, fun _ hy => h.2 hy⟩, fun h => ⟨h.1, fun _ hy => h.2 _ hy⟩⟩⟩
abbrev BoundsAndExtremalBounds := @definition_1_1_2

def p024_l10 (A : Set S) : Prop := BddAbove A ∧ BddBelow A
abbrev BoundedSet := @p024_l10

theorem p024_l11 {A : Set S} {b c : S} :
    (IsLUB A b → IsLUB A c → b = c) ∧ (IsGLB A b → IsGLB A c → b = c) :=
  ⟨fun h k => h.unique k, fun h k => h.unique k⟩
abbrev UniqueExtremalBounds := @p024_l11

theorem p024_l14 {A : Set S} {b : S} (h : IsLUB A b) : upperBounds A = Ici b :=
  ext fun x => (isLUB_iff_le_iff.mp h x).symm
abbrev UpperBoundRay := @p024_l14

theorem p024_l20 : IsLUB ({0, 2} : Set (Fin 5)) 2 ∧
    upperBounds ({0, 2} : Set (Fin 5)) = {2, 3, 4} := by
  have h : IsLUB ({0, 2} : Set (Fin 5)) 2 :=
    IsGreatest.isLUB ⟨by simp, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide⟩
  refine ⟨h, (p024_l14 h).trans ?_⟩
  ext x
  simp only [mem_Ici, mem_insert_iff, mem_singleton_iff]
  omega
abbrev FivePointExample := p024_l20

theorem p024_l23 :
    (IsLUB (Iio (1 : ℚ)) 1 ∧ (1 : ℚ) ∉ Iio 1) ∧
    (IsGLB (Ioi (1 : ℚ)) 1 ∧ (1 : ℚ) ∉ Ioi 1) ∧
    IsGreatest (Iic (1 : ℚ)) 1 ∧ ¬ BddAbove (Ici (0 : ℚ)) ∧
    (¬ ∃ b, IsLUB (Ici (0 : ℚ)) b) ∧ IsGLB (Ici (0 : ℚ)) 0 := by
  have h : ¬ BddAbove (Ici (0 : ℚ)) := by
    rintro ⟨b, hb⟩
    have := hb (show max b 0 + 1 ∈ Ici (0 : ℚ) from by
      change 0 ≤ max b 0 + 1; linarith [le_max_right b 0])
    linarith [le_max_left b 0]
  exact ⟨⟨isLUB_Iio, lt_irrefl (1 : ℚ)⟩, ⟨isGLB_Ioi, lt_irrefl (1 : ℚ)⟩, isGreatest_Iic, h,
    fun ⟨b, hu⟩ => h ⟨b, hu.1⟩, isLeast_Ici.isGLB⟩
abbrev RationalRays := p024_l23

def definition_1_1_3 (T : Type*) [LinearOrder T] : Prop :=
  ∀ A : Set T, A.Nonempty → BddAbove A → ∃ b, IsLUB A b
abbrev LeastUpperBoundProperty := definition_1_1_3

theorem p024_l32 : LeastUpperBoundProperty ℝ :=
  fun _ hn hb => ⟨_, isLUB_csSup hn hb⟩
abbrev RealLeastUpperBoundProperty := p024_l32

theorem p023_l09 :
    Nonempty (LinearOrder ℝ) ∧ Nonempty (Field ℝ) ∧ IsStrictOrderedRing ℝ ∧
      LeastUpperBoundProperty ℝ :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, p024_l32⟩
abbrev RealOrderedFieldWithSuprema := p023_l09

theorem p025_l39 {x : ℝ} {k : ℕ} (hk : 1 < k) (hx : x ^ k = 2) : Irrational x := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply irrational_nrt_of_n_not_dvd_multiplicity k (m := 2) (by decide) 2
  · norm_num; exact hx
  · change multiplicity (2 : ℤ) 2 % k ≠ 0
    rw [multiplicity_self, Nat.mod_eq_of_lt hk]
    decide
abbrev HigherRootsOfTwo := @p025_l39

theorem p025_l06 (x : ℚ) : x ^ 2 ≠ 2 := by
  intro hx
  exact p025_l39 (x := (x : ℝ)) (k := 2) (by decide) (by exact_mod_cast hx) ⟨x, rfl⟩
abbrev NoRationalSquareTwo := p025_l06

theorem example_1_1_4 :
    let A := {q : ℚ | q ^ 2 < 2}
    A.Nonempty ∧ BddAbove A ∧ IsLUB ((fun q : ℚ => (q : ℝ)) '' A) (Real.sqrt 2) ∧
    (¬ ∃ b, IsLUB A b) ∧ ¬ LeastUpperBoundProperty ℚ := by
  intro A
  have hn : A.Nonempty := ⟨0, by norm_num [A]⟩
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  have h : IsLUB ((fun q : ℚ => (q : ℝ)) '' A) (Real.sqrt 2) := by
    constructor
    · rintro _ ⟨q, hq, rfl⟩
      have : (q : ℝ) ^ 2 < 2 := by exact_mod_cast (show q ^ 2 < 2 from hq)
      nlinarith
    · intro y hy
      by_contra! hy'
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (max_lt hy' (show 0 < Real.sqrt 2 by positivity))
      obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hq
      have h₃ : (q : ℝ) ^ 2 < 2 := by nlinarith
      exact h₁.not_ge (hy ⟨q, by change q ^ 2 < 2; exact_mod_cast h₃, rfl⟩)
  have hb : BddAbove A := ⟨2, fun q hq => by have : q ^ 2 < 2 := hq; nlinarith⟩
  have hf : ¬ ∃ b, IsLUB A b := by
    rintro ⟨b, h'⟩
    apply irrational_sqrt_two
    refine ⟨b, le_antisymm ?_ (h.2 ?_)⟩
    · by_contra! hlt
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hlt
      have hbr : b ≤ r := h'.2 fun q hq => by
        have : (q : ℝ) ≤ r := (h.1 ⟨q, hq, rfl⟩).trans hr.le
        exact_mod_cast this
      exact hr'.not_ge (by exact_mod_cast hbr)
    · rintro _ ⟨q, hq, rfl⟩
      exact Rat.cast_le.mpr (h'.1 hq)
  exact ⟨hn, hb, h, hf, fun hc => hf (hc A hn hb)⟩
abbrev RationalSquareCut := example_1_1_4

abbrev definition_1_1_5 := Field
abbrev FieldStructure := definition_1_1_5

def ringLaws (R : Type*) [CommRing R] : Prop :=
  (1 : R) ≠ 0 ∧ ∀ x y z : R,
    x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ 0 + x = x ∧ x + -x = 0 ∧
    x * y = y * x ∧ (x * y) * z = x * (y * z) ∧ 1 * x = x ∧ x * (y + z) = x * y + x * z

private theorem laws (R : Type*) [CommRing R] [Nontrivial R] : ringLaws R :=
  ⟨one_ne_zero, fun x y z => ⟨add_comm _ _, add_assoc _ _ _, zero_add _, add_neg_cancel _,
    mul_comm _ _, mul_assoc _ _ _, one_mul _, mul_add _ _ _⟩⟩

variable {F : Type*} [Field F]

theorem p025_l16 (K : Type*) [Field K] :
    ringLaws K ∧ ∀ x : K, x ≠ 0 → x * (1 / x) = 1 :=
  ⟨laws K, fun x hx => by rw [one_div, mul_inv_cancel₀ hx]⟩
abbrev FieldAxioms := p025_l16

theorem example_1_1_6 :
    Nonempty (Field ℚ) ∧ ringLaws ℤ ∧ (¬ ∃ x : ℤ, 2 * x = 1) ∧
    Nonempty (IsStrictOrderedRing ℤ) :=
  ⟨⟨inferInstance⟩, laws ℤ, by omega, ⟨inferInstance⟩⟩
abbrev RationalsVersusIntegers := example_1_1_6

theorem p025_l31 (x : F) : 0 * x = 0 := zero_mul x
abbrev ZeroAnnihilates := @p025_l31

abbrev definition_1_1_7 (K : Type*) [Field K] [LinearOrder K] := IsStrictOrderedRing K
abbrev FieldOrderCompatibility := definition_1_1_7

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem p025_l35 (x y z : F) :
    (x < y → x + z < y + z) ∧ (0 < x → 0 < y → 0 < x * y) :=
  ⟨fun h => by linarith, mul_pos⟩
abbrev OrderedFieldAxioms := @p025_l35

def p025_l37 (x : F) : Prop × Prop × Prop × Prop :=
  (0 < x, x < 0, 0 ≤ x, x ≤ 0)
abbrev SignPredicates := @p025_l37

theorem p026_l03 : FieldOrderCompatibility ℚ := inferInstance
abbrev OrderedRationals := p026_l03

theorem proposition_1_1_8 (x y z w : F) :
    (0 < x ↔ -x < 0) ∧ (0 < x → y < z → x * y < x * z) ∧
    (x < 0 → y < z → x * z < x * y) ∧ (x ≠ 0 → 0 < x ^ 2) ∧
    (0 < x → x < y → 0 < 1 / y ∧ 1 / y < 1 / x) ∧
    (0 < x → x < y → x ^ 2 < y ^ 2) ∧ (x ≤ y → z ≤ w → x + z ≤ y + w) :=
  ⟨neg_neg_iff_pos.symm, fun hx h => mul_lt_mul_of_pos_left h hx,
    fun hx h => mul_lt_mul_of_neg_left h hx, sq_pos_of_ne_zero,
    fun hx h => ⟨one_div_pos.mpr (hx.trans h), one_div_lt_one_div_of_lt hx h⟩,
    fun hx h => by nlinarith, add_le_add⟩
abbrev OrderedFieldInequalities := @proposition_1_1_8

theorem p026_l13 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (0 : K) < 1 := zero_lt_one
abbrev PositiveUnit := p026_l13

theorem p026_l50 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (-1 : K) < 0 ∧ (-1 : K) * (-1) = 1 ∧ (0 : K) < (-1) * (-1) := by simp
abbrev NegativeFactorsExample := p026_l50

theorem proposition_1_1_9 {x y : F} (h : 0 < x * y) :
    (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := mul_pos_iff.mp h
abbrev PositiveProductSigns := @proposition_1_1_9

theorem example_1_1_10 :
    Nonempty (Field ℂ) ∧ (∀ z : ℂ, (z.re : ℂ) + Complex.I * z.im = z) ∧
    Complex.I ^ 2 = -1 ∧ Nonempty (LinearOrder ℂ) ∧
    (∀ _ : LinearOrder ℂ, ¬ IsStrictOrderedRing ℂ) := by
  let f : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re, z.im)
  have hf : Function.Injective f := by
    intro z w h
    have e : (z.re, z.im) = (w.re, w.im) := congrArg ofLex h
    exact Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  refine ⟨⟨inferInstance⟩, fun z => by rw [mul_comm, Complex.re_add_im], Complex.I_sq,
    ⟨LinearOrder.lift' f hf⟩, ?_⟩
  intro ord compat
  letI := ord
  letI := compat
  have h := sq_nonneg Complex.I
  rw [Complex.I_sq] at h
  exact (neg_lt_zero.mpr (zero_lt_one : (0 : ℂ) < 1)).not_ge h
abbrev ComplexOrderObstruction := example_1_1_10

theorem proposition_1_1_11 (hc : LeastUpperBoundProperty F) (A : Set F)
    (hn : A.Nonempty) (hb : BddBelow A) :
    ∃ c, IsLUB ((fun x => -x) '' A) c ∧ IsGLB A (-c) := by
  have flip {b : F} (h : b ∈ lowerBounds A) : -b ∈ upperBounds ((fun x => -x) '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (h hx)
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, h⟩ := hc _ (hn.image _) ⟨-b, flip hb⟩
  exact ⟨c, h, fun x hx => by linarith [show -x ≤ c from h.1 ⟨x, hx, rfl⟩],
    fun y hy => by linarith [h.2 (flip hy)]⟩
abbrev InfimumFromNegation := @proposition_1_1_11

end Lebl.BasicAnalysis1.Chapter01
