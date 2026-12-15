import Tao.Analysis1.Chapter08.Families
import Tao.Analysis1.Chapter03.CardinalArithmetic
import Mathlib.Data.Fintype.Powerset

noncomputable section
namespace Tao.Analysis1.Chapter08
open Function Set Chapter03
variable {X Y Z : Type*}

-- 212:37-39 The two-point power set has exactly the four displayed members.
theorem p212_l38 :
    (𝒫 ({1,2} : Set ℕ)) = {∅,{1},{2},{1,2}} := by
  ext s
  rw [mem_powerset_iff]
  constructor
  · intro h
    by_cases a : 1 ∈ s <;> by_cases b : 2 ∈ s
    · have e : s = {1,2} := Subset.antisymm h (by intro i hi; rcases hi with rfl | hi; exact a; exact mem_singleton_iff.mp hi ▸ b)
      simp [e]
    · have e : s = {1} := by ext i; have u := @h i; simp at u ⊢; grind
      simp [e]
    · have e : s = {2} := by ext i; have u := @h i; simp at u ⊢; grind
      simp [e]
    · have e : s = ∅ := by ext i; have u := @h i; simp at u ⊢; grind
      simp [e]
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl) <;> simp
abbrev TwoPointPowerSet := p212_l38

-- 212:42-213:10 The diagonal differs from row x at the test element x.
theorem p212_l45 (f : X → Set X) (x : X) : f x ≠ {i | i ∉ f i} := by
  intro e
  have h : x ∈ f x ↔ x ∉ f x := Set.ext_iff.mp e x
  have n : x ∉ f x := fun k => (h.mp k) k
  exact n (h.mpr n)
abbrev MissingDiagonal := @p212_l45

-- 212:40-41 No set is equinumerous with its power set.
theorem theorem_8_3_1 (X : Type*) : ¬ Equinumerous X (Set X) := by
  rintro ⟨f,_,onto⟩
  obtain ⟨x,hx⟩ := onto {i | i ∉ f i}
  exact p212_l45 f x hx
abbrev CantorPowerSet := theorem_8_3_1

-- 213:11-14 With membership encoded by rows, Russell's predicate cannot itself be a row.
theorem remark_8_3_2 (R : X → X → Prop) : ¬ ∃ x, ∀ i, R i x ↔ ¬ R i i := by
  rintro ⟨x,h⟩
  exact p212_l45 (fun j => {i | R i j}) x (Set.ext h)
abbrev RussellRowObstruction := @remark_8_3_2

-- 213:17-20 The singleton family contains a copy of the naturals.
theorem p213_l18 : Enumerable ↥(range (fun n : ℕ => ({n} : Set ℕ))) ∧ Infinite (Set ℕ) :=
  ⟨⟨Equiv.ofInjective _ singleton_injective⟩,
    Infinite.of_injective (fun n : ℕ => ({n} : Set ℕ)) singleton_injective⟩
abbrev ListSingletons := p213_l18

-- 213:15-20 The power set of the naturals is uncountable.
theorem corollary_8_3_3 : Uncountable (Set ℕ) := by
  refine (UncountableCharacterization _).mpr ⟨p213_l18.2,?_⟩
  rintro ⟨e⟩
  exact theorem_8_3_1 ℕ ⟨e,e.bijective⟩
abbrev UncountableNaturalPowerSet := corollary_8_3_3

def digitWeight (n : ℕ) := ((10:ℝ)⁻¹)^n
def digits (A : Set ℕ) := A.indicator digitWeight

-- 213:24-28 Encode a subset by the sum of its decimal weights, starting with the units place.
def p213_l25 (A : Set ℕ) := ∑' n : A, digitWeight n
abbrev DecimalSubsetCode := p213_l25

-- 213:29-33 The full geometric series and all subfamilies converge absolutely.
theorem p213_l30 (A : Set ℕ) :
    Summable digitWeight ∧ FamilyAbsolute (fun n : A => digitWeight n) ∧ Summable (digits A) := by
  have h : Summable digitWeight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact ⟨h,FamilySummability.mpr (h.subtype _),h.indicator _⟩
abbrev DecimalCodeExists := p213_l30

-- 213:35-214:4 At the least symmetric difference all earlier digits agree.
theorem p213_l36 {A B : Set ℕ} (h : A ≠ B) :
    ∃ n, n ∈ (A \ B) ∪ (B \ A) ∧ ∀ m < n, m ∈ A ↔ m ∈ B := by
  have ne : ((A \ B) ∪ (B \ A)).Nonempty := by
    by_contra hn
    exact h (Set.ext fun m => ⟨fun a => Classical.byContradiction fun b => hn ⟨m,.inl ⟨a,b⟩⟩,
      fun b => Classical.byContradiction fun a => hn ⟨m,.inr ⟨b,a⟩⟩⟩)
  obtain ⟨n,hn,_⟩ := NaturalWellOrdering ne
  exact ⟨n,hn.1,fun m lt => ⟨fun a => Classical.byContradiction fun b => lt.not_ge (hn.2 (.inl ⟨a,b⟩)),
    fun b => Classical.byContradiction fun a => lt.not_ge (hn.2 (.inr ⟨b,a⟩))⟩⟩
abbrev FirstDifferentDigit := @p213_l36

-- 214:49-62 The entire tail after n is one ninth of the weight at n.
theorem p214_l52 (n : ℕ) :
    (∑' m : ℕ, digitWeight (m+(n+1))) = digitWeight n / 9 := by
  simp only [digitWeight,pow_add,pow_one,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 10⁻¹) (by norm_num)]
  ring
abbrev DecimalTailNinth := p214_l52

-- 214:5-41 Separate the common prefix, deciding digit and subsequent terms.
theorem p214_l13 (A : Set ℕ) (n : ℕ) :
    DecimalSubsetCode A = (∑ m ∈ Finset.range n, digits A m) + digits A n +
      ∑' m, digits A (m+(n+1)) := by
  rw [DecimalSubsetCode,p213_l25,tsum_subtype]
  exact (by rw [← Finset.sum_range_succ]; exact ((p213_l30 A).2.2.sum_add_tsum_nat_add (n+1)).symm)
abbrev SeparateDecidingDigit := p214_l13

-- 214:35-48 A one at the first difference dominates every subsequent digit.
theorem p214_l42 {A B : Set ℕ} {n : ℕ} (hn : n ∈ A \ B)
    (eq : ∀ m < n, m ∈ A ↔ m ∈ B) : DecimalSubsetCode B < DecimalSubsetCode A := by
  have p : (∑ m ∈ Finset.range n, digits A m) = ∑ m ∈ Finset.range n, digits B m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases h : m ∈ A
    · simp [digits,h,(eq m (Finset.mem_range.mp hm)).mp h]
    · simp [digits,h,mt (eq m (Finset.mem_range.mp hm)).mpr h]
  have nn (C : Set ℕ) (i : ℕ) : 0 ≤ digits C i ∧ digits C i ≤ digitWeight i := by
    have w : 0 ≤ digitWeight i := by unfold digitWeight; positivity
    by_cases hi : i ∈ C <;> simp [digits,hi,w]
  have lo : 0 ≤ ∑' m, digits A (m+(n+1)) := tsum_nonneg fun m => (nn A _).1
  have hi := ((summable_nat_add_iff (n+1)).mpr (p213_l30 B).2.2).tsum_le_tsum
    (fun m => (nn B (m+(n+1))).2) ((summable_nat_add_iff (n+1)).mpr (p213_l30 B).1)
  rw [p214_l52] at hi
  rw [p214_l13 B n,p214_l13 A n,p,show digits B n = 0 by simp [digits,hn.2],
    show digits A n = digitWeight n by simp [digits,hn.1]]
  linarith [show 0 < digitWeight n by unfold digitWeight; positivity]
abbrev DecimalTailSeparation := @p214_l42

-- 213:33-214:63 The decimal subset code is injective.
theorem p214_l63 : Injective DecimalSubsetCode := by
  intro A B e
  by_contra ne
  obtain ⟨n,hn,h⟩ := p213_l36 ne
  rcases hn with k | k
  · exact (p214_l42 k h).ne e.symm
  · exact (p214_l42 k (fun m hm => (h m hm).symm)).ne e
abbrev DecimalInjection := p214_l63

-- 213:23-214:66 The image alone forces uncountability of the reals.
theorem corollary_8_3_4 : Uncountable ℝ := by
  letI := corollary_8_3_3
  exact p214_l63.uncountable
abbrev RealsAreUncountable := corollary_8_3_4

-- 212:27-35 Natural numbers embed in the reals but every real sequence omits a value.
theorem p212_l29 : Injective (fun n : ℕ => (n:ℝ)) ∧ ∀ a : ℕ → ℝ, ∃ x, ∀ n, a n ≠ x := by
  refine ⟨Nat.cast_injective,fun a => ?_⟩
  have h := uncountable_iff_forall_not_surjective.mp corollary_8_3_4 a
  unfold Surjective at h
  push Not at h
  exact h
abbrev NoRealSequenceExhaustive := p212_l29

-- 215:26-28 Strict comparison is embeddability without equinumerosity.
def exercise_8_3_4_lt (X Y : Type*) := SizeAtMost X Y ∧ ¬ Equinumerous X Y
abbrev StrictlySmaller := exercise_8_3_4_lt

-- 214:69-70 Natural cardinality is strictly below real cardinality.
theorem remark_8_3_6 : StrictlySmaller ℕ ℝ :=
  ⟨⟨_,p212_l29.1⟩,fun ⟨f,h⟩ => uncountable_iff_forall_not_surjective.mp corollary_8_3_4 f h.2⟩
abbrev NaturalRealStrictGap := remark_8_3_6

-- 214:71-74 State the continuum hypothesis, without assuming it.
def remark_8_3_6_hypothesis := ¬ ∃ T : Type, StrictlySmaller ℕ T ∧ StrictlySmaller T ℝ
abbrev NoIntermediateCardinal := remark_8_3_6_hypothesis

-- 215:9 Isolate membership of the last point and double the previous count.
theorem exercise_8_3_1_hint (n : ℕ) : Fintype.card (Set (Fin n)) = 2^n := by
  classical
  induction n with
  | zero => simp [Fintype.card_set]
  | succ n ih =>
    let split : Set (Option (Fin n)) ≃ Bool × Set (Fin n) :=
      { toFun := fun s => (decide (none ∈ s),{i | some i ∈ s})
        invFun := fun p => {i | match i with | none => p.1 = true | some j => j ∈ p.2}
        left_inv := by intro s; ext i; cases i <;> simp
        right_inv := by rintro ⟨b,s⟩; cases b <;> simp }
    let e : Set (Fin (n+1)) ≃ Set (Option (Fin n)) :=
      Equiv.arrowCongr (finSuccEquiv n) (Equiv.refl Prop)
    rw [Fintype.card_congr (e.trans split),Fintype.card_prod,Fintype.card_bool,ih,pow_succ,mul_comm]
abbrev PowerSetDoublingInduction := exercise_8_3_1_hint

-- 215:8-9 A set of size n has a finite power set of size two to n.
theorem exercise_8_3_1 {n : ℕ} (h : HasCardinality X n) :
    HasCardinality (Set X) (2^n) := by
  classical
  obtain ⟨fin,card⟩ := (CountIffFiniteAndCard _ _).mp h
  letI := Fintype.ofFinite X
  have e : X ≃ Fin n := Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using card)
  let d : Set X ≃ Set (Fin n) := Equiv.arrowCongr e (Equiv.refl Prop)
  exact (CountIffFiniteAndCard _ _).mpr ⟨inferInstance,by
    rw [Nat.card_eq_fintype_card,Fintype.card_congr d,exercise_8_3_1_hint]⟩
abbrev FinitePowerSetCount := @exercise_8_3_1

end Tao.Analysis1.Chapter08
