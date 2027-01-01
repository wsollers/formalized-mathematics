import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise

/-! Labeled preorders are counted from their restriction to all but two
points. Each new point is determined by its lower and upper sets, and the
two comparisons between the new points can then be chosen independently. -/

namespace Wilansky.TopologyForAnalysis.Chapter02.FinitePreorders

abbrev Rel (α : Type*) := α → α → Bool

/-- A preorder, antisymmetric as well when `strict` is true. -/
def Good {α : Type*} (strict : Bool) (r : Rel α) : Prop :=
  (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    (strict → ∀ x y, r x y → r y x → x = y)

instance {α : Type*} [Fintype α] [DecidableEq α] (strict : Bool) :
    DecidablePred (Good (α := α) strict) := fun _ => by unfold Good; infer_instance

def preorderCount (strict : Bool) (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  (Finset.univ.filter (Good (α := α) strict)).card

theorem preorderCount_congr (strict : Bool) {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    preorderCount strict α = preorderCount strict β := by
  refine Finset.card_bij' (fun r _ x y => r (e.symm x) (e.symm y))
    (fun r _ x y => r (e x) (e y)) ?_ ?_ ?_ ?_
  · intro r good
    obtain ⟨refl, trans, anti⟩ := (Finset.mem_filter.mp good).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => refl _, fun _ _ _ => trans _ _ _,
      fun h x y first second => e.symm.injective (anti h _ _ first second)⟩
  · intro r good
    obtain ⟨refl, trans, anti⟩ := (Finset.mem_filter.mp good).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => refl _, fun _ _ _ => trans _ _ _,
      fun h x y first second => e.injective (anti h _ _ first second)⟩
  · intro r _; funext x y; simp
  · intro r _; funext x y; simp

section Extension
variable {α : Type*}

/-- `low` and `up` are possible lower and upper sets of one added point. -/
def Fits (strict : Bool) (r : Rel α) (low up : α → Bool) : Prop :=
  (∀ x y, r x y → low y → low x) ∧ (∀ x y, up x → r x y → up y) ∧
    (∀ x y, low x → up y → r x y) ∧ (strict → ∀ x, low x → ¬ up x)

/-- Conditions on the value `below` of the comparison from the first added
point to the second. -/
def Link (low up low' up' : α → Bool) (below : Bool) : Prop :=
  (below → (∀ x, low x → low' x) ∧ ∀ x, up' x → up x) ∧
    (¬ below → ∀ x, up x → ¬ low' x)

def extend (r : Rel α) (low up low' up' : α → Bool) (p q : Bool) : Rel (Option (Option α))
  | some (some x), some (some y) => r x y
  | some (some x), some none => low x
  | some (some x), none => low' x
  | some none, some (some y) => up y
  | none, some (some y) => up' y
  | some none, none => p
  | none, some none => q
  | some none, some none => true
  | none, none => true

theorem good_extend (strict : Bool) (r : Rel α) (low up low' up' : α → Bool) (p q : Bool) :
    Good strict (extend r low up low' up' p q) ↔
      Good strict r ∧ Fits strict r low up ∧ Fits strict r low' up' ∧
        Link low up low' up' p ∧ Link low' up' low up q ∧ ¬ (strict ∧ p ∧ q) := by
  constructor
  · rintro ⟨refl, trans, anti⟩
    refine ⟨⟨fun x => refl (some (some x)), fun x y z => trans (some (some x)) (some (some y)) (some (some z)),
      fun h x y first second => by simpa using anti h (some (some x)) (some (some y)) first second⟩,
      ⟨fun x y first second => trans (some (some x)) (some (some y)) (some none) first second,
       fun x y first second => trans (some none) (some (some x)) (some (some y)) first second,
       fun x y first second => trans (some (some x)) (some none) (some (some y)) first second,
       fun h x first second => by simpa using anti h (some (some x)) (some none) first second⟩,
      ⟨fun x y first second => trans (some (some x)) (some (some y)) none first second,
       fun x y first second => trans none (some (some x)) (some (some y)) first second,
       fun x y first second => trans (some (some x)) none (some (some y)) first second,
       fun h x first second => by simpa using anti h (some (some x)) none first second⟩,
      ⟨fun h => ⟨fun x first => trans (some (some x)) (some none) none first h,
        fun x second => trans (some none) none (some (some x)) h second⟩,
       fun h x first second => h (trans (some none) (some (some x)) none first second)⟩,
      ⟨fun h => ⟨fun x first => trans (some (some x)) none (some none) first h,
        fun x second => trans none (some none) (some (some x)) h second⟩,
       fun h x first second => h (trans none (some (some x)) (some none) first second)⟩, ?_⟩
    rintro ⟨h, first, second⟩
    simpa using anti h (some none) none first second
  · rintro ⟨⟨refl, trans, anti⟩, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨p1, p2⟩, ⟨q1, q2⟩, proper⟩
    have pass : ∀ x, up x → low' x → p := fun x first second => by
      by_contra h; exact p2 h x first second
    have qass : ∀ x, up' x → low x → q := fun x first second => by
      by_contra h; exact q2 h x first second
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | _ | x)
      · rfl
      · rfl
      · exact refl x
    · rintro (_ | _ | x) (_ | _ | y) (_ | _ | z) first second
      all_goals first
        | rfl
        | exact first
        | exact second
        | exact trans _ _ _ first second
        | exact a1 _ _ first second
        | exact a2 _ _ first second
        | exact a3 _ _ first second
        | exact b1 _ _ first second
        | exact b2 _ _ first second
        | exact b3 _ _ first second
        | exact pass _ first second
        | exact qass _ first second
        | exact (p1 second).1 _ first
        | exact (p1 first).2 _ second
        | exact (q1 second).1 _ first
        | exact (q1 first).2 _ second
    · intro h
      rintro (_ | _ | x) (_ | _ | y) first second
      all_goals first
        | rfl
        | exact (proper ⟨h, first, second⟩).elim
        | exact (proper ⟨h, second, first⟩).elim
        | exact (a4 h _ first second).elim
        | exact (a4 h _ second first).elim
        | exact (b4 h _ first second).elim
        | exact (b4 h _ second first).elim
        | exact congrArg (some ∘ some) (anti h _ _ first second)

instance [Fintype α] [DecidableEq α] (strict : Bool) (r : Rel α) (low up : α → Bool) :
    Decidable (Fits strict r low up) := by unfold Fits; infer_instance
instance [Fintype α] [DecidableEq α] (low up low' up' : α → Bool) (p : Bool) :
    Decidable (Link low up low' up' p) := by unfold Link; infer_instance

end Extension

def bits (k : ℕ) (m : ℕ) : Fin k → Bool := fun i => m.testBit i

theorem bits_bijective (k : ℕ) :
    Function.Bijective (fun m : Fin (2 ^ k) => bits k m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun m n same => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_), by simp⟩
  by_cases h : i < k
  · exact congrFun same ⟨i, h⟩
  · have large : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)
    rw [Nat.testBit_lt_two_pow (m.isLt.trans_le large),
      Nat.testBit_lt_two_pow (n.isLt.trans_le large)]

abbrev Code (k : ℕ) := (Fin k → Fin (2 ^ k)) ×
  (Fin (2 ^ k) × Fin (2 ^ k)) × (Fin (2 ^ k) × Fin (2 ^ k)) × Bool × Bool

def decode {k : ℕ} (c : Code k) : Rel (Option (Option (Fin k))) :=
  extend (fun i => bits k (c.1 i)) (bits k c.2.1.1) (bits k c.2.1.2)
    (bits k c.2.2.1.1) (bits k c.2.2.1.2) c.2.2.2.1 c.2.2.2.2

theorem decode_injective (k : ℕ) : Function.Injective (decode (k := k)) := by
  rintro ⟨r, ⟨a, b⟩, ⟨c, d⟩, p, q⟩ ⟨r', ⟨a', b'⟩, ⟨c', d'⟩, p', q'⟩ same
  have val (x y) : decode (r, (a, b), (c, d), p, q) x y =
      decode (r', (a', b'), (c', d'), p', q') x y := congrFun (congrFun same x) y
  have inj := (bits_bijective k).1
  have hr : r = r' := funext fun i => inj (funext fun j => val (some (some i)) (some (some j)))
  have ha : a = a' := inj (funext fun i => val (some (some i)) (some none))
  have hb : b = b' := inj (funext fun i => val (some none) (some (some i)))
  have hc : c = c' := inj (funext fun i => val (some (some i)) none)
  have hd : d = d' := inj (funext fun i => val none (some (some i)))
  have hp : p = p' := val (some none) none
  have hq : q = q' := val none (some none)
  subst hr ha hb hc hd hp hq
  rfl

theorem decode_surjective {k : ℕ} (r : Rel (Option (Option (Fin k)))) (refl : ∀ x, r x x) :
    ∃ c, decode c = r := by
  have sur := (bits_bijective k).2
  choose rows hrows using fun i : Fin k => sur fun j => r (some (some i)) (some (some j))
  obtain ⟨a, ha⟩ := sur fun i => r (some (some i)) (some none)
  obtain ⟨b, hb⟩ := sur fun i => r (some none) (some (some i))
  obtain ⟨c, hc⟩ := sur fun i => r (some (some i)) none
  obtain ⟨d, hd⟩ := sur fun i => r none (some (some i))
  refine ⟨(rows, (a, b), (c, d), r (some none) none, r none (some none)), ?_⟩
  funext x y
  rcases x with _ | _ | x <;> rcases y with _ | _ | y
  · exact (refl none).symm
  · rfl
  · exact congrFun hd y
  · rfl
  · exact (refl (some none)).symm
  · exact congrFun hb y
  · exact congrFun hc x
  · exact congrFun ha x
  · exact congrFun (hrows x) y

def weight (strict a1 a0 b1 b0 : Bool) : ℕ :=
  (a1.toNat + a0.toNat) * (b1.toNat + b0.toNat) - (strict && a1 && b1).toNat

theorem preorderCount_eq_sum (strict : Bool) (k : ℕ) :
    preorderCount strict (Fin (k + 2)) =
      ∑ r : Fin k → Fin (2 ^ k), if Good strict (fun i => bits k (r i)) then
        ∑ a : Fin (2 ^ k) × Fin (2 ^ k), if Fits strict (fun i => bits k (r i)) (bits k a.1) (bits k a.2) then
          ∑ b : Fin (2 ^ k) × Fin (2 ^ k), if Fits strict (fun i => bits k (r i)) (bits k b.1) (bits k b.2) then
            weight strict
              (decide (Link (bits k a.1) (bits k a.2) (bits k b.1) (bits k b.2) true))
              (decide (Link (bits k a.1) (bits k a.2) (bits k b.1) (bits k b.2) false))
              (decide (Link (bits k b.1) (bits k b.2) (bits k a.1) (bits k a.2) true))
              (decide (Link (bits k b.1) (bits k b.2) (bits k a.1) (bits k a.2) false))
          else 0 else 0 else 0 := by
  have e : Fin (k + 2) ≃ Option (Option (Fin k)) :=
    (finSuccEquiv (k + 1)).trans (finSuccEquiv k).optionCongr
  rw [preorderCount_congr strict e]
  have transport : preorderCount strict (Option (Option (Fin k))) =
      (Finset.univ.filter fun c : Code k => Good strict (decode c)).card := by
    refine (Finset.card_bij (fun c _ => decode c) ?_ ?_ ?_).symm
    · intro c h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    · intro c _ d _ same
      exact decode_injective k same
    · intro r h
      have good := (Finset.mem_filter.mp h).2
      obtain ⟨c, rfl⟩ := decode_surjective r good.1
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩, rfl⟩
  rw [transport, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [decode, good_extend]
  by_cases hr : Good strict (fun i => bits k (r i))
  swap; · simp [hr]
  simp only [hr, true_and, if_true]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : Fits strict (fun i => bits k (r i)) (bits k a) (bits k b)
  swap; · simp [ha]
  simp only [ha, true_and, if_true]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hb : Fits strict (fun i => bits k (r i)) (bits k c) (bits k d)
  swap; · simp [hb]
  simp only [hb, true_and, if_true, Fintype.sum_bool]
  by_cases A1 : Link (bits k a) (bits k b) (bits k c) (bits k d) true <;>
  by_cases A0 : Link (bits k a) (bits k b) (bits k c) (bits k d) false <;>
  by_cases B1 : Link (bits k c) (bits k d) (bits k a) (bits k b) true <;>
  by_cases B0 : Link (bits k c) (bits k d) (bits k a) (bits k b) false <;>
  cases strict <;> simp [weight, A1, A0, B1, B0]

/-! The same sum on natural-number masks, arranged for kernel evaluation. -/

def sub (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a
def disj (a b : ℕ) : Bool := Nat.beq (Nat.land a b) 0

theorem sub_iff {k a : ℕ} (small : a < 2 ^ k) (b : ℕ) :
    sub a b = true ↔ ∀ i, bits k a i → bits k b i := by
  rw [sub, Nat.beq_eq]
  constructor
  · intro same i h
    have := congrArg (fun m => m.testBit i) same
    simp only [bits] at h ⊢
    change (a &&& b).testBit i = a.testBit i at this
    rw [Nat.testBit_and, h, Bool.true_and] at this
    exact this
  · intro h
    change a &&& b = a
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · have := h ⟨i, hi⟩
      simp only [bits] at this
      cases ha : a.testBit i <;> simp_all
    · rw [Nat.testBit_lt_two_pow (small.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))), Bool.false_and]

theorem disj_iff {k a : ℕ} (small : a < 2 ^ k) (b : ℕ) :
    disj a b = true ↔ ∀ i, bits k a i → ¬ bits k b i := by
  rw [disj, Nat.beq_eq]
  constructor
  · intro same i h h'
    have := congrArg (fun m => m.testBit i) same
    simp only [bits] at h h'
    change (a &&& b).testBit i = Nat.testBit 0 i at this
    rw [Nat.testBit_and, h, h', Nat.zero_testBit] at this
    exact Bool.noConfusion this
  · intro h
    change a &&& b = 0
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < k
    · have := h ⟨i, hi⟩
      simp only [bits] at this
      cases ha : a.testBit i <;> simp_all
    · rw [Nat.testBit_lt_two_pow (small.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))), Bool.false_and]

/-- `Nat.testBit` through operations the kernel evaluates natively. -/
def bit (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem bit_eq (m i : ℕ) : bit m i = m.testBit i := by
  rw [Bool.eq_iff_iff, bit, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  change (m >>> i) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- Transitivity and antisymmetry between two rows, each paired with its index. -/
def pairTest (strict : Bool) (x y : ℕ × ℕ) : Bool :=
  !bit x.2 y.1 || (sub y.2 x.2 && (!strict || Nat.beq x.1 y.1 || !bit y.2 x.1))

def goodMask (strict : Bool) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all fun x => bit x.2 x.1 && rows.all (pairTest strict x)

def lowMask (rows : List (ℕ × ℕ)) (a : ℕ) : Bool := rows.all fun x => disj x.2 a || bit a x.1
def upMask (rows : List (ℕ × ℕ)) (b : ℕ) : Bool := rows.all fun x => !bit b x.1 || sub x.2 b
def joinMask (strict : Bool) (rows : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  (!strict || disj a b) && rows.all fun x => !bit a x.1 || sub b x.2

def fitsMask (strict : Bool) (rows : List (ℕ × ℕ)) (a : ℕ × ℕ) : Bool :=
  lowMask rows a.1 && (upMask rows a.2 && joinMask strict rows a.1 a.2)

def linkMask (a b : ℕ × ℕ) : ℕ :=
  (sub a.1 b.1 && sub b.2 a.2).toNat + (disj a.2 b.1).toNat

def weightMask (strict : Bool) (a b : ℕ × ℕ) : ℕ :=
  linkMask a b * linkMask b a - (strict && (sub a.1 b.1 && sub b.2 a.2) &&
    (sub b.1 a.1 && sub a.2 b.2)).toNat

def rowList {k : ℕ} (r : Fin k → ℕ) : List (ℕ × ℕ) := (List.finRange k).map fun i => (i.val, r i)

theorem goodMask_iff (strict : Bool) {k : ℕ} (r : Fin k → Fin (2 ^ k)) :
    goodMask strict (rowList fun i => (r i).val) = true ↔ Good strict (fun i => bits k (r i)) := by
  simp only [goodMask, pairTest, bit_eq, rowList, List.all_map, List.all_eq_true,
    List.mem_finRange, true_imp_iff, Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq,
    sub_iff (r _).isLt, Good]
  constructor
  · intro h
    refine ⟨fun x => (h x).1, fun x y z first second => ?_, fun s x y first second => ?_⟩
    · rcases (h x).2 y with no | ⟨yes, _⟩
      · simp [bits, no] at first
      · exact yes z second
    · rcases (h x).2 y with no | ⟨_, (no | same) | no⟩
      · simp [bits, no] at first
      · simp [s] at no
      · exact Fin.ext same
      · simp [bits, no] at second
  · rintro ⟨refl, trans, anti⟩ x
    refine ⟨refl x, fun y => ?_⟩
    cases h : (r x).val.testBit y with
    | false => exact .inl rfl
    | true =>
      refine .inr ⟨fun z second => trans x y z h second, ?_⟩
      cases strict with
      | false => exact .inl (.inl rfl)
      | true =>
        cases h' : (r y).val.testBit x with
        | false => exact .inr rfl
        | true => exact .inl (.inr (congrArg Fin.val (anti rfl x y h h')))

theorem fitsMask_iff (strict : Bool) {k : ℕ} (r : Fin k → Fin (2 ^ k)) (a b : Fin (2 ^ k)) :
    fitsMask strict (rowList fun i => (r i).val) (a.val, b.val) = true ↔
      Fits strict (fun i => bits k (r i)) (bits k a) (bits k b) := by
  simp only [fitsMask, lowMask, upMask, joinMask, bit_eq, rowList, List.all_map, List.all_eq_true,
    List.mem_finRange, true_imp_iff, Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', sub_iff (r _).isLt, sub_iff b.isLt, disj_iff (r _).isLt, disj_iff a.isLt, Fits]
  constructor
  · rintro ⟨low, up, proper, join⟩
    refine ⟨fun x y rel lower => ?_, fun x y upper rel => ?_, fun x y lower upper => ?_, fun s => ?_⟩
    · exact (low x).resolve_left fun no => no y rel lower
    · rcases up x with no | yes
      · simp [bits, no] at upper
      · exact yes y rel
    · rcases join x with no | yes
      · simp [bits, no] at lower
      · exact yes y upper
    · exact proper.resolve_left (by simp [s])
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x => ?_, fun x => ?_, ?_, fun x => ?_⟩
    · by_cases low : a.val.testBit x
      · exact .inr low
      · exact .inl fun y rel low' => low (h1 x y rel low')
    · cases up : b.val.testBit x with
      | false => exact .inl rfl
      | true => exact .inr fun y rel => h2 x y up rel
    · cases strict with
      | false => exact .inl rfl
      | true => exact .inr (h4 rfl)
    · cases low : a.val.testBit x with
      | false => exact .inl rfl
      | true => exact .inr fun y up => h3 x y low up

theorem link_true_iff {k : ℕ} (a b c d : Fin (2 ^ k)) :
    decide (Link (bits k a) (bits k b) (bits k c) (bits k d) true) =
      (sub a.val c.val && sub d.val b.val) := by
  rw [Bool.eq_iff_iff]
  simp [Link, sub_iff a.isLt, sub_iff d.isLt]

theorem link_false_iff {k : ℕ} (a b c d : Fin (2 ^ k)) :
    decide (Link (bits k a) (bits k b) (bits k c) (bits k d) false) = disj b.val c.val := by
  rw [Bool.eq_iff_iff]
  simp [Link, disj_iff b.isLt]

def sumList {β : Type*} (f : β → ℕ) : List β → ℕ
  | [] => 0
  | x :: l => f x + sumList f l

def candidates (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (masks.flatMap fun a => masks.map fun b => (a, b)).filter (fitsMask strict rows)

def extensions (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  sumList (fun a => sumList (weightMask strict a) (candidates strict masks rows))
    (candidates strict masks rows)

theorem sumList_filter {β : Type*} (p : β → Bool) (f : β → ℕ) (l : List β) :
    sumList f (l.filter p) = sumList (fun x => if p x then f x else 0) l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [sumList, h, ih]

theorem sumList_append {β : Type*} (f : β → ℕ) (l m : List β) :
    sumList f (l ++ m) = sumList f l + sumList f m := by
  induction l with
  | nil => simp [sumList]
  | cons x l ih => simp [sumList, ih, add_assoc]

theorem sumList_map {β γ : Type*} (f : γ → ℕ) (g : β → γ) (l : List β) :
    sumList f (l.map g) = sumList (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sumList, ih]

theorem sumList_pairs (f : ℕ × ℕ → ℕ) (l m : List ℕ) :
    sumList f (l.flatMap fun a => m.map fun b => (a, b)) =
      sumList (fun a => sumList (fun b => f (a, b)) m) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sumList, List.flatMap_cons, sumList_append, sumList_map, ih]

/-- A literal list of all masks below `2 ^ k`. -/
def Lists (k : ℕ) (masks : List ℕ) : Prop :=
  ∀ f : ℕ → ℕ, sumList f masks = ∑ m : Fin (2 ^ k), f m

theorem sumList_candidates {k : ℕ} {masks : List ℕ} (all : Lists k masks) (strict : Bool)
    (r : Fin k → Fin (2 ^ k)) (f : ℕ × ℕ → ℕ) :
    sumList f (candidates strict masks (rowList fun i => (r i).val)) =
      ∑ a : Fin (2 ^ k) × Fin (2 ^ k),
        if Fits strict (fun i => bits k (r i)) (bits k a.1) (bits k a.2)
        then f (a.1.val, a.2.val) else 0 := by
  rw [candidates, sumList_filter, sumList_pairs, all, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [all]
  exact Finset.sum_congr rfl fun b _ => if_congr (fitsMask_iff strict r a b) rfl rfl

theorem preorderCount_eq_masks (strict : Bool) {k : ℕ} {masks : List ℕ} (all : Lists k masks) :
    preorderCount strict (Fin (k + 2)) = ∑ r : Fin k → Fin (2 ^ k),
      if goodMask strict (rowList fun i => (r i).val) then
        extensions strict masks (rowList fun i => (r i).val) else 0 := by
  rw [preorderCount_eq_sum]
  refine Finset.sum_congr rfl fun r _ => (if_congr (goodMask_iff strict r) ?_ rfl).symm
  rw [extensions, sumList_candidates all]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [sumList_candidates all]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [weight, weightMask, linkMask, link_true_iff, link_false_iff]

theorem sum_functions {k : ℕ} {β : Type*} [Fintype β] (g : (Fin (k + 1) → β) → ℕ) :
    ∑ r, g r = ∑ b, ∑ r : Fin k → β, g (Fin.cons b r) := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp g, Fintype.sum_prod_type]
  rfl

/-- Enumerate the remaining rows, keeping only reflexive ones. -/
def countRows (strict : Bool) (masks : List ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | 0, _, rows => bif goodMask strict rows then extensions strict masks rows else 0
  | left + 1, i, rows => sumList (fun m => bif bit m i then
      countRows strict masks left (i + 1) (rows ++ [(i, m)]) else 0) masks

theorem goodMask_refl {strict : Bool} {rows : List (ℕ × ℕ)} (good : goodMask strict rows = true)
    {x : ℕ × ℕ} (member : x ∈ rows) : x.2.testBit x.1 = true :=
  bit_eq _ _ ▸ (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp good x member).1

theorem countRows_eq (strict : Bool) {k : ℕ} {masks : List ℕ} (all : Lists k masks) :
    ∀ (left i : ℕ) (rows : List (ℕ × ℕ)), countRows strict masks left i rows =
      ∑ r : Fin left → Fin (2 ^ k),
        bif goodMask strict (rows ++ (List.finRange left).map fun j => (i + j.val, (r j).val)) then
          extensions strict masks (rows ++ (List.finRange left).map fun j => (i + j.val, (r j).val))
        else 0 := by
  intro left
  induction left with
  | zero => intro i rows; simp [countRows]
  | succ left ih =>
    intro i rows
    rw [countRows, all, sum_functions]
    refine Finset.sum_congr rfl fun m _ => ?_
    have shape (r : Fin left → Fin (2 ^ k)) :
        rows ++ (List.finRange (left + 1)).map (fun j => (i + j.val,
          ((Fin.cons m r : Fin (left + 1) → Fin (2 ^ k)) j).val)) =
        rows ++ [(i, m.val)] ++ (List.finRange left).map fun j => (i + 1 + j.val, (r j).val) := by
      simp [List.finRange_succ, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    simp only [shape, bit_eq]
    cases h : m.val.testBit i with
    | true => simp only [cond_true]; exact ih _ _
    | false =>
      simp only [cond_false]
      refine (Finset.sum_eq_zero fun r _ => ?_).symm
      cases good : goodMask strict (rows ++ [(i, m.val)] ++
          (List.finRange left).map fun j => (i + 1 + j.val, (r j).val)) with
      | false => rfl
      | true =>
        have := goodMask_refl good (x := (i, m.val)) (by simp)
        simp [h] at this

theorem preorderCount_eq_countRows (strict : Bool) {k : ℕ} {masks : List ℕ}
    (all : Lists k masks) :
    preorderCount strict (Fin (k + 2)) = countRows strict masks k 0 [] := by
  rw [preorderCount_eq_masks strict all, countRows_eq strict all]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [List.nil_append, Nat.zero_add]
  cases h : goodMask strict (rowList fun i => (r i).val) <;>
    simp only [rowList] at h ⊢ <;> simp [h]

/-! Faster evaluation: rows are tested as they are added, lower and upper
sets are filtered separately, and the symmetric double sum is halved. -/

theorem goodMask_prefix {strict : Bool} {rows more : List (ℕ × ℕ)}
    (good : goodMask strict (rows ++ more) = true) : goodMask strict rows = true := by
  simp only [goodMask, List.all_eq_true, Bool.and_eq_true] at good ⊢
  exact fun x member => ⟨(good x (List.mem_append_left _ member)).1,
    fun y other => (good x (List.mem_append_left _ member)).2 y (List.mem_append_left _ other)⟩

theorem pairTest_self (strict : Bool) (x : ℕ × ℕ) : pairTest strict x x = true := by
  have same : sub x.2 x.2 = true := by rw [sub, Nat.beq_eq]; exact Nat.and_self _
  simp [pairTest, same]

theorem goodMask_snoc (strict : Bool) (rows : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    goodMask strict (rows ++ [x]) = (goodMask strict rows && (bit x.2 x.1 &&
      rows.all fun y => pairTest strict x y && pairTest strict y x)) := by
  rw [Bool.eq_iff_iff]
  simp only [goodMask, List.all_eq_true, Bool.and_eq_true, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun y hy => ⟨(h y (.inl hy)).1, fun z hz => (h y (.inl hy)).2 z (.inl hz)⟩,
      (h x (.inr rfl)).1, fun y hy => ⟨(h x (.inr rfl)).2 y (.inl hy), (h y (.inl hy)).2 x (.inr rfl)⟩⟩
  · rintro ⟨old, self, cross⟩ y (hy | rfl)
    · refine ⟨(old y hy).1, ?_⟩
      rintro z (hz | rfl)
      · exact (old y hy).2 z hz
      · exact (cross y hy).2
    · refine ⟨self, ?_⟩
      rintro z (hz | rfl)
      · exact (cross z hz).1
      · exact pairTest_self _ _

theorem countRows_bad {strict : Bool} {masks : List ℕ} :
    ∀ (left i : ℕ) (rows : List (ℕ × ℕ)), goodMask strict rows = false →
      countRows strict masks left i rows = 0 := by
  intro left
  induction left with
  | zero => intro i rows bad; simp [countRows, bad]
  | succ left ih =>
    intro i rows bad
    have zero : ∀ l : List ℕ, sumList (fun m => bif bit m i then
        countRows strict masks left (i + 1) (rows ++ [(i, m)]) else 0) l = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons m l step =>
        rw [sumList, step, ih _ _ (by
          cases h : goodMask strict (rows ++ [(i, m)]) with
          | false => rfl
          | true => rw [goodMask_prefix h] at bad; exact bad)]
        cases bit m i <;> rfl
    exact zero masks

/-- `1` when `a` is a submask of `b`. -/
def hit (a b : ℕ) : ℕ := Nat.sub 1 (Nat.sub a (Nat.land a b))
/-- `1` when `a` and `b` are disjoint. -/
def miss (a b : ℕ) : ℕ := Nat.sub 1 (Nat.land a b)

theorem hit_eq (a b : ℕ) : hit a b = (sub a b).toNat := by
  have small : a &&& b ≤ a := Nat.and_le_left
  change 1 - (a - (a &&& b)) = (Nat.beq (a &&& b) a).toNat
  cases h : Nat.beq (a &&& b) a with
  | true => rw [Nat.eq_of_beq_eq_true h]; simp
  | false => have := Nat.ne_of_beq_eq_false h; simp only [Bool.toNat_false]; omega

theorem miss_eq (a b : ℕ) : miss a b = (disj a b).toNat := by
  change 1 - (a &&& b) = (Nat.beq (a &&& b) 0).toNat
  cases h : Nat.beq (a &&& b) 0 with
  | true => rw [Nat.eq_of_beq_eq_true h]; rfl
  | false => have := Nat.ne_of_beq_eq_false h; simp only [Bool.toNat_false]; omega

def fastWeight (strict : ℕ) (a b : ℕ × ℕ) : ℕ :=
  Nat.sub (Nat.mul (Nat.add (Nat.mul (hit a.1 b.1) (hit b.2 a.2)) (miss a.2 b.1))
      (Nat.add (Nat.mul (hit b.1 a.1) (hit a.2 b.2)) (miss b.2 a.1)))
    (Nat.mul strict (Nat.mul (Nat.mul (hit a.1 b.1) (hit b.2 a.2))
      (Nat.mul (hit b.1 a.1) (hit a.2 b.2))))

theorem and_toNat (p q : Bool) : (p && q).toNat = p.toNat * q.toNat := by
  cases p <;> cases q <;> rfl

theorem fastWeight_eq (strict : Bool) (a b : ℕ × ℕ) :
    fastWeight strict.toNat a b = weightMask strict a b := by
  simp only [fastWeight, weightMask, linkMask, hit_eq, miss_eq, and_toNat]
  rw [Nat.mul_assoc strict.toNat]
  rfl

theorem fastWeight_comm (strict : ℕ) (a b : ℕ × ℕ) :
    fastWeight strict a b = fastWeight strict b a := by
  have swap (p q r s : ℕ) : (p + q) * (r + s) - strict * (p * r) =
      (r + s) * (p + q) - strict * (r * p) := by rw [Nat.mul_comm (p + q), Nat.mul_comm p r]
  exact swap _ _ _ _

def pairSum (w : ℕ × ℕ → ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => Nat.add (Nat.add (w x x) (Nat.mul 2 (sumList (w x) l))) (pairSum w l)

theorem sumList_add {β : Type*} (f g : β → ℕ) (l : List β) :
    sumList (fun x => f x + g x) l = sumList f l + sumList g l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sumList, ih]; omega

theorem pairSum_eq {w : ℕ × ℕ → ℕ × ℕ → ℕ} (comm : ∀ a b, w a b = w b a)
    (l : List (ℕ × ℕ)) : pairSum w l = sumList (fun a => sumList (w a) l) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have flip : sumList (fun a => w a x) l = sumList (w x) l := by simp only [comm _ x]
    simp only [sumList, sumList_add, flip, ← ih]
    change w x x + 2 * sumList (w x) l + pairSum w l = _
    omega

def fastCandidates (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (masks.filter (lowMask rows)).flatMap fun a =>
    ((masks.filter (upMask rows)).filter (joinMask strict rows a)).map fun b => (a, b)

theorem sumList_flatMap {β γ : Type*} (f : γ → ℕ) (g : β → List γ) (l : List β) :
    sumList f (l.flatMap g) = sumList (fun x => sumList f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sumList, List.flatMap_cons, sumList_append, ih]

theorem sumList_zero {β : Type*} (l : List β) : sumList (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sumList, ih]

theorem sumList_fastCandidates (strict : Bool) (masks : List ℕ) (rows : List (ℕ × ℕ))
    (f : ℕ × ℕ → ℕ) :
    sumList f (fastCandidates strict masks rows) = sumList f (candidates strict masks rows) := by
  rw [fastCandidates, candidates, sumList_flatMap, sumList_filter, sumList_filter, sumList_pairs]
  congr 1
  funext a
  simp only [sumList_map, sumList_filter, fitsMask]
  by_cases low : lowMask rows a = true
  · simp only [low, if_true, Bool.true_and]
    congr 1
    funext b
    by_cases up : upMask rows b = true <;> simp [up]
  · simp [low, sumList_zero]

def fastRows (strict : Bool) (masks : List ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | 0, _, rows => pairSum (fastWeight strict.toNat) (fastCandidates strict masks rows)
  | left + 1, i, rows => sumList (fun m => bif bit m i && rows.all fun y =>
      pairTest strict (i, m) y && pairTest strict y (i, m) then
        fastRows strict masks left (i + 1) (rows ++ [(i, m)]) else 0) masks

theorem fastRows_eq (strict : Bool) (masks : List ℕ) :
    ∀ (left i : ℕ) (rows : List (ℕ × ℕ)), goodMask strict rows = true →
      fastRows strict masks left i rows = countRows strict masks left i rows := by
  intro left
  induction left with
  | zero =>
    intro i rows good
    rw [fastRows, countRows, good, cond_true, pairSum_eq (fastWeight_comm _), extensions,
      sumList_fastCandidates]
    congr 1
    funext a
    rw [sumList_fastCandidates]
    congr 1
    funext b
    exact fastWeight_eq strict a b
  | succ left ih =>
    intro i rows good
    rw [fastRows, countRows]
    congr 1
    funext m
    have step := goodMask_snoc strict rows (i, m)
    rw [good, Bool.true_and] at step
    rw [← step]
    cases next : goodMask strict (rows ++ [(i, m)]) with
    | true =>
      rw [next] at step
      rw [((Bool.and_eq_true _ _).mp step.symm).1, cond_true, cond_true, ih _ _ next]
    | false =>
      rw [countRows_bad _ _ _ next]
      cases bit m i <;> rfl

theorem preorderCount_eq_fastRows (strict : Bool) {k : ℕ} {masks : List ℕ}
    (all : Lists k masks) :
    preorderCount strict (Fin (k + 2)) = fastRows strict masks k 0 [] :=
  (preorderCount_eq_countRows strict all).trans (fastRows_eq strict masks k 0 [] rfl).symm

theorem lists_three : Lists 3 [0, 1, 2, 3, 4, 5, 6, 7] := by
  intro f
  simp [sumList, Fin.sum_univ_succ]

theorem lists_four : Lists 4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
  intro f
  simp [sumList, Fin.sum_univ_succ]

theorem preorders_five : preorderCount false (Fin 5) = 6942 := by
  rw [preorderCount_eq_fastRows false lists_three]
  decide +kernel

theorem partialOrders_five : preorderCount true (Fin 5) = 4231 := by
  rw [preorderCount_eq_fastRows true lists_three]
  decide +kernel

theorem preorders_six : preorderCount false (Fin 6) = 209527 := by
  rw [preorderCount_eq_fastRows false lists_four]
  decide +kernel

theorem partialOrders_six : preorderCount true (Fin 6) = 130023 := by
  rw [preorderCount_eq_fastRows true lists_four]
  decide +kernel

end Wilansky.TopologyForAnalysis.Chapter02.FinitePreorders
