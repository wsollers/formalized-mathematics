import Zorich.MathematicalAnalysis1.Chapter02.SetCodes
import Mathlib.Data.Real.Basic

namespace Zorich.MathematicalAnalysis1.Chapter02.SetPrinciples
noncomputable section

variable {S : Type*} (U : SetPrinciples S)

-- As on PDF 50, start with the empty set and adjoin the set itself.
def empty : S := U.infinity.choose_spec.choose

theorem empty_has_no_members (x : S) : ¬U.mem x U.empty :=
  U.infinity.choose_spec.choose_spec.1 x

def successor (x : S) := U.join x (U.two x x)

theorem mem_successor {t x : S} : U.mem t (U.successor x) ↔ t = x ∨ U.mem t x := by
  rw [successor, U.mem_join, U.mem_two, or_self, or_comm]

def InductiveSet (I : S) :=
  U.mem U.empty I ∧ ∀ x, U.mem x I → U.mem (U.successor x) I

theorem infinity_witness : U.InductiveSet U.infinity.choose := by
  obtain ⟨_, initial, closed⟩ := U.infinity.choose_spec.choose_spec
  refine ⟨initial, fun x hx => ?_⟩
  obtain ⟨y, inside, description⟩ := closed x hx
  have same : U.successor x = y := U.ext fun _ => U.mem_successor.trans (description _).symm
  rwa [same]

def numeral : ℕ → S
  | 0 => U.empty
  | n+1 => U.successor (numeral n)

private theorem transitive_numeral (n : ℕ) :
    (∀ a, U.mem a (U.numeral n) → ∀ b, U.mem b a → U.mem b (U.numeral n)) ∧
      ¬ U.mem (U.numeral n) (U.numeral n) := by
  induction n with
  | zero => exact ⟨fun a ha => (U.empty_has_no_members a ha).elim, U.empty_has_no_members _⟩
  | succ n previous =>
    rw [numeral]
    constructor
    · intro a ha b hb
      apply U.mem_successor.mpr
      right
      rcases U.mem_successor.mp ha with rfl | smaller
      · exact hb
      exact previous.1 a smaller b hb
    intro loop
    have belongs : U.mem (U.numeral n) (U.successor (U.numeral n)) :=
      U.mem_successor.mpr (Or.inl rfl)
    apply previous.2
    rcases U.mem_successor.mp loop with equal | inside
    · rwa [equal] at belongs
    exact previous.1 _ inside _ belongs

private theorem earlier {i j : ℕ} (less : i < j) : U.mem (U.numeral i) (U.numeral j) := by
  induction j with
  | zero => omega
  | succ j previous =>
    rw [numeral, U.mem_successor]
    rcases (Nat.le_of_lt_succ less).eq_or_lt with rfl | smaller
    · exact Or.inl rfl
    exact Or.inr (previous smaller)

-- The carrier is the intersection of all inductive sets taken
-- inside the witness to infinity. Its elements are exactly the numerals.
def naturals : U.Coding ℕ where
  carrier := U.separate U.infinity.choose (fun x => ∀ I, U.InductiveSet I → U.mem x I)
  code := U.numeral
  injective := by
    have different {i j : ℕ} (lt : i < j) : U.numeral i ≠ U.numeral j := by
      intro same
      have inside := U.earlier lt
      rw [same] at inside
      exact (U.transitive_numeral j).2 inside
    intro i j equal
    exact le_antisymm (not_lt.mp fun lt => different lt equal.symm)
      (not_lt.mp fun lt => different lt equal)
  members v := by
    have inEvery (n : ℕ) (I : S) (closed : U.InductiveSet I) : U.mem (U.numeral n) I := by
      induction n with
      | zero => exact closed.1
      | succ n previous => exact closed.2 _ previous
    rw [U.mem_separate]
    constructor
    · rintro ⟨_, all⟩
      let N := U.separate U.infinity.choose (fun x => ∃ n, U.numeral n = x)
      have closed : U.InductiveSet N := by
        refine ⟨U.mem_separate.mpr ⟨U.infinity_witness.1, 0, rfl⟩, ?_⟩
        intro x hx
        obtain ⟨inside, n, rfl⟩ := U.mem_separate.mp hx
        exact U.mem_separate.mpr ⟨U.infinity_witness.2 _ inside, n+1, rfl⟩
      exact (U.mem_separate.mp (all N closed)).2
    rintro ⟨n, rfl⟩
    exact ⟨inEvery n _ U.infinity_witness, inEvery n⟩

-- A canonical fraction is the difference of two natural numbers
-- divided by a positive natural number, stored as a nested pair.
def fraction (q : ℚ) : (ℕ × ℕ) × ℕ := ((q.num.toNat, (-q.num).toNat), q.den)

private theorem fraction_injective : Function.Injective fraction := by
  intro a b same
  simp only [fraction, Prod.mk.injEq] at same
  apply Rat.ext
  · omega
  exact same.2

def rationals : U.Coding ℚ :=
  ((U.naturals.product U.naturals).product U.naturals).restrict fraction fraction_injective

-- Use the rational Cauchy construction of the reals. Each sequence
-- is represented by its graph, a subset of N × Q.
def rationalGraph (s : CauSeq ℚ abs) : Set (ℕ × ℚ) := {p | s p.1 = p.2}

private theorem graph_injective : Function.Injective rationalGraph := by
  intro s t same
  apply CauSeq.ext
  intro n
  exact (Set.ext_iff.mp same (n, t n)).mpr rfl

def sequences : U.Coding (CauSeq ℚ abs) :=
  (U.naturals.product U.rationals).subsets.restrict rationalGraph graph_injective

theorem sequence_entry (s : CauSeq ℚ abs) (n : ℕ) (q : ℚ) :
    U.mem (U.pair (U.naturals.code n) (U.rationals.code q)) (U.sequences.code s) ↔ s n = q :=
  (U.naturals.product U.rationals).mem_collect_code (rationalGraph s) (n, q)

-- The set representing a real consists of all graphs equivalent
-- to a representative. No sequence is singled out from its class.
def representativeClass (x : ℝ) : Set (CauSeq ℚ abs) := {s | Real.mk s = x}

private theorem class_injective : Function.Injective representativeClass := by
  intro x y same
  induction x using Real.ind_mk with
  | _ s => exact (Set.ext_iff.mp same s).mp rfl

def reals : U.Coding ℝ :=
  U.sequences.subsets.restrict representativeClass class_injective

theorem class_member (s t : CauSeq ℚ abs) :
    U.mem (U.sequences.code s) (U.reals.code (Real.mk t)) ↔ s ≈ t :=
  (U.sequences.mem_collect_code (representativeClass (Real.mk t)) s).trans Real.mk_eq

theorem real_carrier (x : S) :
    U.mem x U.reals.carrier ↔ ∃ t : CauSeq ℚ abs, U.reals.code (Real.mk t) = x := by
  rw [U.reals.members]
  constructor
  · rintro ⟨r, rfl⟩
    induction r using Real.ind_mk with
    | _ t => exact ⟨t, rfl⟩
  exact fun ⟨t, equal⟩ => ⟨Real.mk t, equal⟩

end
end Zorich.MathematicalAnalysis1.Chapter02.SetPrinciples
