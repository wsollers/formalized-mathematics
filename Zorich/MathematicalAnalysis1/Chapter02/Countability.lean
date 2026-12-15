import Mathlib.Algebra.Polynomial.Cardinal
import Zorich.MathematicalAnalysis1.Chapter02.Completeness
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.OrderIsoNat

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Cardinal Function
open scoped Cardinal

-- 95:22-23 definition BookCountable | Countable means equinumerous with the positive naturals, not merely injectable into them.
abbrev definition_2_4_1 (X : Type*) := Nonempty (Denumerable X)

-- 95:22-25 claim DenumerableBridge | The precise set predicate is at most countable and infinite.
theorem p095_l22 {X : Type*} (S : Set X) :
    (definition_2_4_1 S ↔ #S = ℵ₀) ∧ (definition_2_4_1 S ↔ S.Countable ∧ S.Infinite) :=
  ⟨denumerable_iff,countable_infinite_iff_nonempty_denumerable.symm⟩

-- 95:24-25 proposition InfiniteSubsetCountable | Restriction to an infinite subset preserves denumerability.
theorem proposition_2_4_a {X : Type*} {S T : Set X} (h : T ⊆ S)
    (p : definition_2_4_1 S) (q : T.Infinite) : definition_2_4_1 T :=
  (p095_l22 T).2.mpr ⟨((p095_l22 S).2.mp p).1.mono h,q⟩

-- 95:28-96:6 claim IncreasingEnumeration | The increasing enumeration of an infinite set of natural numbers is onto.
def p095_l28 (S : Set ℕ) (h : S.Infinite) : ℕ ≃o S := by
  letI := infinite_coe_iff.mpr h
  exact Nat.Subtype.orderIsoOfNat S

-- 95:26-27 counterexample EmptyFamily | The union indexed by the empty finite set has no natural-number enumeration by a bijection.
theorem proposition_2_4_b_obstruction :
    (∀ i : Empty, definition_2_4_1 (univ : Set ℕ)) ∧
    ¬ definition_2_4_1 (⋃ _ : Empty, (univ : Set ℕ)) := by
  refine ⟨fun i => i.elim,fun h => ?_⟩
  have k := ((p095_l22 _).2.mp h).2
  simpa using k

-- 95:26-96:29 proposition CountableUnionNonempty | A nonempty at-most-countable family of denumerable sets has denumerable union.
theorem proposition_2_4_b_corrected {X ι : Type*} [Countable ι] [Nonempty ι] (S : ι → Set X)
    (h : ∀ i, definition_2_4_1 (S i)) : definition_2_4_1 (⋃ i, S i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have t := fun j => (p095_l22 _).2.mp (h j)
  exact (p095_l22 _).2.mpr ⟨countable_iUnion fun j => (t j).1,
    (t i).2.mono (subset_iUnion S i)⟩

def triangle (d : ℕ) := d*(d+1)/2

lemma triangleStep (d : ℕ) : triangle (d+1) = triangle d+d+1 := by
  simpa [triangle,Nat.mul_comm,Nat.add_assoc] using Nat.triangle_succ (d+1)

def diagonal (z : ℕ × ℕ) := triangle (z.1+z.2)+z.1

-- 96:19-28 claim DiagonalEnumeration | Removing the one-based offsets gives the triangular number of the diagonal plus its first coordinate.
theorem p096_l19 : Bijective diagonal ∧ ∀ m n : ℕ,
    diagonal (m,n)+1 = ((m+1)+(n+1)-2)*((m+1)+(n+1)-1)/2+(m+1) := by
  have mono : StrictMono triangle :=
    strictMono_nat_of_lt_succ fun n => by rw [triangleStep]; omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    change triangle (a+b)+a = triangle (c+d)+c at h
    rcases lt_trichotomy (a+b) (c+d) with k|k|k
    · have t := mono.monotone (Nat.succ_le_of_lt k)
      rw [triangleStep] at t
      omega
    · rw [k] at h; congr <;> omega
    · have t := mono.monotone (Nat.succ_le_of_lt k)
      rw [triangleStep] at t
      omega
  · intro x
    have h : ∃ n : ℕ, x < triangle (n+1) :=
      ⟨x,by rw [triangleStep]; omega⟩
    let d := Nat.find h
    have r : x < triangle (d+1) := Nat.find_spec h
    have l : triangle d ≤ x := by
      cases e : d with
      | zero => simp [triangle]
      | succ i => exact not_lt.mp (Nat.find_min h (show i < d by omega))
    rw [triangleStep] at r
    refine ⟨(x-triangle d,d-(x-triangle d)),?_⟩
    dsimp [diagonal]
    rw [show x-triangle d+(d-(x-triangle d)) = d by omega]
    omega
  · intro m n
    dsimp [diagonal,triangle]
    rw [show m+1+(n+1)-2 = m+n by omega]
    ac_rfl

-- 96:30-32 definition AtMostCountable | Finite or denumerable is equivalent to the usual cardinal upper bound.
theorem p096_l30 {X : Type*} (S : Set X) :
    (S.Countable ↔ S.Finite ∨ definition_2_4_1 S) ∧ (S.Countable ↔ #S ≤ ℵ₀) := by
  rw [(p095_l22 S).2]
  exact ⟨⟨fun h => (S.finite_or_infinite).imp id fun t => ⟨h,t⟩,
    fun h => h.elim (·.countable) (·.1)⟩,le_aleph0_iff_set_countable.symm⟩

-- 96:33-34 claim SmallUnion | Empty and finite constituents are allowed under the weaker conclusion.
theorem p096_l33 {X ι : Type*} [Countable ι] {S : ι → Set X}
    (h : ∀ i, (S i).Countable) : (⋃ i, S i).Countable := countable_iUnion h

-- 96:36-36 corollary IntegerCardinality | The integers are denumerable.
theorem corollary_2_4_1_1 : #ℤ = #ℕ := mk_int.trans mk_nat.symm

-- 96:37-38 corollary CountableProduct | Natural pairs and all products of two denumerable sets are denumerable.
theorem corollary_2_4_1_2 (X Y : Type*) (a : definition_2_4_1 X) (b : definition_2_4_1 Y) :
    #(ℕ × ℕ) = #ℕ ∧ definition_2_4_1 (X × Y) := by
  refine ⟨mk_congr (Equiv.ofBijective diagonal p096_l19.1),?_⟩
  obtain ⟨i⟩ := a
  obtain ⟨j⟩ := b
  letI := i
  letI := j
  exact denumerable_iff.mpr (mk_eq_aleph0 _)

-- 96:39-47 corollary RationalCardinality | Rational numbers are denumerable.
theorem corollary_2_4_1_3 : #ℚ = #ℕ := (mk_eq_aleph0 _).trans mk_nat.symm

-- 96:49-97:9 claim RationalCoefficientLists | Positive-length coefficient lists are denumerable; the polynomial ring is countable and each nonzero polynomial has finitely many real roots.
theorem p096_l49 (n : ℕ) (p : Polynomial ℚ) :
    #(Fin (n+1) → ℚ) = ℵ₀ ∧ Countable (Polynomial ℚ) ∧ (p.rootSet ℝ).Finite := by
  letI : Infinite (Fin (n+1) → ℚ) :=
    Infinite.of_injective (fun q : ℚ => fun _ : Fin (n+1) => q) (fun _ _ e => congrFun e 0)
  exact ⟨mk_eq_aleph0 _,(mk_le_aleph0_iff.mp (by simp [Polynomial.cardinalMk_eq_max])),p.rootSet_finite ℝ⟩

-- 96:48-97:10 corollary AlgebraicCardinality | The real algebraic numbers have cardinality aleph-null.
theorem corollary_2_4_1_4 : #{x : ℝ | IsAlgebraic ℚ x} = ℵ₀ :=
  Algebraic.cardinalMk_of_countable_of_charZero ℚ ℝ

-- 97:12-13 definition Continuum | The continuum is the cardinality of the reals.
theorem definition_2_4_2 : #ℝ = 𝔠 := mk_real

-- 97:14-16 theorem CantorReals | The reals strictly outnumber the naturals.
theorem theorem_2_4 : #ℕ < #ℝ := by rw [mk_nat,mk_real]; exact aleph0_lt_continuum

-- 97:17-26 claim CantorIntervalAvoidance | Construct nested nondegenerate intervals avoiding the given sequence term by term.
theorem p097_l17 (x : ℕ → ℝ) : ∃ y ∈ Icc (0 : ℝ) 1, y ∉ range x := by
  let step (n : ℕ) (z : ℝ × ℝ) :=
    if x n < (z.1+z.2)/2 then ((z.1+z.2)/2,z.2) else (z.1,(2*z.1+z.2)/3)
  let z : ℕ → ℝ × ℝ := Nat.rec (0,1) step
  have next (n : ℕ) : z (n+1) = step n (z n) := rfl
  have proper (n : ℕ) : (z n).1 < (z n).2 := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih => rw [next]; unfold step; split <;> dsimp <;> linarith
  have t : Antitone fun n => Icc (z n).1 (z n).2 := by
    apply antitone_nat_of_succ_le
    intro n
    rw [next]
    unfold step
    split <;> apply Icc_subset_Icc <;> dsimp <;> linarith [proper n]
  obtain ⟨y,h⟩ := p091_l32.1 (fun n => (z n).1) (fun n => (z n).2) (fun i => (proper i).le) t
  refine ⟨y,h 0,?_⟩
  rintro ⟨n,rfl⟩
  have k : x n ∈ Icc (z (n+1)).1 (z (n+1)).2 := h (n+1)
  rw [next] at k
  unfold step at k
  split at k <;> simp only [mem_Icc] at k <;> linarith [proper n]

-- 97:28-28 corollary IrrationalsExist | The image of the rationals is not all the reals.
theorem corollary_2_4_2_1 : ∃ x, Irrational x := by
  by_contra h
  apply Cardinal.not_countable_real
  apply (countable_range (Rat.cast : ℚ → ℝ)).mono
  intro x _
  by_contra hx
  exact h ⟨x,hx⟩

-- 97:29-33 corollary TranscendentalsExist | Algebraic reals cannot exhaust the continuum.
theorem corollary_2_4_2_2 : ∃ x : ℝ, Transcendental ℚ x := by
  by_contra h
  apply Cardinal.not_countable_real
  apply (Algebraic.countable ℚ ℝ).mono
  intro x _
  by_contra hx
  exact h ⟨x,hx⟩

-- 97:34-37 definition ContinuumHypothesisStatement | No intermediate cardinal, as a proposition rather than an assumption.
def p097_l34 := ¬ ∃ c : Cardinal.{0}, ℵ₀ < c ∧ c < 𝔠

abbrev BookCountable := @definition_2_4_1
abbrev DenumerableBridge := @p095_l22
abbrev InfiniteSubsetCountable := @proposition_2_4_a
abbrev IncreasingEnumeration := @p095_l28
abbrev EmptyFamily := @proposition_2_4_b_obstruction
abbrev CountableUnionNonempty := @proposition_2_4_b_corrected
abbrev DiagonalEnumeration := @p096_l19
abbrev AtMostCountable := @p096_l30
abbrev SmallUnion := @p096_l33
abbrev IntegerCardinality := @corollary_2_4_1_1
abbrev CountableProduct := @corollary_2_4_1_2
abbrev RationalCardinality := @corollary_2_4_1_3
abbrev RationalCoefficientLists := @p096_l49
abbrev AlgebraicCardinality := @corollary_2_4_1_4
abbrev Continuum := @definition_2_4_2
abbrev CantorReals := @theorem_2_4
abbrev CantorIntervalAvoidance := @p097_l17
abbrev IrrationalsExist := @corollary_2_4_2_1
abbrev TranscendentalsExist := @corollary_2_4_2_2
abbrev ContinuumHypothesisStatement := @p097_l34

end
end Zorich.MathematicalAnalysis1.Chapter02
