import Tao.Analysis1.Chapter08.Countability
import Mathlib.Data.Rat.Cast.CharZero

namespace Tao.Analysis1.Chapter08
open Set Function
variable {X Y I : Type*} {s t : Set X}

-- 205:11-15 Interleave the two lists; repetitions across the two sets are harmless.
theorem exercise_8_1_7_hint (f : ℕ ≃ s) (g : ℕ ≃ t) :
    ∃ h : ℕ → X, (∀ n, h (2*n) = f n ∧ h (2*n+1) = g n) ∧
      range h = s ∪ t ∧ (s ∪ t).Infinite := by
  let h := fun n : ℕ => if n % 2 = 0 then (f (n/2)).val else (g (n/2)).val
  have p (n : ℕ) : h (2*n) = f n ∧ h (2*n+1) = g n := by
    simp [h,show (2*n+1)%2 = 1 by omega,show (2*n+1)/2 = n by omega]
  refine ⟨h,p,?_,(Set.infinite_coe_iff.mp ((p199_l35 _).mp ⟨f⟩).2).mono subset_union_left⟩
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    unfold h
    split
    · exact .inl (f _).property
    · exact .inr (g _).property
  · rintro (hx | hx)
    · obtain ⟨n,hn⟩ := f.surjective ⟨x,hx⟩
      exact ⟨_,(p n).1.trans (congrArg Subtype.val hn)⟩
    · obtain ⟨n,hn⟩ := g.surjective ⟨x,hx⟩
      exact ⟨_,(p n).2.trans (congrArg Subtype.val hn)⟩
abbrev InterleavedCover := @exercise_8_1_7_hint

-- 205:10-15 Apply the image result and exclude finiteness.
theorem exercise_8_1_7 (hs : Enumerable s) (ht : Enumerable t) : Enumerable ↥(s ∪ t) := by
  obtain ⟨f⟩ := hs
  obtain ⟨g⟩ := ht
  obtain ⟨h,_,eq,hi⟩ := exercise_8_1_7_hint f g
  refine (p199_l35 _).mpr ⟨?_,hi.to_subtype⟩
  rw [← eq]
  exact corollary_8_1_9 examples_8_1_3.1 h
abbrev UnionByInterleaving := @exercise_8_1_7

-- 202:7-9 Union preserves denumerability.
theorem proposition_8_1_10 (hs : Enumerable s) (ht : Enumerable t) :
    Enumerable ↥(s ∪ t) := exercise_8_1_7 hs ht
abbrev UnionOfTwoListings := @proposition_8_1_10

-- 205:17-22 A countable union of at most countable sets is at most countable.
theorem exercise_8_1_9 [Countable I] (A : I → Set X) (h : ∀ i, (A i).Countable) :
    (⋃ i, A i).Countable := countable_iUnion h
abbrev CountableUnionWithChoice := @exercise_8_1_9

-- 205:21-22 A denumerable union of denumerable sets is infinite as well.
theorem exercise_8_1_9_infinite [Countable I] [Nonempty I] (A : I → Set X)
    (h : ∀ i, Enumerable (A i)) : Enumerable ↥(⋃ i, A i) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (p199_l35 _).mpr ⟨exercise_8_1_9 A fun j => ((p199_l35 _).mp (h j)).1,
    ((Set.infinite_coe_iff.mp ((p199_l35 _).mp (h i)).2).mono (subset_iUnion A i)).to_subtype⟩
abbrev NonemptyCountableUnion := @exercise_8_1_9_infinite

-- 202:10-12 A nonempty finite union suffices.
theorem p202_l10 [Finite I] [Nonempty I] (A : I → Set X)
    (h : ∀ i, Enumerable (A i)) : Enumerable ↥(⋃ i, A i) := exercise_8_1_9_infinite A h
abbrev NonemptyFiniteUnion := @p202_l10

-- 202:10-12 The empty family is a counterexample if zero sets are allowed.
theorem p202_l10_counterexample :
    (∀ i : Empty, Enumerable ↥((fun _ : Empty => (univ : Set ℕ)) i)) ∧
    ¬ Enumerable ↥(⋃ _ : Empty, (univ : Set ℕ)) := by
  refine ⟨fun i => i.elim,?_⟩
  simp only [iUnion_of_empty]
  rintro ⟨e⟩
  exact (e 0).property
abbrev EmptyFamilyObstruction := p202_l10_counterexample

-- 202:14-19 The nonnegative and nonpositive integers are listed by n and minus n.
theorem p202_l14 :
    Enumerable ↥(range (fun n : ℕ => (n:ℤ))) ∧ Enumerable ↥(range (fun n : ℕ => -(n:ℤ))) ∧
    range (fun n : ℕ => (n:ℤ)) ∪ range (fun n : ℕ => -(n:ℤ)) = univ := by
  refine ⟨⟨Equiv.ofInjective _ Nat.cast_injective⟩,
    ⟨Equiv.ofInjective _ (by intro a b e; dsimp only at e; omega)⟩,eq_univ_of_forall fun z => ?_⟩
  cases z with
  | ofNat n => exact .inl ⟨n,rfl⟩
  | negSucc n => exact .inr ⟨n+1,by dsimp only; omega⟩
abbrev TwoIntegerRays := p202_l14

-- 202:13-19 The union covers all integers.
theorem corollary_8_1_11 : Enumerable ℤ := by
  obtain ⟨h,k,eq⟩ := p202_l14
  have u := proposition_8_1_10 h k
  rw [eq] at u
  exact u.map fun e => e.trans (Equiv.Set.univ _)
abbrev ListIntegers := corollary_8_1_11

def lowerTriangle := {p : ℕ × ℕ | p.2 ≤ p.1}
def upperTriangle := {p : ℕ × ℕ | p.1 ≤ p.2}

-- 202:26-28 Row starts are cumulative sums beginning with zero.
def p202_l26 : ℕ → ℕ
  | 0 => 0
  | n+1 => p202_l26 n + n + 1
abbrev RowStart := p202_l26

-- 202:28-30 The first four offsets and strict growth.
theorem p202_l29 : RowStart 0 = 0 ∧ RowStart 1 = 1 ∧ RowStart 2 = 3 ∧
    RowStart 3 = 6 ∧ StrictMono RowStart := by
  refine ⟨rfl,rfl,rfl,rfl,strictMono_nat_of_lt_succ fun n => ?_⟩
  change RowStart n < RowStart n + n + 1
  omega
abbrev IncreasingRowStarts := p202_l29

-- 202:31-203:17 The code separates rows and separates columns within each row.
theorem p202_l31 : Injective (fun p : lowerTriangle => RowStart p.val.1 + p.val.2) := by
  rintro ⟨⟨n,m⟩,hn⟩ ⟨⟨i,j⟩,hi⟩ eq
  change m ≤ n at hn
  change j ≤ i at hi
  change RowStart n + m = RowStart i + j at eq
  have mono := p202_l29.2.2.2.2.monotone
  rcases lt_trichotomy n i with h | rfl | h
  · have := mono (Nat.succ_le_of_lt h)
    change RowStart n + n + 1 ≤ RowStart i at this
    omega
  · exact Subtype.ext (Prod.ext rfl (Nat.add_left_cancel eq))
  · have := mono (Nat.succ_le_of_lt h)
    change RowStart i + i + 1 ≤ RowStart n at this
    omega
abbrev InjectiveTriangleCode := p202_l31

-- 203:20-24 The bottom edge witnesses infinitude.
theorem p203_l21_hint : Infinite ↥lowerTriangle :=
  Infinite.of_injective (fun n : ℕ => (⟨(n,0),Nat.zero_le n⟩ : lowerTriangle))
    (fun _ _ h => congrArg (fun x : lowerTriangle => x.val.1) h)
abbrev BottomEdgeEmbedding := p203_l21_hint

-- 202:23-203:24 The closed lower triangle is denumerable.
theorem lemma_8_1_12 : Enumerable ↥lowerTriangle :=
  (p199_l35 _).mpr ⟨(exercise_8_1_6 _).mpr ⟨_,p202_l31⟩,p203_l21_hint⟩
abbrev ListLowerTriangle := lemma_8_1_12

-- 203:26-32 Transposition identifies the triangles and their union is the plane.
theorem p203_l30 : BijOn Prod.swap lowerTriangle upperTriangle ∧
    lowerTriangle ∪ upperTriangle = univ :=
  ⟨⟨fun _ h => h, (Equiv.prodComm ℕ ℕ).injective.injOn,
    fun p hp => ⟨p.swap,hp,Prod.swap_swap _⟩⟩,eq_univ_of_forall fun p => le_total p.2 p.1⟩
abbrev TransposeAndCover := p203_l30

-- 203:25-32 All ordered pairs of naturals can be listed.
theorem corollary_8_1_13 : Enumerable (ℕ × ℕ) := by
  have t : Enumerable ↥upperTriangle := lemma_8_1_12.map fun e =>
    e.trans (Set.BijOn.equiv Prod.swap p203_l30.1)
  have u := proposition_8_1_10 lemma_8_1_12 t
  rw [p203_l30.2] at u
  exact u.map fun e => e.trans (Equiv.Set.univ _)
abbrev ListNaturalPairs := corollary_8_1_13

-- 205:16 Follow the listing of pairs by the product of the two bijections.
theorem exercise_8_1_8 (h : Enumerable X) (k : Enumerable Y) : Enumerable (X × Y) := by
  obtain ⟨e⟩ := h
  obtain ⟨d⟩ := k
  exact corollary_8_1_13.map fun f => f.trans (Equiv.prodCongr e d)
abbrev TransportPairListing := @exercise_8_1_8

-- 203:33-34 Products of two denumerable sets are denumerable.
theorem corollary_8_1_14 (h : Enumerable X) (k : Enumerable Y) :
    Enumerable (X × Y) := exercise_8_1_8 h k
abbrev ListProducts := @corollary_8_1_14

-- 204:5-9 Removing zero leaves the positive integer ray intact.
theorem p204_l06 : Enumerable {z : ℤ // z ≠ 0} :=
  (p199_l35 _).mpr ⟨inferInstance,Infinite.of_injective
    (fun n : ℕ => (⟨(n:ℤ)+1,by omega⟩ : {z : ℤ // z ≠ 0}))
      (by intro a b h; have := congrArg Subtype.val h; dsimp at this; omega)⟩
abbrev NonzeroIntegerListing := p204_l06

def quotientMap (p : ℤ × {z : ℤ // z ≠ 0}) : ℚ := p.1 / (p.2.val:ℚ)

-- 204:9-13 Nonzero denominators suffice to represent every rational.
theorem p204_l12 : Surjective quotientMap := by
  intro q
  refine ⟨(q.num,⟨q.den,by exact_mod_cast q.den_ne_zero⟩),?_⟩
  simpa [quotientMap] using (Rat.cast_def (K := ℚ) q).symm
abbrev FractionsCoverRationals := p204_l12

-- 204:4-16 Take the image of the integer pairs and use the embedded natural numbers.
theorem corollary_8_1_15 : Enumerable ℚ := by
  have h := corollary_8_1_9 (corollary_8_1_14 corollary_8_1_11 p204_l06) quotientMap
  rw [p204_l12.range_eq] at h
  letI : Countable ↥(univ : Set ℚ) := h
  exact (p199_l35 _).mpr ⟨Countable.of_equiv _ (Equiv.Set.univ ℚ),
    Infinite.of_injective (fun n : ℕ => (n:ℚ)) Nat.cast_injective⟩
abbrev ListRationals := corollary_8_1_15

-- 204:17-25 A rational enumeration avoids repetitions and omissions.
theorem remark_8_1_16 : ∃ f : ℕ → ℚ, ∀ q, ∃! n, f n = q := p199_l06 corollary_8_1_15
abbrev UniqueRationalIndices := remark_8_1_16

-- 205:23-25 Decode successive valid codes of reduced numerator and positive denominator pairs.
def exercise_8_1_10_list : ℕ → ℚ := (Denumerable.eqv ℚ).symm
abbrev ReducedFractionList := exercise_8_1_10_list

-- 205:23-25 The encoder is a two-sided inverse to this explicit listing.
theorem exercise_8_1_10 : Bijective ReducedFractionList ∧
    LeftInverse (Denumerable.eqv ℚ) ReducedFractionList ∧
    RightInverse (Denumerable.eqv ℚ) ReducedFractionList :=
  ⟨(Denumerable.eqv ℚ).symm.bijective,(Denumerable.eqv ℚ).apply_symm_apply,
    (Denumerable.eqv ℚ).symm_apply_apply⟩
abbrev ReducedFractionListBijection := exercise_8_1_10

end Tao.Analysis1.Chapter08
