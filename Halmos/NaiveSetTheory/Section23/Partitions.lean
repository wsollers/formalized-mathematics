import Halmos.NaiveSetTheory.Section23.Countability
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace Halmos.NaiveSetTheory.Section23
open Set Function

theorem prose_candidate_P099L041 (n : ℕ) (hn : n ≠ 0) :
    ∃ A : Fin n → Set ℕ, Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, (A i).Infinite) ∧ ⋃ i, A i = univ := by
  let A := fun i : Fin n => range (fun k : ℕ => n*k+i.val)
  refine ⟨A,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨a,rfl⟩ ⟨b,hb⟩
    have hm := congrArg (fun k => k % n) hb
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at hm
    exact hij (Fin.ext hm.symm)
  · intro i
    exact infinite_range_of_injective (fun a b h => by change n*a+i.val=n*b+i.val at h; have hp := Nat.pos_of_ne_zero hn; nlinarith)
  · ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    refine ⟨⟨x%n,Nat.mod_lt x (Nat.pos_of_ne_zero hn)⟩,x/n,?_⟩
    exact Nat.div_add_mod x n
abbrev FinitePartitionOmegaIntoInfiniteSets := prose_candidate_P099L041

abbrev TriangularNumber (n : ℕ) := (n+1).choose 2

theorem TriangularRecurrence (n : ℕ) :
    TriangularNumber 0 = 0 ∧ TriangularNumber (n+1) = TriangularNumber n+n+1 := by
  constructor
  · rfl
  · change (n+1+1).choose (1+1) = (n+1).choose 2+n+1
    rw [Nat.choose_succ_succ',Nat.choose_one_right]
    change n+1+(n+1).choose 2 = (n+1).choose 2+n+1
    omega

def definition_P100L011 (i j : ℕ) := TriangularNumber (i+j)+i
abbrev DiagonalNaturalArray := definition_P100L011

theorem TriangularStrictMono : StrictMono TriangularNumber := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [(TriangularRecurrence n).2]
  omega

theorem DiagonalArrayInjective : Injective (fun p : ℕ × ℕ => DiagonalNaturalArray p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  change TriangularNumber (i+j)+i = TriangularNumber (k+l)+k at he
  have hs : i+j=k+l := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have ht := TriangularStrictMono.monotone (show i+j+1 ≤ k+l by omega)
      rw [(TriangularRecurrence (i+j)).2] at ht
      omega
    · have ht := TriangularStrictMono.monotone (show k+l+1 ≤ i+j by omega)
      rw [(TriangularRecurrence (k+l)).2] at ht
      omega
  rw [hs] at he
  have hi : i=k := by omega
  have hj : j=l := by omega
  exact Prod.ext hi hj

theorem DiagonalArraySurjective : Surjective (fun p : ℕ × ℕ => DiagonalNaturalArray p.1 p.2) := by
  intro m
  induction m with
  | zero => exact ⟨(0,0),rfl⟩
  | succ m ih =>
    obtain ⟨⟨i,j⟩,he⟩ := ih
    change TriangularNumber (i+j)+i=m at he
    by_cases hj : j=0
    · subst j
      simp only [Nat.add_zero] at he
      refine ⟨(0,i+1),?_⟩
      simp only [DiagonalNaturalArray,definition_P100L011,Nat.zero_add,Nat.add_zero]
      rw [(TriangularRecurrence i).2]
      omega
    · refine ⟨(i+1,j-1),?_⟩
      change TriangularNumber (i+1+(j-1))+(i+1)=m+1
      have hs : i+1+(j-1)=i+j := by omega
      rw [hs]
      omega

theorem theorem_P100L042 :
    Bijective (fun p : ℕ × ℕ => DiagonalNaturalArray p.1 p.2) ∧
    Pairwise (fun i j => Disjoint (range (DiagonalNaturalArray i)) (range (DiagonalNaturalArray j))) ∧
    (∀ i, (range (DiagonalNaturalArray i)).Infinite) ∧
    ⋃ i, range (DiagonalNaturalArray i) = univ := by
  refine ⟨⟨DiagonalArrayInjective,DiagonalArraySurjective⟩,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨a,rfl⟩ ⟨b,hb⟩
    exact hij (congrArg Prod.fst (DiagonalArrayInjective (a₁ := (j,b)) (a₂ := (i,a)) hb)).symm
  · intro i
    exact infinite_range_of_injective (fun a b h => congrArg Prod.snd (DiagonalArrayInjective (a₁ := (i,a)) (a₂ := (i,b)) h))
  · ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨⟨i,j⟩,h⟩ := DiagonalArraySurjective x
    exact ⟨i,j,h⟩
abbrev DiagonalRowsPartitionOmega := theorem_P100L042

def definition_P100L043 (n : ℕ) : Set ℕ :=
  {m | (n=0 ∧ m=0) ∨ ∃ k, m=2^n*(2*k+1)}
abbrev DyadicValuationPartition := definition_P100L043

theorem DyadicExponent (n k : ℕ) : (2^n*(2*k+1)).factorization 2 = n := by
  have ho : ¬ 2 ∣ 2*k+1 := by omega
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (by omega)]
  simp only [Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd ho,Nat.add_zero]

theorem DyadicPartitionRecurrence :
    DyadicValuationPartition 0 = {m | m=0 ∨ Odd m} ∧
    DyadicValuationPartition 1 = (fun m : ℕ => 2*m) '' (DyadicValuationPartition 0 \ {0}) ∧
    ∀ n, 0<n → DyadicValuationPartition (n+1) = (fun m : ℕ => 2*m) '' DyadicValuationPartition n := by
  refine ⟨?_,?_,?_⟩
  · ext m
    simp only [DyadicValuationPartition,definition_P100L043,pow_zero,one_mul,true_and,
      mem_setOf_eq,odd_iff_exists_bit1]
  · ext m
    simp only [DyadicValuationPartition,definition_P100L043,mem_setOf_eq,pow_one,pow_zero,
      one_mul,one_ne_zero,false_and,false_or,true_and,mem_image,mem_sdiff,mem_singleton_iff]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨2*k+1,⟨Or.inr ⟨k,rfl⟩,by omega⟩,rfl⟩
    · rintro ⟨a,⟨ha,hna⟩,rfl⟩
      rcases ha with ha | ⟨k,rfl⟩
      · exact False.elim (hna ha)
      · exact ⟨k,rfl⟩
  · intro n hn
    ext m
    simp only [DyadicValuationPartition,definition_P100L043,mem_setOf_eq,
      Nat.ne_of_gt hn,Nat.succ_ne_zero,false_and,false_or,mem_image]
    constructor
    · rintro ⟨k,rfl⟩
      refine ⟨2^n*(2*k+1),⟨k,rfl⟩,?_⟩
      rw [pow_succ]
      ring
    · rintro ⟨a,⟨k,rfl⟩,rfl⟩
      refine ⟨k,?_⟩
      rw [pow_succ]
      ring

theorem theorem_P100L046 :
    Pairwise (fun i j => Disjoint (DyadicValuationPartition i) (DyadicValuationPartition j)) ∧
    (∀ i, (DyadicValuationPartition i).Infinite) ∧
    ⋃ i, DyadicValuationPartition i = univ ∧
    ∀ i, 0 ∈ DyadicValuationPartition i ↔ i=0 := by
  have hnz : ∀ i k : ℕ, 2^i*(2*k+1) ≠ 0 := fun i k =>
    mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro m hi hj
    rcases hi with ⟨rfl,rfl⟩ | ⟨a,rfl⟩
    · rcases hj with ⟨rfl,_⟩ | ⟨b,hb⟩
      · exact hij rfl
      · exact hnz j b hb.symm
    · rcases hj with ⟨_,hz⟩ | ⟨b,hb⟩
      · exact hnz i a hz
      · have he := congrArg (fun m : ℕ => m.factorization 2) hb
        rw [DyadicExponent,DyadicExponent] at he
        exact hij he
  · intro i
    apply (infinite_range_of_injective (f := fun k : ℕ => 2^i*(2*k+1)) ?_).mono
    · rintro m ⟨k,rfl⟩
      exact Or.inr ⟨k,rfl⟩
    · intro a b h
      have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) h
      omega
  · ext m
    simp only [mem_iUnion,mem_univ,iff_true]
    by_cases hm : m=0
    · exact ⟨0,Or.inl ⟨rfl,hm⟩⟩
    · obtain ⟨i,a,ha,he⟩ := Nat.exists_eq_two_pow_mul_odd hm
      obtain ⟨k,hk⟩ := odd_iff_exists_bit1.mp ha
      exact ⟨i,Or.inr ⟨k,by simpa only [hk] using he⟩⟩
  · intro i
    constructor
    · rintro (⟨hi,_⟩ | ⟨k,hk⟩)
      · exact hi
      · exact False.elim (hnz i k hk.symm)
    · intro hi
      exact Or.inl ⟨hi,rfl⟩
abbrev DyadicClassesPartitionOmega := theorem_P100L046

end Halmos.NaiveSetTheory.Section23
