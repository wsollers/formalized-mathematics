import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Defs

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology TopologicalSpace

def progression (a d : ℤ) := {x | d ∣ x-a}
def progressions := {U | ∃ a d, d ≠ 0 ∧ U = progression a d}

theorem problem_2_6_110_formula (a d : ℤ) :
    progression a d = range (fun k : ℤ => a + k*d) := by
  ext x
  constructor
  · rintro ⟨k,equal⟩
    refine ⟨k,?_⟩
    change a + k*d = x
    rw [mul_comm k d,← equal]
    ring
  · rintro ⟨k,rfl⟩
    exact ⟨k,by ring⟩
abbrev CongruenceClassFormula := problem_2_6_110_formula

private theorem recenter {a d x y : ℤ} (base : x ∈ progression a d)
    (shift : y ∈ progression x d) : y ∈ progression a d := by
  change d ∣ y-a
  rw [← sub_add_sub_cancel y x a]
  exact dvd_add shift base

theorem problem_2_6_110_a : basisConditions progressions := by
  refine ⟨eq_univ_of_forall fun x =>
    ⟨progression x 1,⟨x,1,one_ne_zero,rfl⟩,one_dvd _⟩,?_⟩
  rintro _ ⟨a,d,first,rfl⟩ _ ⟨b,e,second,rfl⟩ x ⟨left,right⟩
  refine ⟨progression x (d*e),⟨x,d*e,mul_ne_zero first second,rfl⟩,by simp [progression],?_⟩
  intro y member
  exact ⟨recenter left (dvd_trans (dvd_mul_right _ _) member),
    recenter right (dvd_trans (dvd_mul_left _ _) member)⟩
abbrev ProgressionBaseConditions := problem_2_6_110_a

def arithmeticTopology := generateFrom progressions

theorem problem_2_6_110_b : IsTopologicalBasis (t := arithmeticTopology) progressions := by
  letI := arithmeticTopology
  exact ⟨problem_2_6_110_a.2, problem_2_6_110_a.1, rfl⟩
abbrev ArithmeticProgressionBasis := problem_2_6_110_b

theorem problem_2_6_110_hint (a d : ℤ) (nonzero : d ≠ 0) :
    @IsClopen ℤ arithmeticTopology (progression a d) := by
  letI := arithmeticTopology
  refine ⟨isOpen_compl_iff.1 (problem_2_6_110_b.isOpen_iff.2 ?_),
    problem_2_6_110_b.isOpen ⟨a,d,nonzero,rfl⟩⟩
  intro x outside
  refine ⟨progression x d,⟨x,d,nonzero,rfl⟩,by simp [progression],?_⟩
  intro y shift member
  apply outside
  exact recenter member (show d ∣ x-y by rw [← neg_sub]; exact dvd_neg.mpr shift)
abbrev ProgressionsClopen := problem_2_6_110_hint

theorem problem_2_6_110_c : @ZeroDimensional ℤ arithmeticTopology := by
  refine ⟨_,problem_2_6_110_b,?_⟩
  rintro _ ⟨a,d,nonzero,rfl⟩
  exact problem_2_6_110_hint a d nonzero
abbrev ArithmeticTopologyZeroDimensional := problem_2_6_110_c

def problem_2_6_111_def (p : ℕ) := progression 0 p
abbrev PrimeMultiples := problem_2_6_111_def

theorem problem_2_6_111_a :
    (⋃ p : ℕ, ⋃ _ : p.Prime, PrimeMultiples p) = ({-1,1} : Set ℤ)ᶜ := by
  ext z
  simp only [mem_iUnion,PrimeMultiples,problem_2_6_111_def,progression,mem_setOf_eq,sub_zero,
    Int.natCast_dvd,mem_compl_iff,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨p,prime,divides⟩ (rfl | rfl) <;> exact prime.not_dvd_one (by simpa using divides)
  · intro nonunit
    have absoluteValueNotOne : z.natAbs ≠ 1 := by
      intro absoluteValueOne
      apply nonunit
      rcases Int.natAbs_eq z with sign | sign <;> rw [absoluteValueOne] at sign <;> omega
    obtain ⟨p,prime,divides⟩ := Nat.exists_prime_and_dvd absoluteValueNotOne
    exact ⟨p,prime,divides⟩
abbrev PrimeMultiplesCoverNonunits := problem_2_6_111_a

theorem problem_2_6_111_b :
    ¬ IsClosed[arithmeticTopology] (⋃ p : ℕ, ⋃ _ : p.Prime, PrimeMultiples p) := by
  rw [problem_2_6_111_a]
  letI := arithmeticTopology
  intro closed
  obtain ⟨_,⟨a,d,nonzero,rfl⟩,member,included⟩ :=
    problem_2_6_110_b.exists_subset_of_mem_open (by simp : (1:ℤ) ∈ ({-1,1} : Set ℤ))
      (isClosed_compl_iff.1 closed)
  have also : 1 + 3*d ∈ ({-1,1} : Set ℤ) :=
    included (recenter member ⟨3,by ring⟩)
  simp only [mem_insert_iff,mem_singleton_iff] at also
  omega
abbrev PrimeUnionNotClosed := problem_2_6_111_b

theorem problem_2_6_111_c (primes : Set ℕ) (finite : primes.Finite)
    (prime : ∀ p ∈ primes, Nat.Prime p) :
    (⋃ p ∈ primes, PrimeMultiples p) ≠ ⋃ p : ℕ, ⋃ _ : p.Prime, PrimeMultiples p := by
  letI := arithmeticTopology
  intro covers
  apply problem_2_6_111_b
  rw [← covers]
  exact finite.isClosed_biUnion fun p member =>
    (problem_2_6_110_hint 0 p (by exact_mod_cast (prime p member).ne_zero)).1
abbrev NoFinitePrimeCover := problem_2_6_111_c

theorem problem_2_6_111_d : {p : ℕ | p.Prime}.Infinite :=
  fun finite => problem_2_6_111_c _ finite (fun _ member => member) rfl
abbrev InfinitelyManyPositivePrimes := problem_2_6_111_d

end Wilansky.TopologyForAnalysis.Chapter02
