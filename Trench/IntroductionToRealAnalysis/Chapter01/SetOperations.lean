import Trench.IntroductionToRealAnalysis.Chapter01.RealSystem
import Mathlib.Tactic.Tauto

/-! §1.3. Basic set operations. Set difference here is not the arithmetic operation of §1.1. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set

section General
variable {α : Type*} (S T : Set α) (x : α)

theorem definition_1_3_1_a : T ⊆ S ↔ ∀ y ∈ T, y ∈ S :=
  ⟨fun h _ hy => h hy, fun h _ hy => h _ hy⟩

abbrev Inclusion := @definition_1_3_1_a

theorem definition_1_3_1_b : x ∈ S \ T ↔ x ∈ S ∧ x ∉ T := Iff.rfl

abbrev MembershipDifference := @definition_1_3_1_b

theorem definition_1_3_1_c :
    (S = T ↔ S ⊆ T ∧ T ⊆ S) ∧ (S = T ↔ ∀ y, y ∈ S ↔ y ∈ T) :=
  ⟨Set.Subset.antisymm_iff,Set.ext_iff⟩

abbrev TwoTestsForEquality := @definition_1_3_1_c

theorem definition_1_3_1_d : T ⊂ S ↔ T ⊆ S ∧ ∃ y ∈ S, y ∉ T := by
  change T ⊆ S ∧ ¬S ⊆ T ↔ _
  rw [not_subset]

abbrev ProperInclusion := @definition_1_3_1_d

theorem definition_1_3_1_e : x ∈ Sᶜ ↔ x ∉ S := Iff.rfl

abbrev ComplementMembership := @definition_1_3_1_e

theorem definition_1_3_1_f : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T := Iff.rfl

abbrev UnionMembership := @definition_1_3_1_f

theorem definition_1_3_1_g :
    (x ∈ S ∩ T ↔ x ∈ S ∧ x ∈ T) ∧ (Disjoint S T ↔ S ∩ T = ∅) :=
  ⟨Iff.rfl, Set.disjoint_iff_inter_eq_empty⟩

abbrev IntersectionAndDisjointness := @definition_1_3_1_g

theorem definition_1_3_1_h (a : α) : x ∈ ({a} : Set α) ↔ x = a := Iff.rfl

abbrev SingletonMembership := @definition_1_3_1_h

theorem p030_l07 :
    ∅ ⊆ S ∧ (Sᶜ)ᶜ = S ∧ S ∩ Sᶜ = ∅ ∧ S ∪ Sᶜ = univ := by simp

abbrev EmptyAndComplementLaws := @p030_l07

theorem p030_l14 (F : Set (Set α)) :
    (x ∈ ⋃₀ F ↔ ∃ U ∈ F, x ∈ U) ∧ (x ∈ ⋂₀ F ↔ ∀ U ∈ F, x ∈ U) :=
  ⟨mem_sUnion,mem_sInter⟩

abbrev ArbitrarySetFamilies := @p030_l14

theorem exercise_1_3_3 (X : Set α) (u : S ∪ X = T ∪ X) (i : S ∩ X = T ∩ X) :
    S = T := by
  ext y
  have hu := Set.ext_iff.mp u y
  have hi := Set.ext_iff.mp i y
  simp only [mem_union,mem_inter_iff] at hu hi
  tauto

abbrev SetCancellation := @exercise_1_3_3

theorem exercise_1_3_6 : (S ∩ T)ᶜ = Sᶜ ∪ Tᶜ ∧ (S ∪ T)ᶜ = Sᶜ ∩ Tᶜ :=
  ⟨compl_inter ..,compl_union ..⟩

abbrev BinaryDeMorgan := @exercise_1_3_6

theorem exercise_1_3_7_a (F : Set (Set α)) : (⋂₀ F)ᶜ = ⋃ U ∈ F, Uᶜ := by
  ext y; simp

abbrev ComplementOfIntersection := @exercise_1_3_7_a

theorem exercise_1_3_7_b (F : Set (Set α)) : (⋃₀ F)ᶜ = ⋂ U ∈ F, Uᶜ := by
  ext y; simp

abbrev ComplementOfUnion := @exercise_1_3_7_b

end General

abbrev RatPoints := range ((↑) : ℚ → ℝ)
abbrev IntPoints := range ((↑) : ℤ → ℝ)

theorem example_1_3_1 :
    let S := Ioo (0 : ℝ) 1
    let T := S ∩ RatPoints
    let U := S ∩ {x | Irrational x}
    T ⊂ S ∧ U ⊂ S ∧ S ∪ T = S ∧ S ∪ U = S ∧ T ∪ U = S ∧
      S ∩ T = T ∧ S ∩ U = U ∧ T ∩ U = ∅ ∧ S \ U = T ∧ S \ T = U := by
  intro S T U
  obtain ⟨a,ha,la,ua⟩ := theorem_1_1_6.exists_between (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨b,hb,lb,ub⟩ := theorem_1_1_7.exists_between (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨⟨inter_subset_left,fun h => hb (h (show b ∈ S from ⟨lb,ub⟩)).2⟩,
    ⟨inter_subset_left,fun h => (h (show a ∈ S from ⟨la,ua⟩)).2 ha⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    ext x <;> simp only [T,U,RatPoints,Irrational,mem_setOf_eq,mem_union,mem_inter_iff,
      mem_sdiff,notMem_empty] <;> tauto

abbrev SplitUnitInterval := example_1_3_1

theorem example_1_3_2 :
    (⋃ r ∈ Ioc (0 : ℝ) (1/2), Ioc r (1+r)) = Ioc 0 (3/2) ∧
    (⋂ r ∈ Ioc (0 : ℝ) (1/2), Ioc r (1+r)) = Ioc (1/2) 1 := by
  constructor
  · ext x
    simp only [mem_iUnion,mem_Ioc,exists_prop]
    constructor
    · rintro ⟨r,⟨l,u⟩,a,b⟩; constructor <;> linarith
    · rintro ⟨l,u⟩
      by_cases h : x ≤ 1/2
      · exact ⟨x/2,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      · exact ⟨1/2,⟨by norm_num,le_rfl⟩,by linarith,by linarith⟩
  · ext x
    simp only [mem_iInter,mem_Ioc]
    constructor
    · intro h
      refine ⟨(h (1/2) ⟨by norm_num,le_rfl⟩).1, ?_⟩
      by_contra! hx
      have ht := (h (1/2) ⟨by norm_num,le_rfl⟩).2
      linarith [(h ((x-1)/2) ⟨by linarith,by linarith⟩).2]
    · rintro ⟨l,u⟩ r ⟨a,b⟩; constructor <;> linarith

abbrev SlidingHalfOpenFamily := example_1_3_2

def lattice (k : ℕ) := {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / k}

theorem example_1_3_3 :
    (⋃ k : ℕ, lattice (k+1)) = RatPoints ∧ (⋂ k : ℕ, lattice (k+1)) = IntPoints := by
  constructor
  · ext x
    constructor
    · intro h
      obtain ⟨k,m,rfl⟩ := mem_iUnion.mp h
      exact ⟨(m : ℚ) / (↑(k+1 : ℕ) : ℚ), by push_cast <;> rfl⟩
    · rintro ⟨q,rfl⟩
      apply mem_iUnion.mpr
      refine ⟨q.den-1, q.num, ?_⟩
      rw [Nat.sub_add_cancel q.den_pos]
      exact Rat.cast_def q
  · ext x
    constructor
    · intro h
      obtain ⟨m,e⟩ := mem_iInter.mp h 0
      exact ⟨m,by simpa using e.symm⟩
    · rintro ⟨m,rfl⟩
      apply mem_iInter.mpr
      intro k
      refine ⟨m * ((k : ℤ)+1), ?_⟩
      push_cast
      field_simp

abbrev LatticesByDenominator := example_1_3_3

def sixSets (S T I J U V : Set ℝ) : Prop :=
  S ∩ T = I ∧ (S ∩ T)ᶜ = J ∧ Sᶜ ∩ Tᶜ = V ∧ S ∪ T = U ∧ (S ∪ T)ᶜ = V ∧ Sᶜ ∪ Tᶜ = J

private theorem sixOfFour {S T I J U V : Set ℝ} (i : S ∩ T = I) (j : Iᶜ = J)
    (u : S ∪ T = U) (v : Uᶜ = V) : sixSets S T I J U V := by
  unfold sixSets
  rw [← compl_union,← compl_inter,i,u,j,v]
  simp

theorem exercise_1_3_1_a :
    sixSets (Ioo 0 1) (Icc (1/2) (3/2)) (Ico (1/2) 1) (Iio (1/2) ∪ Ici 1)
      (Ioc 0 (3/2)) (Iic 0 ∪ Ioi (3/2)) := by
  apply sixOfFour
  all_goals ext x; simp only [mem_inter_iff,mem_Ioo,mem_Icc,mem_Ioc,mem_Ico,
    mem_union,mem_compl_iff,mem_Iio,mem_Ici,mem_Iic,mem_Ioi] <;> grind

abbrev OverlappingIntervals := exercise_1_3_1_a

theorem answer_1_3_1_a_counterexample :
    (1/2 : ℝ) ∈ Iic (1/2) ∪ Ici 1 ∧ (1/2 : ℝ) ∉ (Ioo 0 1)ᶜ ∪ (Icc (1/2) (3/2))ᶜ := by
  norm_num

abbrev HalfEndpointWitness := answer_1_3_1_a_counterexample

theorem exercise_1_3_1_b :
    sixSets {x | 4 < x^2} {x | x^2 < 9} (Ioo (-3) (-2) ∪ Ioo 2 3)
      (Iic (-3) ∪ Icc (-2) 2 ∪ Ici 3) univ ∅ := by
  have l (x : ℝ) : 4 < x^2 ↔ x < -2 ∨ 2 < x := by
    constructor
    · intro h; by_contra! e; nlinarith [e.1,e.2]
    · rintro (h | h) <;> nlinarith
  have u (x : ℝ) : x^2 < 9 ↔ -3 < x ∧ x < 3 := by
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h,k⟩; nlinarith
  apply sixOfFour
  all_goals ext x; simp only [mem_inter_iff,mem_setOf_eq,mem_Ioo,mem_Icc,mem_union,
    mem_compl_iff,mem_Ici,mem_Iic,mem_univ,notMem_empty,l,u] <;> grind

abbrev QuadraticBands := exercise_1_3_1_b

theorem exercise_1_3_1_c : sixSets univ ∅ ∅ univ univ ∅ := by simp [sixSets]

abbrev TrivialPair := exercise_1_3_1_c

theorem exercise_1_3_1_d :
    sixSets (Iio (-1)) (Ioi 1) ∅ univ (Iio (-1) ∪ Ioi 1) (Icc (-1) 1) := by
  refine sixOfFour ?_ (by simp) rfl ?_
  · ext x; simp only [mem_inter_iff,mem_Iio,mem_Ioi,notMem_empty]; grind
  · ext x; simp [not_or]

abbrev DisjointRays := exercise_1_3_1_d

def expandingBand (k : ℕ) := Ioc (1-1/((k : ℝ)+1)) (2+1/((k : ℝ)+1))

theorem exercise_1_3_2_a : (⋃ k, expandingBand k) = Ioc 0 3 := by
  ext x
  simp only [mem_iUnion,expandingBand,mem_Ioc]
  constructor
  · rintro ⟨k,l,u⟩
    have h : 1/((k : ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    constructor <;> linarith
  · rintro ⟨l,u⟩; exact ⟨0,by norm_num <;> linarith,by norm_num <;> linarith⟩

abbrev BandUnion := exercise_1_3_2_a

theorem exercise_1_3_2_b : (⋂ k, expandingBand k) = Icc 1 2 := by
  ext x
  simp only [mem_iInter,expandingBand,mem_Ioc,mem_Icc]
  constructor
  · intro h
    constructor
    · by_contra! l
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr l)
      linarith [(h n).1]
    · by_contra! u
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr u)
      linarith [(h n).2]
  · rintro ⟨l,u⟩ k
    have h : 0 < 1/((k : ℝ)+1) := by positivity
    constructor <;> linarith

abbrev BandIntersection := exercise_1_3_2_b

theorem answer_1_3_2_b_counterexample : (0 : ℝ) ∈ Icc 0 2 ∧ 0 ∉ ⋂ k, expandingBand k := by
  rw [exercise_1_3_2_b]; norm_num

abbrev BandEndpointWitness := answer_1_3_2_b_counterexample

theorem exercise_1_3_2_c : (⋃ k, (expandingBand k)ᶜ) = Iio 1 ∪ Ioi 2 := by
  rw [← compl_iInter,exercise_1_3_2_b]
  ext x; simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi]; grind

abbrev BandComplementUnion := exercise_1_3_2_c

theorem exercise_1_3_2_d : (⋂ k, (expandingBand k)ᶜ) = Iic 0 ∪ Ioi 3 := by
  rw [← compl_iUnion,exercise_1_3_2_a,compl_Ioc]

abbrev BandComplementIntersection := exercise_1_3_2_d

end

end Trench.IntroductionToRealAnalysis.Chapter01
