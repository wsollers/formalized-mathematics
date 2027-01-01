import OSearcoid.MetricSpaces.Chapter03.Cantor

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set

def HasCantorMidpoint (x : ℝ) : Prop :=
  ∃ a ∈ cantorSet, ∃ b ∈ cantorSet, a ≠ b ∧ (a+b)/2 = x

def ReducedThird (x : ℝ) : Prop :=
  ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ k ≤ 3^n ∧ ¬3 ∣ k ∧ (k : ℝ)/3^n = x

theorem oneInCantor : (1 : ℝ) ∈ cantorSet := by
  rw [← Real.ofDigits_const_last_eq_one 2]
  exact ofDigits_zero_two_sequence_mem_cantorSet (fun _ => by decide)

theorem branchMember {u : ℝ} (member : u ∈ cantorSet) {d : ℕ}
    (digit : d = 0 ∨ d = 2) : ((d : ℝ) + u)/3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  rcases digit with rfl | rfl
  · exact Or.inl ⟨u, member, by norm_num⟩
  · exact Or.inr ⟨u, member, by norm_num⟩

private theorem splitCantor {x : ℝ} (member : x ∈ cantorSet) :
    ∃ d : ℕ, (d = 0 ∨ d = 2) ∧ ∃ u ∈ cantorSet, x = (d + u)/3 := by
  rw [cantorSet_eq_union_halves] at member
  rcases member with ⟨u, inside, rfl⟩ | ⟨u, inside, rfl⟩
  · exact ⟨0, Or.inl rfl, u, inside, by norm_num⟩
  · exact ⟨2, Or.inr rfl, u, inside, by norm_num⟩

theorem splitGap {x : ℝ} (member : x ∈ cantorSet) : x ≤ 1/3 ∨ 2/3 ≤ x := by
  obtain ⟨d, digit, u, inside, rfl⟩ := splitCantor member
  have bounds := cantorSet_subset_unitInterval inside
  rcases digit with rfl | rfl <;> norm_num <;> grind [mem_Icc]

theorem removeBranch {u : ℝ} {d : ℕ} (digit : d = 0 ∨ d = 2)
    (bounds : u ∈ Icc (0:ℝ) 1) (member : ((d : ℝ)+u)/3 ∈ cantorSet) :
    u ∈ cantorSet := by
  obtain ⟨e, branch, v, inside, same⟩ := splitCantor member
  have other := cantorSet_subset_unitInterval inside
  have equal : u = v := by
    rcases digit with rfl | rfl <;> rcases branch with rfl | rfl <;>
      norm_num at same <;> grind [mem_Icc]
  exact equal.symm ▸ inside

private theorem prependGrid {x : ℝ} (grid : ReducedThird x) (d : ℕ) (digit : d = 0 ∨ d = 2) :
    ReducedThird ((d+x)/3) := by
  obtain ⟨n, k, positive, nonzero, bounded, reduced, rfl⟩ := grid
  have divisible : 3 ∣ d * 3^n := dvd_mul_of_dvd_right (dvd_pow_self _ positive.ne') _
  refine ⟨n+1, d * 3^n + k, Nat.succ_pos _, by omega, ?_, by omega, ?_⟩
  · rw [pow_succ]; rcases digit with rfl | rfl <;> omega
  · push_cast; rw [pow_succ]; field_simp

private theorem gridFromPair (n : ℕ) {a b : ℝ} (left : a ∈ cantorSet) (right : b ∈ cantorSet)
    (apart : width n < |a-b|) (middle : (a+b)/2 ∈ cantorSet) : ReducedThird ((a+b)/2) := by
  induction n generalizing a b with
  | zero =>
    have lower := cantorSet_subset_unitInterval left
    have upper := cantorSet_subset_unitInterval right
    simp only [width, pow_zero, abs_eq_max_neg, lt_max_iff] at apart
    grind [mem_Icc]
  | succ n smaller =>
    obtain ⟨d, first, u, firstTail, rfl⟩ := splitCantor left
    obtain ⟨e, second, v, secondTail, rfl⟩ := splitCantor right
    have uBounds := cantorSet_subset_unitInterval firstTail
    have vBounds := cantorSet_subset_unitInterval secondTail
    by_cases same : d = e
    · subst e
      have equation : ((d + u)/3 + (d + v)/3)/2 = (d + (u+v)/2)/3 := by ring
      rw [equation] at middle ⊢
      have far : width n < |u-v| := by
        rw [show (d + u)/3 - (d + v)/3 = (u-v)/3 by ring,
          abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)] at apart
        unfold width at apart ⊢
        rw [pow_succ] at apart
        linarith
      exact prependGrid (smaller firstTail secondTail far
        (removeBranch first (by grind [mem_Icc]) middle)) d first
    have side := splitGap middle
    have edge : ((d+u)/3 + (e+v)/3)/2 = 1/3 ∨ ((d+u)/3 + (e+v)/3)/2 = 2/3 := by
      rcases first with rfl | rfl <;> rcases second with rfl | rfl <;>
        norm_num at same <;> norm_num at side ⊢ <;> grind [mem_Icc]
    rcases edge with edge | edge
    · exact ⟨1, 1, by decide, by decide, by decide, by decide, by simpa using edge.symm⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, by simpa using edge.symm⟩

private theorem pairFromGrid (n k : ℕ) {x : ℝ} (member : x ∈ cantorSet)
    (interiorPoint : x ∈ Ioo (0:ℝ) 1) (scaled : x * 3^n = k) : HasCantorMidpoint x := by
  induction n generalizing x k with
  | zero =>
    rw [pow_zero, mul_one] at scaled
    have positive : 0 < (k:ℝ) := scaled ▸ interiorPoint.1
    have small : (k:ℝ) < 1 := scaled ▸ interiorPoint.2
    have : 0 < k := by exact_mod_cast positive
    have : k < 1 := by exact_mod_cast small
    omega
  | succ n smaller =>
    have twoThirds : (2/3 : ℝ) ∈ cantorSet := by
      simpa using branchMember zero_mem_cantorSet (d := 2) (Or.inr rfl)
    have oneThird : (1/3 : ℝ) ∈ cantorSet := by
      simpa using branchMember oneInCantor (d := 0) (Or.inl rfl)
    by_cases lowerEdge : x = 1/3
    · exact ⟨0, zero_mem_cantorSet, 2/3, twoThirds, by norm_num, by rw [lowerEdge]; ring⟩
    by_cases upperEdge : x = 2/3
    · exact ⟨1/3, oneThird, 1, oneInCantor, by norm_num, by rw [upperEdge]; ring⟩
    obtain ⟨d, digit, u, tailMember, rfl⟩ := splitCantor member
    have tailBounds := cantorSet_subset_unitInterval tailMember
    have tailInterior : u ∈ Ioo (0:ℝ) 1 := by
      rcases digit with rfl | rfl <;>
        norm_num [mem_Ioo] at interiorPoint lowerEdge upperEdge ⊢ <;> grind [mem_Icc]
    have split : u * 3^n + (d * 3^n : ℕ) = (k:ℝ) := by
      push_cast
      rw [pow_succ] at scaled
      linarith
    have below : d * 3^n ≤ k := by
      have : (↑(d * 3^n) : ℝ) ≤ k := by
        linarith [mul_nonneg tailBounds.1 (show (0:ℝ) ≤ 3^n by positivity)]
      exact_mod_cast this
    obtain ⟨a, left, b, right, different, center⟩ := smaller (k - d * 3^n) tailMember
      tailInterior (by rw [Nat.cast_sub below]; linarith)
    exact ⟨_, branchMember left digit, _, branchMember right digit,
      fun equal => different (by linarith), by linarith⟩

-- Both sides are restricted to the Cantor set because of Errata OSearcoid-046.
theorem exercise_3_9 :
    cantorSet ∩ {x | HasCantorMidpoint x} = cantorSet ∩ {x | ReducedThird x} := by
  ext x
  refine and_congr_right fun member => ?_
  constructor
  · rintro ⟨a, left, b, right, different, rfl⟩
    obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr different))
      (by norm_num : (1:ℝ)/3 < 1)
    exact gridFromPair n left right small member
  · rintro ⟨n, k, positive, nonzero, bounded, reduced, value⟩
    have strict : k < 3^n := bounded.lt_of_ne (fun equal =>
      reduced (equal.symm ▸ dvd_pow_self 3 positive.ne'))
    have scale : (0:ℝ) < 3^n := by positivity
    apply pairFromGrid n k member
    · rw [← value, mem_Ioo, div_lt_one scale]
      exact ⟨by positivity, by exact_mod_cast strict⟩
    exact ((div_eq_iff scale.ne').mp value).symm
abbrev CantorMidpointsAreReducedTriadicPoints := exercise_3_9

theorem p297_l75_counterexample :
    HasCantorMidpoint (4/9) ∧ ReducedThird (4/9) ∧ (4/9 : ℝ) ∉ cantorSet := by
  have eightNinths : (8/9 : ℝ) ∈ cantorSet := by
    have twice := branchMember (branchMember zero_mem_cantorSet (d := 2) (Or.inr rfl))
      (d := 2) (Or.inr rfl)
    norm_num at twice
    exact twice
  refine ⟨⟨0, zero_mem_cantorSet, 8/9, eightNinths, by norm_num, by norm_num⟩,
    ⟨2, 4, by decide, by decide, by decide, by decide, by norm_num⟩, fun member => ?_⟩
  have impossible := splitGap member
  norm_num at impossible
abbrev ReducedTriadicMidpointCanMissCantorSet := p297_l75_counterexample

end OSearcoid.MetricSpaces.Chapter03
