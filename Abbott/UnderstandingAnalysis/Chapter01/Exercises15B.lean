import Abbott.UnderstandingAnalysis.Chapter01.Cardinality
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Abbott.UnderstandingAnalysis.Chapter01

def RationalIntervalsAroundRootTwo (n : ℕ+) : Set ℚ :=
  {q | |(q : ℝ) - Real.sqrt 2| ≤ 1 / (n : ℝ)}

theorem exercise_1_5_2 :
    (∀ n, (RationalIntervalsAroundRootTwo n).Nonempty) ∧
    Antitone RationalIntervalsAroundRootTwo ∧
    (⋂ n, RationalIntervalsAroundRootTwo n) = ∅ ∧
    Real.sqrt 2 ∈ ⋂ n : ℕ+, Set.Icc (Real.sqrt 2 - 1 / (n : ℝ))
      (Real.sqrt 2 + 1 / (n : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hp : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show Real.sqrt 2 - 1/(n:ℝ) <
      Real.sqrt 2 + 1/(n:ℝ) by linarith)
    refine ⟨q, ?_⟩
    change |(q : ℝ) - Real.sqrt 2| ≤ 1 / (n : ℝ)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro m n hmn q hq
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact hq.trans (one_div_le_one_div_of_le (by positivity) hmn')
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hp : 0 < |(q : ℝ) - Real.sqrt 2| := abs_pos.mpr (sub_ne_zero.mpr
      (Ne.symm (irrational_sqrt_two.ne_rat q)))
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall _ hp
    exact (not_lt_of_ge (Set.mem_iInter.mp hq n)) hn
  · apply Set.mem_iInter.mpr
    intro n
    have hp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
abbrev RationalNestedIntervalsNeedNotIntersect := exercise_1_5_2

theorem exercise_1_5_6_a :
    (∀ n : ℕ+, (Set.Ioo (n : ℝ) ((n : ℝ) + 1)).Nonempty) ∧
    Pairwise (fun m n : ℕ+ => Disjoint (Set.Ioo (m : ℝ) ((m : ℝ) + 1))
      (Set.Ioo (n : ℝ) ((n : ℝ) + 1))) := by
  refine ⟨fun n => Set.nonempty_Ioo.mpr (by linarith), ?_⟩
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hmn' : (m : ℕ) ≠ (n : ℕ) := fun h => hmn (Subtype.ext h)
  rcases lt_or_gt_of_ne hmn' with h | h
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    linarith [hx.2, hy.1]
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
    linarith [hy.2, hx.1]
abbrev DisjointCountableFamilyOfOpenIntervals := exercise_1_5_6_a

theorem exercise_1_5_6_b {ι : Type*} (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i))
      (Set.Ioo (a j) (b j)))) : Countable ι :=
  hd.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo)
    (fun i => Set.nonempty_Ioo.mpr (hab i))
abbrev NoUncountableDisjointOpenIntervalFamily := @exercise_1_5_6_b

theorem exercise_1_5_7_a : Function.Injective
    (fun x : Set.Ioo (0 : ℝ) 1 => (x, x)) := by
  intro x y h
  exact congrArg Prod.fst h
abbrev DiagonalInjectionIntoOpenUnitSquare := exercise_1_5_7_a

theorem exercise_1_5_8 (B : Set ℝ) (hpos : ∀ x ∈ B, 0 < x)
    (hsum : ∀ s : Finset B, ∑ x ∈ s, (x : ℝ) ≤ 2) :
    B.Finite ∨ AbbottCountable B := by
  have hs : Summable (fun x : B => (x : ℝ)) :=
    summable_of_sum_le (fun x => (hpos x x.property).le) hsum
  have hc := hs.countable_support
  have he : Function.support (fun x : B => (x : ℝ)) = Set.univ := by
    ext x
    simp [Function.mem_support, ne_of_gt (hpos x x.property)]
  rw [he, Set.countable_univ_iff] at hc
  rcases B.finite_or_infinite with hf | hi
  · exact Or.inl hf
  · exact Or.inr ((AbbottCountableBridge B).2 ⟨hc, hi.to_subtype⟩)
abbrev PositiveSetWithBoundedFiniteSumsIsCountable := exercise_1_5_8

end Abbott.UnderstandingAnalysis.Chapter01
