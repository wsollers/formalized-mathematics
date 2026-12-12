import Abbott.UnderstandingAnalysis.Chapter01.Exercises14A

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem DenseSliceSupremum (D : Set ℝ)
    (hd : ∀ a b : ℝ, a < b → ∃ x ∈ D, a < x ∧ x < b) :
    IsLUB (D ∩ Set.Ioo 0 1) 1 ∧ sSup (D ∩ Set.Ioo 0 1) = 1 := by
  have h : IsLUB (D ∩ Set.Ioo 0 1) 1 := by
    constructor
    · intro x hx; exact hx.2.2.le
    · intro b hb
      by_contra! hlt
      obtain ⟨x, hxD, hx, hx1⟩ := hd (max b 0) 1 (max_lt hlt (by norm_num))
      have hxb := (le_max_left b 0).trans_lt hx
      have hx0 := (le_max_right b 0).trans_lt hx
      exact (not_lt_of_ge (hb ⟨hxD, hx0, hx1⟩)) hxb
  obtain ⟨x, hxD, hx0, hx1⟩ := hd 0 1 (by norm_num)
  exact ⟨h, h.csSup_eq ⟨x, hxD, hx0, hx1⟩⟩

theorem exercise_1_4_8_a :
    let A := Set.range (fun q : ℚ => (q : ℝ)) ∩ Set.Ioo (0 : ℝ) 1
    let B := {x : ℝ | Irrational x} ∩ Set.Ioo (0 : ℝ) 1
    A ∩ B = ∅ ∧ sSup A = sSup B ∧ sSup A ∉ A ∧ sSup B ∉ B := by
  dsimp
  have ha := DenseSliceSupremum (Set.range (fun q : ℚ => (q : ℝ))) (by
    intro a b hab; obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    exact ⟨q, ⟨q, rfl⟩, haq, hqb⟩)
  have hb := DenseSliceSupremum {x : ℝ | Irrational x} (by
    intro a b hab; exact exists_irrational_btwn hab)
  refine ⟨?_, ha.2.trans hb.2.symm, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨⟨q, rfl⟩, _⟩, hx, _⟩
    exact hx.ne_rat q rfl
  · rw [ha.2]; simp
  · rw [hb.2]; simp
abbrev DisjointSetsWithSameUnattainedSupremum := exercise_1_4_8_a

def SymmetricReciprocalIntervals (n : ℕ+) : Set ℝ :=
  Set.Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ))

theorem exercise_1_4_8_b :
    Antitone SymmetricReciprocalIntervals ∧
    (⋂ n : ℕ+, SymmetricReciprocalIntervals n) = {0} := by
  constructor
  · intro m n hmn x hx
    have hm : (0 : ℝ) < m := by positivity
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hh := one_div_le_one_div_of_le hm hmn'
    exact ⟨lt_of_le_of_lt (neg_le_neg hh) hx.1, hx.2.trans_le hh⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨n, hn⟩ := PositiveReciprocalSmall |x| (abs_pos.mpr hx)
      have hh : |x| < 1 / (n : ℝ) := abs_lt.mpr (h n)
      linarith
    · rintro rfl n
      change -(1 / (n : ℝ)) < 0 ∧ 0 < 1 / (n : ℝ)
      have hp : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      exact ⟨neg_lt_zero.mpr hp, hp⟩
abbrev NestedOpenIntervalsCanIntersectInSingleton := exercise_1_4_8_b

def NaturalClosedRays (n : ℕ+) : Set ℝ := Set.Ici (n : ℝ)

theorem exercise_1_4_8_c :
    Antitone NaturalClosedRays ∧ (∀ n, IsClosed (NaturalClosedRays n)) ∧
    (∀ n, ¬ BddAbove (NaturalClosedRays n)) ∧ (⋂ n, NaturalClosedRays n) = ∅ := by
  refine ⟨?_, fun _ => isClosed_Ici, ?_, ?_⟩
  · intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact hmn'.trans hx
  · intro n
    rintro ⟨b, hb⟩
    have hx : max b (n : ℝ) + 1 ∈ NaturalClosedRays n := by
      change (n : ℝ) ≤ max b (n : ℝ) + 1
      linarith [le_max_right b (n : ℝ)]
    have := hb hx
    linarith [le_max_left b (n : ℝ)]
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := theorem_1_4_2_i x
    exact (not_lt_of_ge (Set.mem_iInter.mp hx n)) hn
abbrev NestedUnboundedClosedIntervalsCanHaveEmptyIntersection := exercise_1_4_8_c

theorem exercise_1_4_8_d (a b : ℕ+ → ℝ)
    (hf : ∀ N : ℕ+, (⋂ n : ℕ+, ⋂ (_ : n ≤ N), Set.Icc (a n) (b n)).Nonempty) :
    (⋂ n : ℕ+, Set.Icc (a n) (b n)).Nonempty := by
  have h := (isCompact_Icc : IsCompact (Set.Icc (a 1) (b 1))).inter_iInter_nonempty
    (fun n => Set.Icc (a n) (b n)) (fun _ => isClosed_Icc) (by
      intro u
      let N : ℕ+ := (insert 1 u).sup' (by simp) id
      obtain ⟨x, hx⟩ := hf (max 1 N)
      have hh := Set.mem_iInter.mp hx
      refine ⟨x, Set.mem_iInter.mp (hh 1) (le_max_left _ _), ?_⟩
      simp only [Set.mem_iInter]
      intro n hn
      exact Set.mem_iInter.mp (hh n) ((Finset.le_sup' id (Finset.mem_insert_of_mem hn)).trans (le_max_right _ _)))
  exact h.mono Set.inter_subset_right
abbrev FiniteIntersectionsOfClosedBoundedIntervalsForceInfiniteIntersection := exercise_1_4_8_d

end Abbott.UnderstandingAnalysis.Chapter01
