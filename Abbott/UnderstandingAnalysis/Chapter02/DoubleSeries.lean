import Abbott.UnderstandingAnalysis.Chapter02.OpeningSeries

namespace Abbott.UnderstandingAnalysis.Chapter02

noncomputable def DoubleSeriesGridZero (i j : ℕ) : ℝ :=
  if j < i then 0 else if j=i then -1 else (1/2:ℝ)^(j-i)

noncomputable def definition_P053L009 (i j : ℕ+) : ℝ :=
  DoubleSeriesGridZero i.natPred j.natPred
noncomputable abbrev DoubleSeriesGrid := definition_P053L009

theorem DoubleGridRowHasSum (i : ℕ) : HasSum (DoubleSeriesGridZero i) 0 := by
  have hp : (∑ j ∈ Finset.range i, DoubleSeriesGridZero i j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [DoubleSeriesGridZero,Finset.mem_range.mp hj]
  apply (hasSum_nat_add_iff' i).mp
  rw [hp,sub_zero]
  have hs := theorem_P052L008.add (hasSum_ite_eq (0:ℕ) (-2:ℝ))
  have he : (fun k => DoubleSeriesGridZero i (k+i)) =
      (fun k : ℕ => (1/2:ℝ)^k + if k=0 then -2 else 0) := by
    funext k
    by_cases hk : k=0
    · subst k; norm_num [DoubleSeriesGridZero]
    · simp [DoubleSeriesGridZero,hk]
  rw [he]
  simpa using hs

theorem DoubleGridShift (i j : ℕ) : DoubleSeriesGridZero (i+1) (j+1) = DoubleSeriesGridZero i j := by
  simp [DoubleSeriesGridZero]

theorem DoubleGridColumnFiniteSum (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), DoubleSeriesGridZero i j) = -(1/2:ℝ)^j := by
  induction j with
  | zero => norm_num [DoubleSeriesGridZero]
  | succ j ih =>
    rw [Finset.sum_range_succ']
    simp_rw [DoubleGridShift]
    rw [ih]
    simp [DoubleSeriesGridZero,pow_succ]
    ring

theorem DoubleGridColumnHasSum (j : ℕ) :
    HasSum (fun i => DoubleSeriesGridZero i j) (-(1/2:ℝ)^j) := by
  rw [← DoubleGridColumnFiniteSum j]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  have hji : j < i := by simp only [Finset.mem_range] at hi; omega
  simp [DoubleSeriesGridZero,hji]

theorem theorem_P053L127 (i : ℕ+) : HasSum (DoubleSeriesGrid i) 0 :=
  Equiv.pnatEquivNat.hasSum_iff.mpr (DoubleGridRowHasSum i.natPred)
abbrev EachDoubleSeriesRowSumsToZero := theorem_P053L127

theorem theorem_P053L129 : HasSum (fun i : ℕ+ => ∑' j : ℕ+, DoubleSeriesGrid i j) 0 := by
  simpa only [(theorem_P053L127 _).tsum_eq] using (hasSum_zero : HasSum (fun _ : ℕ+ => (0:ℝ)) 0)
abbrev SumOfRowSumsIsZero := theorem_P053L129

theorem theorem_P053L152 (j : ℕ+) :
    HasSum (fun i : ℕ+ => DoubleSeriesGrid i j) (-(1/2:ℝ)^j.natPred) :=
  (Equiv.pnatEquivNat.hasSum_iff (f := fun i : ℕ => DoubleSeriesGridZero i j.natPred)).mpr
    (DoubleGridColumnHasSum j.natPred)
abbrev EachDoubleSeriesColumnHasGeometricSum := theorem_P053L152

theorem theorem_P053L174 : HasSum (fun j : ℕ+ => ∑' i : ℕ+, DoubleSeriesGrid i j) (-2) := by
  simp_rw [(theorem_P053L152 _).tsum_eq]
  exact Equiv.pnatEquivNat.hasSum_iff.mpr theorem_P052L008.neg
abbrev SumOfColumnSumsIsMinusTwo := theorem_P053L174

theorem theorem_P053L183 :
    (∑' i : ℕ+, ∑' j : ℕ+, DoubleSeriesGrid i j) ≠
      ∑' j : ℕ+, ∑' i : ℕ+, DoubleSeriesGrid i j := by
  rw [theorem_P053L129.tsum_eq,theorem_P053L174.tsum_eq]
  norm_num
abbrev IteratedSummationOrderChangesValue := theorem_P053L183

end Abbott.UnderstandingAnalysis.Chapter02
