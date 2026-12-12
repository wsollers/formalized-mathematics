import Abbott.UnderstandingAnalysis.Chapter02.SeriesExamples27

namespace Abbott.UnderstandingAnalysis.Chapter02

theorem theorem_P087L020 : Set.Infinite (Set.univ : Set (ℕ+ ≃ ℕ+)) := by
  have hi : Function.Injective (fun n : ℕ+ => Equiv.swap 1 n) := by
    intro m n h
    have he := congrArg (fun e : ℕ+ ≃ ℕ+ => e 1) h
    simpa using he
  haveI : Infinite (ℕ+ ≃ ℕ+) := Infinite.of_injective _ hi
  exact Set.infinite_univ
abbrev InfinitelyManyPermutationsOfSeriesIndices := theorem_P087L020

theorem RearrangementRange (a b : ℕ+ → ℝ) (h : IsSeriesRearrangement a b) : Set.range a=Set.range b := by
  obtain ⟨e,he⟩ := h
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨e n,he n⟩
  · rintro ⟨n,rfl⟩
    exact ⟨e.symm n,by simpa using (he (e.symm n)).symm⟩

theorem AlternatingHarmonicOmitsPositiveHalf (n : ℕ+) :
    AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ)) n≠1/2 := by
  intro h
  have he := congrArg abs h
  rw [AlternatingTermAbs,abs_of_pos (by positivity),abs_of_pos (by norm_num)] at he
  have hn : (n:ℝ)=2 := by
    have hh := (div_eq_div_iff (by positivity : (n:ℝ)≠0) (by norm_num : (2:ℝ)≠0)).1 he
    linarith
  have hn' : n=2 := by exact_mod_cast hn
  subst n
  norm_num [AlternatingTerm] at h

theorem theorem_P087L029 : ¬ IsSeriesRearrangement
    (AlternatingTerm (fun n : ℕ+ => 1/(n:ℝ))) TwoPlusOneNegative := by
  intro h
  have hr := RearrangementRange _ _ h
  have hm : (1/2:ℝ)∈Set.range TwoPlusOneNegative := ⟨2,by norm_num [TwoPlusOneNegative]⟩
  rw [← hr] at hm
  obtain ⟨n,hn⟩ := hm
  exact AlternatingHarmonicOmitsPositiveHalf n hn
abbrev ChangingSignsIsNotARearrangement := theorem_P087L029

noncomputable def OmittedNegativeTerms (n : ℕ+) : ℝ :=
  if n.natPred%3=0 then 1/(4*(n.natPred/3:ℕ)+1:ℝ)
  else if n.natPred%3=1 then 1/(4*(n.natPred/3:ℕ)+3:ℝ)
  else -1/(4*(n.natPred/3:ℕ)+4:ℝ)

theorem OmittedNegativeTermsMissHalf (n : ℕ+) : OmittedNegativeTerms n≠ -1/2 := by
  unfold OmittedNegativeTerms
  split_ifs
  · have hh : (0:ℝ)<1/(4*(n.natPred/3:ℕ)+1:ℝ) := by positivity
    linarith
  · have hh : (0:ℝ)<1/(4*(n.natPred/3:ℕ)+3:ℝ) := by positivity
    linarith
  · intro h
    have hh := (div_eq_div_iff (by positivity : (4*(n.natPred/3:ℕ)+4:ℝ)≠0)
      (by norm_num : (2:ℝ)≠0)).1 h
    have hp : (0:ℝ)≤(n.natPred/3:ℕ) := by positivity
    linarith

theorem theorem_P087L039 : ¬ IsSeriesRearrangement
    (AlternatingTerm (fun n : ℕ+ => 1/(n:ℝ))) OmittedNegativeTerms := by
  intro h
  have hr := RearrangementRange _ _ h
  have hm : (-1/2:ℝ)∈Set.range (AlternatingTerm (fun n : ℕ+ => 1/(n:ℝ))) :=
    ⟨2,by norm_num [AlternatingTerm]⟩
  rw [hr] at hm
  obtain ⟨n,hn⟩ := hm
  exact OmittedNegativeTermsMissHalf n hn
abbrev OmittingNegativeTermsIsNotARearrangement := theorem_P087L039

end Abbott.UnderstandingAnalysis.Chapter02
