import Wilansky.TopologyForAnalysis.Appendix.CoverConsequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter05 Chapter08

private def columns : TopologicalSpace (ℝ × ℕ) where
  IsOpen U := ∀ x : ℝ, ∀ m n : ℕ, m ≤ n → (x,n) ∈ U → (x,m) ∈ U
  isOpen_univ _ _ _ _ _ := trivial
  isOpen_inter _ _ left right x m n le hit :=
    ⟨left x m n le hit.1,right x m n le hit.2⟩
  isOpen_sUnion family opened x m n le hit := by
    obtain ⟨U,member,inside⟩ := mem_sUnion.mp hit
    exact mem_sUnion.mpr ⟨U,member,opened U member x m n le inside⟩

local instance : TopologicalSpace (ℝ × ℕ) := columns

private theorem closedCompactEmpty (K : Set (ℝ × ℕ)) (closed : IsClosed K)
    (compact : IsCompact K) : K = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,n⟩ member
  let strips := fun b : ℕ => {p : ℝ × ℕ | p.2 < b}
  obtain ⟨indices,cover⟩ := compact.elim_finite_subcover strips
    (fun _ _ _ _ earlier inside => lt_of_le_of_lt earlier inside)
    (fun p _ => mem_iUnion.mpr ⟨p.2 + 1,Nat.lt_succ_self _⟩)
  let height := max n (indices.sup id)
  have high : (x,height) ∈ K := by
    by_contra outside
    exact closed.isOpen_compl x n height (le_max_left _ _) outside member
  obtain ⟨b,selected,later⟩ := mem_iUnion₂.mp (cover high)
  exact not_lt_of_ge ((Finset.le_sup (f := id) selected).trans (le_max_right n _)) later

private theorem emptyCobase : Hemicompact (ℝ × ℕ) := by
  refine ⟨{∅},countable_singleton _,?_,?_⟩
  · intro K member
    rw [mem_singleton_iff.mp member]
    exact ⟨isClosed_empty,isCompact_empty⟩
  · intro K valid
    exact ⟨∅,rfl,(closedCompactEmpty K valid.1 valid.2).le⟩

theorem p366_l29_counterexample : @Hemicompact (ℝ × ℕ) columns ∧
    ¬ @LindelofSpace (ℝ × ℕ) columns := by
  refine ⟨emptyCobase,fun small => ?_⟩
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  have projection : Continuous (Prod.fst : ℝ × ℕ → ℝ) :=
    continuous_def.mpr fun _ _ _ _ _ _ member => member
  exact problem_5_3_5 (X := ℝ)
    (LindelofSpace.of_continuous_surjective projection (fun x => ⟨(x,0),rfl⟩))
abbrev EmptyClosedCompactTestsNeedNotGiveLindelof := p366_l29_counterexample

theorem p376_l26_counterexample : @Hemicompact (ℝ × ℕ) columns ∧
    ¬ @SigmaCompactSpace (ℝ × ℕ) columns :=
  ⟨emptyCobase,fun _ => p366_l29_counterexample.2 inferInstance⟩
abbrev EmptyClosedCompactTestsNeedNotGiveSigmaCompact := p376_l26_counterexample

-- `[R0Space X]` added because of Errata Wilansky-084.
theorem p366_l29_corrected {X : Type*} [TopologicalSpace X] [R0Space X]
    (hemi : Hemicompact X) : LindelofSpace X := by
  haveI := p376_l26_corrected hemi
  infer_instance
abbrev SymmetricHemicompactSpacesLindelof := @p366_l29_corrected

end Wilansky.TopologyForAnalysis.Appendix
