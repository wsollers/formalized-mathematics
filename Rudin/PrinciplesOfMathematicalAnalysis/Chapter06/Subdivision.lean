import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.IntegralAlgebra

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_eq_of_sums (H : RSIntegrable f α a b) (v : ℝ)
    (h : ∀ P, LowerSum f α P a b ≤ v ∧ v ≤ UpperSum f α P a b) :
    RSIntegral f α a b = v := by
  obtain ⟨L,U⟩ := definition_6_2_exists H.1 H.2.1 H.2.2.1
  exact le_antisymm (L.2 (forall_mem_range.mpr fun P => (h P).1))
    ((U.2 (forall_mem_range.mpr fun P => (h P).2)).trans_eq H.2.2.2.symm)
noncomputable abbrev ValueTrappedBetweenAllSums := @helper_eq_of_sums

theorem helper_singleton (f α : ℝ → ℝ) (a : ℝ) :
    RSIntegrable f α a a ∧ RSIntegral f α a a = 0 := by
  have h : MonotoneOn α (Icc a a) := by simp
  refine helper_bracket le_rfl h ⟨|f a|,by simp⟩ 0 (fun ε he => ⟨[],?_⟩)
  simp [UpperSum,LowerSum,definition_6_2_upper,definition_6_2_lower,CellSum,helper_sum,he.le]
noncomputable abbrev IntegralOnSingleton := @helper_singleton

theorem helper_cut_sums (P : List ℝ) (f α : ℝ → ℝ) (l : a < c) (r : c < b) :
    LowerSum f α (c::P) a b = LowerSum f α P a c + LowerSum f α P c b ∧
    UpperSum f α (c::P) a b = UpperSum f α P a c + UpperSum f α P c b := by
  unfold LowerSum UpperSum definition_6_2_lower definition_6_2_upper
  simp only [helper_cons,if_pos (And.intro l r),and_self]
noncomputable abbrev DarbouxSumsSplitAtCut := @helper_cut_sums

theorem theorem_6_12_c (H : RSIntegrable f α a b) (l : a ≤ c) (r : c ≤ b) :
    RSIntegrable f α a c ∧ RSIntegrable f α c b ∧
    RSIntegral f α a c + RSIntegral f α c b = RSIntegral f α a b := by
  rcases l.eq_or_lt with e|l
  · subst c
    exact ⟨(helper_singleton _ _ _).1,H,by rw [(helper_singleton _ _ _).2,zero_add]⟩
  rcases r.eq_or_lt with e|r
  · subst c
    exact ⟨H,(helper_singleton _ _ _).1,by rw [(helper_singleton _ _ _).2,add_zero]⟩
  have L := H.2.1.mono (Icc_subset_Icc le_rfl r.le)
  have R := H.2.1.mono (Icc_subset_Icc l.le le_rfl)
  have X := helper_restrict H.2.2.1 le_rfl r.le
  have Y := helper_restrict H.2.2.1 l.le le_rfl
  have A (P : List ℝ) := theorem_6_4 H.2.1 H.2.2.1
    (show Refines a b (c::P) P from (definition_6_3_common [c] P a b).2)
  have T (ε : ℝ) (he : 0 < ε) :
      ∃ P, Gap f α a c P < ε ∧ Gap f α c b P < ε := by
    obtain ⟨P,J⟩ := helper_gap_small H he
    obtain ⟨p,q⟩ := A P
    obtain ⟨i,j⟩ := helper_cut_sums P f α l r
    unfold Gap helper_gap_size at *
    exact ⟨P,by linarith [theorem_6_5_cross r.le R Y P P],
      by linarith [theorem_6_5_cross l.le L X P P]⟩
  have U := (theorem_6_6 l.le L X).mpr fun ε he =>
    (T ε he).imp fun _ h => h.1
  have V := (theorem_6_6 r.le R Y).mpr fun ε he =>
    (T ε he).imp fun _ h => h.2
  refine ⟨U,V,(helper_eq_of_sums H _ (fun P => ?_)).symm⟩
  obtain ⟨p,q⟩ := A P
  obtain ⟨i,j⟩ := helper_cut_sums P f α l r
  obtain ⟨u,v⟩ := helper_sandwich U P
  obtain ⟨s,t⟩ := helper_sandwich V P
  constructor <;> linarith
noncomputable abbrev SubdivisionAndRestriction := @theorem_6_12_c

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
