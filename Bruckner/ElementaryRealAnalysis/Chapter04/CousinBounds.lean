import Bruckner.ElementaryRealAnalysis.Chapter04.Cousin
import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds

/-! §4.5.3. The first proof takes a common bound over a partition.
Exercise 4.5.12 instead joins adjacent intervals before extracting a bound. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

variable {f : ℝ → ℝ} {E : Set ℝ} {a b : ℝ}

theorem p269_l20 (hb : Bornology.IsBounded E) :
    ∃ a b : ℝ, a < b ∧ E ⊆ Icc a b := by
  obtain ⟨r, hr, hsub⟩ := hb.subset_ball_lt 0 0
  rw [Real.ball_eq_Ioo] at hsub
  exact ⟨0 - r, 0 + r, by linarith, hsub.trans Ioo_subset_Icc_self⟩

abbrev EncloseInNondegenerateInterval := @p269_l20

abbrev p269_l21 (f : ℝ → ℝ) (E : Set ℝ) (a b : ℝ) : Set (Set ℝ) :=
  {I | (∃ c d : ℝ, c < d ∧ I = Icc c d) ∧ I ⊆ Icc a b ∧ GloballyBoundedOn f (E ∩ I)}

abbrev BlackIntervals := p269_l21

theorem p269_l24 (hc : IsClosed E) (hf : LocallyBoundedOn f E) (a b : ℝ) :
    CousinCover (BlackIntervals f E a b) a b := by
  refine ⟨fun _ hI => ⟨hI.1, hI.2.1⟩, ?_⟩
  intro x _
  have hlocal : ∃ δ : ℝ, 0 < δ ∧ GloballyBoundedOn f (E ∩ Ioo (x - δ) (x + δ)) := by
    by_cases hx : x ∈ E
    · exact hf x hx
    · obtain ⟨δ, hδ, hdis⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hx
      rw [Real.ball_eq_Ioo] at hdis
      exact ⟨δ, hδ, 0, fun _ ht => (hdis ht.2 ht.1).elim⟩
  obtain ⟨δ, hδ, M, hM⟩ := hlocal
  refine ⟨δ, hδ, ?_⟩
  intro c d hcd hsub hx hlen
  refine ⟨⟨c, d, hcd, rfl⟩, hsub, M, ?_⟩
  rintro t ⟨ht, hl, hr⟩
  exact hM t ⟨ht, by linarith [hx.2], by linarith [hx.1]⟩

abbrev BlackIntervalsGiveCousinCover := @p269_l24

theorem p269_l25 (hc : IsClosed E) (hf : LocallyBoundedOn f E) (hab : a < b) :
    ContainsIntervalPartition (BlackIntervals f E a b) a b := by
  exact lemma_4_26 hab (p269_l24 hc hf a b)

abbrev PartitionIntoBlackIntervals := @p269_l25

private theorem combineBounds {I J : Set ℝ} (hI : GloballyBoundedOn f (E ∩ I))
    (hJ : GloballyBoundedOn f (E ∩ J)) : GloballyBoundedOn f (E ∩ (I ∪ J)) := by
  obtain ⟨M, hM⟩ := hI
  obtain ⟨N, hN⟩ := hJ
  refine ⟨max M N, ?_⟩
  rintro t ⟨ht, ht' | ht'⟩
  · exact (hM t ⟨ht, ht'⟩).trans (le_max_left _ _)
  · exact (hN t ⟨ht, ht'⟩).trans (le_max_right _ _)

theorem p269_l26 {n : ℕ} {I : ℕ → Set ℝ}
    (h : ∀ i < n, GloballyBoundedOn f (E ∩ I i)) :
    GloballyBoundedOn f (E ∩ ⋃ i < n, I i) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rw [biUnion_lt_succ I n]
    exact combineBounds (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

abbrev CombineFinitelyManyLocalBounds := @p269_l26

theorem p269_l16 (hc : IsClosed E) (hb : Bornology.IsBounded E)
    (hf : LocallyBoundedOn f E) : GloballyBoundedOn f E := by
  obtain ⟨a, b, hab, hsub⟩ := p269_l20 hb
  obtain ⟨n, x, hp, hmem⟩ := p269_l25 hc hf hab
  have h : GloballyBoundedOn f (E ∩ Icc a b) := by
    rw [(p268_l06 hp).1]
    exact p269_l26 (I := fun i => Icc (x i) (x (i + 1))) (n := n)
      (fun i hi => (hmem i hi).2.2)
  rwa [inter_eq_self_of_subset_left hsub] at h

abbrev LocalBoundsGlobalByCousinPartition := @p269_l16

theorem exercise_4_5_12 (hc : IsClosed E) (hb : Bornology.IsBounded E)
    (hf : LocallyBoundedOn f E) : GloballyBoundedOn f E := by
  obtain ⟨a, b, hab, hsub⟩ := p269_l20 hb
  have hfull : Icc a b ∈ BlackIntervals f E a b := by
    refine exercise_4_5_11 hab (p269_l24 hc hf a b) ?_
    intro α β γ hαβ hβγ h₁ h₂
    refine ⟨⟨α, γ, hαβ.trans hβγ, rfl⟩, ?_⟩
    rw [← Icc_union_Icc_eq_Icc hαβ.le hβγ.le]
    exact ⟨union_subset h₁.2.1 h₂.2.1, combineBounds h₁.2.2 h₂.2.2⟩
  have h := hfull.2.2
  rwa [inter_eq_self_of_subset_left hsub] at h

abbrev LocalBoundsGlobalByJoiningBlackIntervals := @exercise_4_5_12

end Bruckner.ElementaryRealAnalysis.Chapter04
