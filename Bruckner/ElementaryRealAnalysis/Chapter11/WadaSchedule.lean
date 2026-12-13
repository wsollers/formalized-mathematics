import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! §11.10, PDF p. 705 (printed p. 683). Schedule one pond per target
and obtain a uniform approximation stage on the remaining land. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter11.Wada

open Set Metric

theorem schedule :
    ∃ (B : ℕ → Set (Rn 2)) (c : ℕ → Fin 3), (∀ n, IsOpen (B n)) ∧
      ∀ (x : Rn 2) (ε : ℝ) (i : Fin 3), 0 < ε →
        ∃ n, c n = i ∧ x ∈ B n ∧ B n ⊆ ball x ε := by
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_seq_basis (Rn 2)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × Fin 3)
  refine ⟨fun n => D (e n).1, fun n => (e n).2,
    fun n => hD.isOpen (mem_range_self (e n).1), ?_⟩
  intro x ε i hε
  obtain ⟨S, ⟨m, rfl⟩, hx, hsub⟩ := hD.exists_subset_of_mem_open
    (mem_ball_self hε : x ∈ ball x ε) isOpen_ball
  obtain ⟨n, hn⟩ := he (m, i)
  refine ⟨n, ?_⟩
  change (e n).2 = i ∧ x ∈ D (e n).1 ∧ D (e n).1 ⊆ ball x ε
  rw [hn]
  exact ⟨rfl, hx, hsub⟩

theorem near {B : ℕ → Set (Rn 2)} {c : ℕ → Fin 3}
    (hB : ∀ n, IsOpen (B n))
    (hb : ∀ (x : Rn 2) (ε : ℝ) (i : Fin 3), 0 < ε →
      ∃ n, c n = i ∧ x ∈ B n ∧ B n ⊆ ball x ε)
    {U : ℕ → Fin 3 → Set (Rn 2)}
    (ho : ∀ k i, IsOpen (U k i))
    (hg : ∀ k i, closure (U k i) ⊆ U (k + 1) i)
    (hi : ∀ k i, closure (U k i) ⊆ ball 0 1)
    (hit : ∀ k, ((B k ∩ ball 0 1) \ ⋃ j, closure (U k j)).Nonempty →
      (B k ∩ U (k + 1) (c k)).Nonempty) :
    ∀ i, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x ∈ closedBall (0 : Rn 2) 1 \ (⋃ j, U k j),
      ∃ y ∈ U k i, dist x y < ε := by
  intro i ε hε
  let V (k : ℕ) : Set (Rn 2) :=
    (ball 0 1 ∩ ⋃ j, U k j) ∪ ⋃ y ∈ U k i, ball y ε
  have hopen (k : ℕ) : IsOpen (V k) :=
    (isOpen_ball.inter (isOpen_iUnion (ho k))).union
      (isOpen_biUnion fun _ _ => isOpen_ball)
  have hmono : Monotone V := by
    apply monotone_nat_of_le_succ
    intro k
    have inc (j : Fin 3) : U k j ⊆ U (k + 1) j := subset_closure.trans (hg k j)
    exact union_subset_union (inter_subset_inter Subset.rfl (iUnion_mono inc))
      (biUnion_subset_biUnion_left (inc i))
  have hcover : closedBall (0 : Rn 2) 1 ⊆ ⋃ k, V k := by
    intro x hx
    obtain ⟨k, hk, hxB, hsub⟩ := hb x ε i hε
    refine mem_iUnion.mpr ⟨k + 1, ?_⟩
    by_cases hw : x ∈ ⋃ j, closure (U k j)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hw
      exact Or.inl ⟨hi k j hj, mem_iUnion.mpr ⟨j, hg k j hj⟩⟩
    -- Even at the shore, the open target minus the closed ponds meets the island.
    have hc : IsClosed (⋃ j, closure (U k j)) :=
      isClosed_iUnion_of_finite fun _ => isClosed_closure
    rw [← closure_ball (0 : Rn 2) one_ne_zero] at hx
    obtain ⟨z, hz, hzI⟩ := _root_.mem_closure_iff.mp hx _ ((hB k).sdiff hc) ⟨hxB, hw⟩
    obtain ⟨y, hy, hyU⟩ := hit k ⟨z, ⟨hz.1, hzI⟩, hz.2⟩
    rw [hk] at hyU
    refine Or.inr (mem_iUnion₂.mpr ⟨y, hyU, ?_⟩)
    rw [mem_ball, dist_comm]
    exact mem_ball.mp (hsub hy)
  obtain ⟨k, hk⟩ := (isCompact_closedBall (0 : Rn 2) 1).elim_directed_cover
    V hopen hcover hmono.directed_le
  refine ⟨k, ?_⟩
  rintro x ⟨hx, hdry⟩
  rcases hk hx with hw | hclose
  · exact (hdry hw.2).elim
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hclose
  exact ⟨y, hy, mem_ball.mp hxy⟩

end Bruckner.ElementaryRealAnalysis.Chapter11.Wada
