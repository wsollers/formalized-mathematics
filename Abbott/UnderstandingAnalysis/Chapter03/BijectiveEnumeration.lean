import Abbott.UnderstandingAnalysis.Chapter03.IsolatedRemainder

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem FreshChoice (x : ℝ) (q : ℚ) {n : ℕ} (u : Fin n → ℚ) :
    ∃ b : ℚ, b ∉ range u ∧ (b = q ∨ (q ∈ range u ∧ x+1 < (b:ℝ))) := by
  by_cases h : q ∈ range u
  · obtain ⟨a,ha,_⟩ := exists_rat_btwn (show x+1 < x+2 by linarith)
    obtain ⟨M,hM⟩ := (finite_range u).bddAbove
    obtain ⟨b,hb₀⟩ := exists_gt (max a M)
    have hb := (le_max_left _ _).trans_lt hb₀
    have hb' : b ∉ range u := fun h => hb₀.not_ge ((hM h).trans (le_max_right _ _))
    exact ⟨b,hb',Or.inr ⟨h,ha.trans (Rat.cast_lt.mpr hb)⟩⟩
  exact ⟨q,h,Or.inl rfl⟩

noncomputable def FreshList (x : ℝ) (r : ℕ → ℚ) (n : ℕ) : ℚ :=
  Classical.choose (FreshChoice x (r n) (fun k : Fin n => FreshList x r k.val))
termination_by n
decreasing_by all_goals omega

theorem FreshListSpec (x : ℝ) (r : ℕ → ℚ) (n : ℕ) :
    FreshList x r n ∉ range (fun k : Fin n => FreshList x r k.val) ∧
    (FreshList x r n = r n ∨ (r n ∈ range (fun k : Fin n => FreshList x r k.val) ∧
      x+1 < (FreshList x r n : ℝ))) := by
  rw [FreshList]
  exact Classical.choose_spec (FreshChoice x (r n) (fun k : Fin n => FreshList x r k.val))

theorem FreshOccurrence (x : ℝ) (r : ℕ → ℚ) (n : ℕ) :
    ∃ k ≤ n, FreshList x r k = r n := by
  rcases (FreshListSpec x r n).2 with he|⟨⟨k,hk⟩,_⟩
  · exact ⟨n,le_rfl,he⟩
  · exact ⟨k.val,k.isLt.le,hk⟩

theorem theorem_P118L032 (x : ℝ) (hx : Irrational x) :
    ∃ s : ℕ ≃ ℚ, x ∈ (RationalBalls s)ᶜ ∧ ¬ Perfect (RationalBalls s)ᶜ := by
  obtain ⟨r,hr,hm,hn⟩ := theorem_P118L031 x hx
  have hi : Function.Injective (FreshList x r) := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact ((FreshListSpec x r j).1 ⟨⟨i,h⟩,he⟩).elim
    · exact h
    · exact ((FreshListSpec x r i).1 ⟨⟨j,h⟩,he.symm⟩).elim
  have hs : Function.Surjective (FreshList x r) := by
    intro q
    obtain ⟨n,rfl⟩ := hr q
    obtain ⟨k,_,hk⟩ := FreshOccurrence x r n
    exact ⟨k,hk⟩
  have hsub : RationalBalls r ⊆ RationalBalls (FreshList x r) := by
    intro y hy
    obtain ⟨n,h⟩ := mem_iUnion.mp hy
    obtain ⟨k,hk,he⟩ := FreshOccurrence x r n
    refine mem_iUnion.mpr ⟨k,?_⟩
    rw [he]
    exact ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_le_succ hk)) h
  have hkeep : x ∈ (RationalBalls (FreshList x r))ᶜ := by
    intro h
    obtain ⟨n,hh⟩ := mem_iUnion.mp h
    rcases (FreshListSpec x r n).2 with he|⟨_,hlt⟩
    · rw [he] at hh
      exact hm (mem_iUnion.mpr ⟨n,hh⟩)
    · rw [mem_ball,Real.dist_eq,abs_lt] at hh
      linarith [show (1/2:ℝ)^(n+1) ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
  exact ⟨Equiv.ofBijective _ ⟨hi,hs⟩,hkeep,fun hp =>
    hn (derivedSet_mono _ _ (compl_subset_compl.mpr hsub) (hp.acc x hkeep))⟩
abbrev BijectiveEnumerationCanLeaveIsolates := @theorem_P118L032

end Abbott.UnderstandingAnalysis.Chapter03
