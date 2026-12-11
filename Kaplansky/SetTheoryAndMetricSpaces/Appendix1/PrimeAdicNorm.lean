import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix1

theorem primeAdicIntegerNorm (p : ℕ) [Fact p.Prime] :
    ∃ N : AddGroupNorm ℤ,
      (∀ a, N a = if a = 0 then 0 else (2 : ℝ)^(-(padicValInt p a : ℤ))) ∧
      (∀ a b, N (a+b) ≤ max (N a) (N b)) := by
  let n : ℤ → ℝ := fun a => if a = 0 then 0 else (2 : ℝ)^(-(padicValInt p a : ℤ))
  have hn : ∀ a, 0 ≤ n a := by
    intro a
    dsimp [n]
    split_ifs
    · exact le_rfl
    · exact le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
  have hneg : ∀ a, n (-a) = n a := by
    intro a
    simp [n,padicValInt]
  have htri : ∀ a b, n (a+b) ≤ max (n a) (n b) := by
    intro a b
    by_cases ha : a = 0
    · subst a; simp [n]
    by_cases hb : b = 0
    · subst b; simp [n]
    by_cases hab : a+b = 0
    · rw [hab]; simpa [n] using le_max_of_le_left (hn a)
    have hv : min (padicValInt p a : ℤ) (padicValInt p b : ℤ) ≤
        (padicValInt p (a+b) : ℤ) := by
      have hh := padicValRat.min_le_padicValRat_add (p := p)
        (q := (a : ℚ)) (r := (b : ℚ)) (by exact_mod_cast hab)
      simpa only [← Int.cast_add,padicValRat.of_int] using hh
    simp only [n,if_neg ha,if_neg hb,if_neg hab]
    rcases le_total (padicValInt p a) (padicValInt p b) with h | h
    · apply le_max_of_le_left
      apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [min_eq_left (by exact_mod_cast h)] at hv
      exact neg_le_neg hv
    · apply le_max_of_le_right
      apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [min_eq_right (by exact_mod_cast h)] at hv
      exact neg_le_neg hv
  let N : AddGroupNorm ℤ :=
    { toFun := n
      map_zero' := by simp [n]
      add_le' := fun a b => (htri a b).trans (max_le (le_add_of_nonneg_right (hn b)) (le_add_of_nonneg_left (hn a)))
      neg' := hneg
      eq_zero_of_map_eq_zero' := by
        intro a ha
        by_contra h
        have : 0 < n a := by
          simp only [n,if_neg h]
          exact zpow_pos (by norm_num : (0 : ℝ) < 2) _
        exact (ne_of_gt this) ha }
  exact ⟨N,fun _ => rfl,htri⟩
abbrev PrimeAdicIntegerNorm := primeAdicIntegerNorm


theorem primeAdicUltrametric (p : ℕ) [Fact p.Prime] :
    (∃ m : MetricSpace ℤ, @IsUltrametricDist ℤ m.toDist ∧
      ∀ a b, @dist ℤ m.toDist a b =
        if a = b then 0 else (2 : ℝ)^(-(padicValInt p (a-b) : ℤ))) ∧
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → padicValInt p a ≠ padicValInt p b →
      padicValInt p (a+b) = min (padicValInt p a) (padicValInt p b)) := by
  constructor
  · obtain ⟨N,hN,htri⟩ := primeAdicIntegerNorm p
    letI := N.toNormedAddCommGroup
    refine ⟨inferInstance,?_,?_⟩
    · constructor
      intro a b c
      simp only [dist_eq_norm]
      change N (a-c) ≤ max (N (a-b)) (N (b-c))
      simpa only [sub_add_sub_cancel] using htri (a-b) (b-c)
    · intro a b
      rw [dist_eq_norm]
      change N (a-b) = _
      simp only [hN,sub_eq_zero]
  · intro a b ha hb hval
    have hab : a+b ≠ 0 := by
      intro h
      have ha' : a = -b := eq_neg_of_add_eq_zero_left h
      apply hval
      simp [ha',padicValInt]
    have hv := padicValRat.add_eq_min (p := p) (q := (a : ℚ)) (r := (b : ℚ))
      (by exact_mod_cast hab) (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by simp only [padicValRat.of_int]; exact_mod_cast hval)
    simp only [← Int.cast_add,padicValRat.of_int] at hv
    exact_mod_cast hv
abbrev PrimeAdicUltrametric := primeAdicUltrametric
end Kaplansky.SetTheoryAndMetricSpaces.Appendix1
