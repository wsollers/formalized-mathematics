import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Problem 1.11.6 and Note 8: integer multiples and small positive subgroup elements. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open Set

theorem p049_l11 (S : Set ℝ) (hne : S.Nonempty)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hneg : ∀ x ∈ S, -x ∈ S) :
    ∃ G : AddSubgroup ℝ, (G : Set ℝ) = S := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨{ carrier := S
            zero_mem' := ?_
            add_mem' := fun {a b} ha hb => hadd a ha b hb
            neg_mem' := fun {a} ha => hneg a ha }, rfl⟩
  simpa using hadd x hx (-x) (hneg x hx)

abbrev RealSubgroupFromClosureLaws := p049_l11

private theorem subgroupAsMultiples (G : AddSubgroup ℝ) (a : ℝ)
    (h : G = AddSubgroup.closure {a}) :
    (G : Set ℝ) = range (fun n : ℤ => (n : ℝ) * a) := by
  rw [h]
  apply Set.ext
  intro x
  simp only [SetLike.mem_coe, AddSubgroup.mem_closure_singleton, zsmul_eq_mul, mem_range]

theorem exercise_1_11_6 (G : AddSubgroup ℝ) :
    Dense (G : Set ℝ) ∨ ∃ a : ℝ, (G : Set ℝ) = range (fun n : ℤ => (n : ℝ) * a) := by
  rcases G.dense_or_cyclic with hd | ⟨a, ha⟩
  · exact Or.inl hd
  · exact Or.inr ⟨a, subgroupAsMultiples G a ha⟩

abbrev DenseOrIntegerMultiples := exercise_1_11_6

theorem p050_l22_trivial (G : AddSubgroup ℝ) (hG : G = ⊥) :
    (G : Set ℝ) = range (fun n : ℤ => (n : ℝ) * 0) := by
  exact subgroupAsMultiples G 0 (hG.trans AddSubgroup.closure_singleton_zero.symm)

abbrev ZeroSubgroupGeneratedByZero := p050_l22_trivial

theorem p050_l22_inf (G : AddSubgroup ℝ) (hG : G ≠ ⊥) :
    ∃ a, IsGLB {g : ℝ | g ∈ G ∧ 0 < g} a ∧ 0 ≤ a := by
  have hne : {g : ℝ | g ∈ G ∧ 0 < g}.Nonempty := by
    obtain ⟨g, hg, hg0⟩ := G.bot_or_exists_ne_zero.resolve_left hG
    rcases lt_or_gt_of_ne hg0 with h | h
    · exact ⟨-g, G.neg_mem hg, neg_pos.mpr h⟩
    · exact ⟨g, hg, h⟩
  have hl : (0 : ℝ) ∈ lowerBounds {g : ℝ | g ∈ G ∧ 0 < g} :=
    fun _ hg => hg.2.le
  have h := isGLB_csInf hne ⟨0, hl⟩
  exact ⟨_, h, h.2 hl⟩

abbrev InfimumOfPositiveSubgroupElements := p050_l22_inf

theorem p050_l26 (G : AddSubgroup ℝ) (h : IsGLB {g : ℝ | g ∈ G ∧ 0 < g} 0)
    (r s : ℝ) (hrs : r < s) : ∃ g ∈ G, 0 < g ∧ g < s - r := by
  obtain ⟨g, ⟨hg, hg0⟩, _, hg'⟩ := h.exists_between (sub_pos.mpr hrs)
  exact ⟨g, hg, hg0, hg'⟩

abbrev SubgroupElementBelowIntervalLength := p050_l26

theorem p050_l22_zero (G : AddSubgroup ℝ) (h : IsGLB {g : ℝ | g ∈ G ∧ 0 < g} 0) :
    Dense (G : Set ℝ) := by
  apply G.dense_of_not_isolated_zero
  intro ε hε
  simpa only [sub_zero, mem_Ioo] using p050_l26 G h 0 ε hε

abbrev ZeroPositiveInfimumGivesDensity := p050_l22_zero

theorem p050_l23 (G : AddSubgroup ℝ) (a : ℝ)
    (h : IsGLB {g : ℝ | g ∈ G ∧ 0 < g} a) (ha : 0 < a) :
    (G : Set ℝ) = range (fun n : ℤ => (n : ℝ) * a) := by
  have hmin : IsLeast {g : ℝ | g ∈ G ∧ 0 < g} a := by
    refine ⟨?_, h.1⟩
    obtain ⟨x, hx, hax, hx'⟩ := h.exists_between (show a < a + a by linarith)
    rcases hax.eq_or_lt with he | hlt
    · exact he.symm ▸ hx
    · obtain ⟨y, hy, hay, hyx⟩ := h.exists_between hlt
      have hdiff : a ≤ x - y := h.1 ⟨G.sub_mem hx.1 hy.1, sub_pos.mpr hyx⟩
      linarith
  exact subgroupAsMultiples G a (AddSubgroup.cyclic_of_min hmin)

abbrev PositiveInfimumGeneratesSubgroup := p050_l23

theorem p050_l27 (g s : ℝ) (hg : 0 < g) (hs : 0 < s) :
    ∃ m, IsLeast {n : ℕ | 0 < n ∧ s ≤ (n : ℝ) * g} m := by
  refine ⟨⌈s / g⌉₊, ⟨Nat.ceil_pos.mpr (div_pos hs hg),
    (div_le_iff₀ hg).mp (Nat.le_ceil _)⟩, ?_⟩
  intro n hn
  exact Nat.ceil_le.mpr ((div_le_iff₀ hg).mpr hn.2)

abbrev FirstPositiveMultipleReachingEndpoint := p050_l27

theorem p050_l28 (G : AddSubgroup ℝ) (r s g : ℝ) (hr : 0 < r) (hrs : r < s)
    (hg : g ∈ G) (hsmall : g < s - r) (m : ℕ)
    (hm : IsLeast {n : ℕ | 0 < n ∧ s ≤ (n : ℝ) * g} m) :
    ((m : ℝ) - 1) * g ∈ (G : Set ℝ) ∩ Ioo r s := by
  cases m with
  | zero => exact (lt_irrefl 0 hm.1.1).elim
  | succ n =>
    have htop : s ≤ ((n.succ : ℕ) : ℝ) * g := hm.1.2
    rw [Nat.cast_succ, add_mul, one_mul] at htop
    rw [Nat.cast_succ, add_sub_cancel_right]
    refine ⟨?_, by linarith, ?_⟩
    · simpa only [nsmul_eq_mul] using! G.nsmul_mem hg n
    · by_cases hn : n = 0
      · subst n
        simpa using hr.trans hrs
      · exact lt_of_not_ge fun hge =>
          (Nat.not_succ_le_self n) (hm.2 ⟨Nat.pos_of_ne_zero hn, hge⟩)

abbrev PreviousMultipleHitsOpenInterval := p050_l28

end Bruckner.ElementaryRealAnalysis.Chapter01
