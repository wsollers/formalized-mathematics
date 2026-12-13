import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! §6.4.1. The book excludes degenerate intervals (A-2), but `⊂` allows equality
(A-3). Index `k` records move `I_{k+1}`. Thus A plays at `2*n` and B at `2*n+1`.
The strategies exhibited here need only the round number and the preceding move.
Their winning condition quantifies over *all* compatible legal plays. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set

noncomputable section

structure CategoryInterval where
  left : ℝ
  right : ℝ
  lt : left < right

def CategoryInterval.carrier (J : CategoryInterval) : Set ℝ := Icc J.left J.right

theorem categoryIntervalInside {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ J : CategoryInterval, J.carrier ⊆ U := by
  obtain ⟨a, b, hab, hsub⟩ := ho.exists_Ioo_subset hne
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  exact ⟨⟨c, d, hcd⟩, (Icc_subset_Ioo hac hdb).trans hsub⟩

theorem categoryNestedIntersection (I : ℕ → CategoryInterval)
    (h : ∀ k, (I (k + 1)).carrier ⊆ (I k).carrier) :
    (⋂ k, (I k).carrier).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => (I k).carrier) h (fun k => nonempty_Icc.mpr (I k).lt.le)
    isCompact_Icc (fun _ => isClosed_Icc)

structure p379_l08 where
  move : ℕ → CategoryInterval
  legal : ∀ k, (move (k + 1)).carrier ⊆ (move k).carrier

abbrev CategoryPlay := p379_l08

theorem p379_l11 (P : CategoryPlay) :
    Antitone (fun k => (P.move k).carrier) ∧
    (⋂ k, (P.move k).carrier).Nonempty :=
  ⟨antitone_nat_of_succ_le P.legal, categoryNestedIntersection P.move P.legal⟩

abbrev LegalPlaysHaveNestedIntervalsAndACommonPoint := p379_l11

def p379_l13 (A : Set ℝ) (P : CategoryPlay) : Prop :=
  (A ∩ ⋂ k, (P.move k).carrier).Nonempty

abbrev FirstPlayerWins := p379_l13

theorem p379_l20 (A : Set ℝ) (P : CategoryPlay) :
    ¬ FirstPlayerWins A P ↔ (⋂ k, (P.move k).carrier) ⊆ Aᶜ := by
  constructor
  · exact fun h _ hx ha => h ⟨_, ha, hx⟩
  · rintro h ⟨x, ha, hx⟩
    exact h hx ha

abbrev SecondPlayerWinsExactlyOnComplement := p379_l20

structure CategoryStrategy where
  first : CategoryInterval
  reply : ℕ → CategoryInterval → CategoryInterval
  legal : ∀ n J, (reply n J).carrier ⊆ J.carrier

/-- A's reply to `I_{2n+2}` is `I_{2n+3}`. B is unrestricted apart from legality. -/
def CategoryStrategy.follows (σ : CategoryStrategy) (P : CategoryPlay) : Prop :=
  P.move 0 = σ.first ∧ ∀ n, P.move (2 * n + 2) = σ.reply n (P.move (2 * n + 1))

def p380_l15 (A : Set ℝ) (σ : CategoryStrategy) : Prop :=
  ∀ P : CategoryPlay, σ.follows P → FirstPlayerWins A P

abbrev WinningFirstStrategy := p380_l15

/-- Every legal choice of B replies generates an actual play against σ. -/
theorem p380_l16 (σ : CategoryStrategy) (τ : ℕ → CategoryInterval → CategoryInterval)
    (hτ : ∀ n J, (τ n J).carrier ⊆ J.carrier) :
    ∃ P : CategoryPlay, σ.follows P ∧
      ∀ n, P.move (2 * n + 1) = τ n (P.move (2 * n)) := by
  let I : ℕ → CategoryInterval := Nat.rec (motive := fun _ => CategoryInterval) σ.first fun k J =>
    if k % 2 = 0 then τ (k / 2) J else σ.reply (k / 2) J
  have step (k : ℕ) : I (k + 1) =
      if k % 2 = 0 then τ (k / 2) (I k) else σ.reply (k / 2) (I k) := rfl
  have hI (k : ℕ) : (I (k + 1)).carrier ⊆ (I k).carrier := by
    rw [step]
    split
    · exact hτ _ _
    · exact σ.legal _ _
  refine ⟨⟨I, hI⟩, ⟨rfl, ?_⟩, ?_⟩
  · intro n
    change I (2 * n + 1 + 1) = σ.reply n (I (2 * n + 1))
    rw [step, if_neg (by omega : (2 * n + 1) % 2 ≠ 0),
      show (2 * n + 1) / 2 = n by omega]
  · intro n
    change I (2 * n + 1) = τ n (I (2 * n))
    rw [step, if_pos (by omega : (2 * n) % 2 = 0), show (2 * n) / 2 = n by omega]

abbrev EveryLegalOpponentCanPlay := p380_l16

theorem categoryStrategyHits {A : Set ℝ} {σ : CategoryStrategy} (hσ : WinningFirstStrategy A σ) :
    A.Nonempty := by
  obtain ⟨P, hP, _⟩ := p380_l16 σ (fun _ J => J) (fun _ _ => Subset.rfl)
  obtain ⟨x, hx, _⟩ := hσ P hP
  exact ⟨x, hx⟩

theorem example_6_6 {A : Set ℝ} {a b : ℝ} (hab : a < b) (hA : Ioo a b ⊆ A) :
    (∃ J : CategoryInterval, J.carrier ⊆ Ioo a b) ∧
    ∀ P : CategoryPlay, (P.move 0).carrier ⊆ Ioo a b → FirstPlayerWins A P := by
  refine ⟨categoryIntervalInside isOpen_Ioo (nonempty_Ioo.mpr hab), ?_⟩
  intro P hP
  obtain ⟨x, hx⟩ := (p379_l11 P).2
  exact ⟨x, hA (hP (mem_iInter.mp hx 0)), hx⟩

abbrev OpeningInsideAnIntervalForcesVictory := @example_6_6

theorem p379_l25 {A : Set ℝ} (h : ¬ Dense Aᶜ) :
    ∃ σ : CategoryStrategy, WinningFirstStrategy A σ := by
  have hne : (interior A).Nonempty :=
    nonempty_iff_ne_empty.mpr fun he => h (interior_eq_empty_iff_dense_compl.mp he)
  obtain ⟨a, b, hab, hsub⟩ := isOpen_interior.exists_Ioo_subset hne
  obtain ⟨⟨J, hJ⟩, hw⟩ := example_6_6 hab (hsub.trans interior_subset)
  refine ⟨⟨J, fun _ K => K, fun _ _ => Subset.rfl⟩, ?_⟩
  intro P hP
  apply hw P
  rw [hP.1]
  exact hJ

abbrev NondenseOpponentAllowsWinningOpening := @p379_l25

end

end Bruckner.ElementaryRealAnalysis.Chapter06
