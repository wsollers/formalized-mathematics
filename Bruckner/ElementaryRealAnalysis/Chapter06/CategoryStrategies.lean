import Bruckner.ElementaryRealAnalysis.Chapter06.CategoryGame
import Bruckner.ElementaryRealAnalysis.Chapter06.NowhereDense
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Choose

/-! §6.4.1. `Q 0` is `Q₁`. On replying to B's `(n+1)`st move A avoids
`Q 0, …, Q n`, so `Q₁` is avoided both on opening and on A's first reply. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set
open Bruckner.ElementaryRealAnalysis.Chapter04 (RationalPoints)

theorem categoryRefine {E : Set ℝ} (hE : IsNowhereDense E) (J : CategoryInterval) :
    ∃ I : CategoryInterval, I.carrier ⊆ J.carrier ∧ Disjoint I.carrier E := by
  obtain ⟨a, b, hab, hsub, hd⟩ := (definition_6_3 E).mp hE _ _ J.lt
  obtain ⟨I, hI⟩ := categoryIntervalInside isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨I, hI.trans (hsub.trans Ioo_subset_Icc_self),
    (disjoint_iff_inter_eq_empty.mpr hd).symm.mono_left hI⟩

theorem p380_l31 (Q : ℕ → Set ℝ) :
    (∀ n : ℕ, ∀ J : CategoryInterval, ∃ I : CategoryInterval,
      I.carrier ⊆ J.carrier ∧ ∀ k ≤ n, Disjoint I.carrier (Q k)) ↔
    (∀ k, IsNowhereDense (Q k)) := by
  constructor
  · intro h k
    change interior (closure (Q k)) = ∅
    by_contra hne
    obtain ⟨J, hJ⟩ := categoryIntervalInside isOpen_interior (nonempty_iff_ne_empty.mpr hne)
    obtain ⟨I, hI, hd⟩ := h k J
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr I.lt
    have hc : x ∈ closure (Q k) := interior_subset (hJ (hI (Ioo_subset_Icc_self hx)))
    obtain ⟨y, hy, hyQ⟩ := mem_closure_iff.mp hc _ isOpen_Ioo hx
    exact disjoint_left.mp (hd k le_rfl) (Ioo_subset_Icc_self hy) hyQ
  · intro h n J
    have hnd := theorem_6_5 (Iic n) (finite_le_nat n) Q (fun i _ => h i)
    obtain ⟨I, hI, hd⟩ := categoryRefine hnd J
    exact ⟨I, hI, fun k hk => hd.mono_right (fun _ hx => mem_iUnion.mpr
      ⟨k, mem_iUnion.mpr ⟨hk, hx⟩⟩)⟩

abbrev FinitePrefixAvoidanceIffEachNowhereDense := p380_l31

theorem p380_l26 (Q : ℕ → Set ℝ) (P : CategoryPlay)
    (h : ∀ n, Disjoint (P.move (2 * n + 2)).carrier (Q n)) :
    (⋂ k, (P.move k).carrier).Nonempty ∧
      Disjoint (⋂ k, (P.move k).carrier) (⋃ n, Q n) := by
  refine ⟨(p379_l11 P).2, disjoint_left.mpr ?_⟩
  intro x hx hq
  obtain ⟨n, hn⟩ := mem_iUnion.mp hq
  exact disjoint_left.mp (h n) (mem_iInter.mp hx _) hn

abbrev AvoidedSetsMissAllCommonPoints := p380_l26

theorem p380_l21 (Q : ℕ → Set ℝ)
    (h : ∀ n : ℕ, ∀ J : CategoryInterval, ∃ I : CategoryInterval,
      I.carrier ⊆ J.carrier ∧ ∀ k ≤ n, Disjoint I.carrier (Q k))
    (I : CategoryInterval) :
    ∃ σ : CategoryStrategy, σ.first = I ∧
      (∀ n J k, k ≤ n → Disjoint (σ.reply n J).carrier (Q k)) ∧
      WinningFirstStrategy ((⋃ n, Q n)ᶜ ∩ I.carrier) σ := by
  choose reply hsub hmiss using h
  refine ⟨⟨I, reply, hsub⟩, rfl, hmiss, ?_⟩
  intro P hP
  have hd (n : ℕ) : Disjoint (P.move (2 * n + 2)).carrier (Q n) := by
    rw [hP.2 n]
    exact hmiss n _ n le_rfl
  obtain ⟨⟨x, hx⟩, hdisj⟩ := p380_l26 Q P hd
  have hx0 := mem_iInter.mp hx 0
  rw [hP.1] at hx0
  exact ⟨x, ⟨disjoint_left.mp hdisj hx, hx0⟩, hx⟩

abbrev PrefixAvoidanceWinsInsideOpening := p380_l21

theorem p380_l28 {B : Set ℝ} (Q : ℕ → Set ℝ) (hB : B = ⋃ n, Q n)
    (hQ : ∀ n, IsNowhereDense (Q n)) :
    ∃ σ : CategoryStrategy, WinningFirstStrategy Bᶜ σ := by
  obtain ⟨I, _, _⟩ := categoryRefine (hQ 0) ⟨0, 1, zero_lt_one⟩
  obtain ⟨σ, _, _, hw⟩ := p380_l21 Q ((p380_l31 Q).mpr hQ) I
  rw [hB]
  refine ⟨σ, ?_⟩
  intro P hP
  obtain ⟨x, hx, hcommon⟩ := hw P hP
  exact ⟨x, hx.1, hcommon⟩

abbrev NowhereDenseUnionGivesOpponentWinningStrategy := @p380_l28

theorem p379_l29 :
    Dense RationalPointsᶜ ∧ Dense RationalPoints ∧
    ∃ q : ℕ → ℝ, RationalPoints = range q ∧ RationalPoints = ⋃ n, {q n} := by
  have hc : RationalPoints.Countable := countable_range _
  obtain ⟨q, hq⟩ := hc.exists_eq_range Chapter01.theorem_1_15.nonempty
  exact ⟨dense_irrational, Chapter01.theorem_1_15, q, hq,
    hq.trans (iUnion_singleton_eq_range q).symm⟩

abbrev BothRationalGameTargetsDenseAndRationalsListed := p379_l29

theorem p380_l06 (q : ℕ → ℝ) (n : ℕ) (J : CategoryInterval) :
    (q '' Iic n).Finite ∧ ∃ I : CategoryInterval,
      I.carrier ⊆ J.carrier ∧ ∀ k ≤ n, q k ∉ I.carrier := by
  have hf : (q '' Iic n).Finite := (finite_le_nat n).image q
  obtain ⟨I, hI, hd⟩ := categoryRefine (example_6_4_1 hf) J
  exact ⟨hf, I, hI, fun k hk hx => disjoint_left.mp hd hx ⟨k, hk, rfl⟩⟩

abbrev ClosedReplyExcludingFiniteList := p380_l06

theorem p380_l09 (q : ℕ → ℝ) (hq : RationalPoints = range q) (P : CategoryPlay)
    (h : ∀ n, q n ∉ (P.move (2 * n + 2)).carrier) :
    (⋂ k, (P.move k).carrier) ⊆ RationalPointsᶜ ∧ FirstPlayerWins RationalPointsᶜ P := by
  have hsub : (⋂ k, (P.move k).carrier) ⊆ RationalPointsᶜ := by
    intro x hx hr
    rw [hq] at hr
    obtain ⟨n, rfl⟩ := hr
    exact h n (mem_iInter.mp hx _)
  obtain ⟨x, hx⟩ := (p379_l11 P).2
  exact ⟨hsub, x, hsub hx, hx⟩

abbrev EveryCommonPointIsIrrationalAfterExclusions := p380_l09

theorem example_6_7 :
    (∃ σ : CategoryStrategy, WinningFirstStrategy RationalPointsᶜ σ) ∧
    ∀ q : ℕ → ℝ, RationalPoints = range q →
      (∃ I : CategoryInterval, q 0 ∉ I.carrier) ∧
      ∀ I : CategoryInterval, q 0 ∉ I.carrier →
        ∃ σ : CategoryStrategy, σ.first = I ∧
          (∀ n J k, k ≤ n → q k ∉ (σ.reply n J).carrier) ∧
          WinningFirstStrategy RationalPointsᶜ σ := by
  constructor
  · obtain ⟨q, _, hu⟩ := p379_l29.2.2
    exact p380_l28 (fun n => {q n}) hu
      (fun n => example_6_4_1 (finite_singleton (q n)))
  intro q hq
  obtain ⟨J, _, hJ⟩ := (p380_l06 q 0 ⟨0, 1, zero_lt_one⟩).2
  refine ⟨⟨J, hJ 0 le_rfl⟩, ?_⟩
  intro I _
  choose reply hsub hmiss using fun n K => (p380_l06 q n K).2
  refine ⟨⟨I, reply, hsub⟩, rfl, hmiss, ?_⟩
  intro P hP
  refine (p380_l09 q hq P ?_).2
  intro n
  rw [hP.2 n]
  exact hmiss n _ n le_rfl

abbrev IrrationalsWinByExcludingRationalPrefixes := example_6_7

end Bruckner.ElementaryRealAnalysis.Chapter06
