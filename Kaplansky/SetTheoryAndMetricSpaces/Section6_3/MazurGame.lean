import Kaplansky.SetTheoryAndMetricSpaces.Section6_3.CategoryBasics
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_3
open Set Filter Metric
open scoped Topology

theorem nestedIntervalsUniquePoint (a b : ℕ → ℝ) (hne : ∀ n, a n ≤ b n)
    (ha : Antitone (fun n => Icc (a n) (b n)))
    (hl : Tendsto (fun n => b n - a n) atTop (nhds 0)) :
    ∃! x : ℝ, ∀ n, x ∈ Icc (a n) (b n) := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Icc (a n) (b n)) (fun n => ha (Nat.le_succ n))
    (fun n => ⟨a n,le_rfl,hne n⟩) isCompact_Icc (fun _ => isClosed_Icc)
  refine ⟨x,mem_iInter.mp hx,fun y hy => ?_⟩
  have he : ∀ n, |y-x| ≤ b n - a n := by
    intro n
    have hxn := mem_iInter.mp hx n
    have hyn := hy n
    rw [abs_le]
    constructor <;> linarith [hxn.1,hxn.2,hyn.1,hyn.2]
  have hz : |y-x| ≤ 0 := ge_of_tendsto hl (Eventually.of_forall he)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
abbrev NestedIntervalsUniquePoint := nestedIntervalsUniquePoint

theorem mazurAvoidanceStrategy (M : Set ℝ) (hM : IsMeagre M) :
    ∃ σ : ℕ → ℝ → ℝ → ℝ × ℝ,
      (∀ n a b, a < b → a ≤ (σ n a b).1 ∧ (σ n a b).1 < (σ n a b).2 ∧
        (σ n a b).2 ≤ b ∧ (σ n a b).2 - (σ n a b).1 ≤ 1 / ((n : ℝ)+2)) ∧
      (∀ (a b : ℕ → ℝ) (p : ℕ), (∀ n, a n < b n) →
        Antitone (fun n => Icc (a n) (b n)) →
        Tendsto (fun n => b n-a n) atTop (nhds 0) →
        (∀ n, (a (2*n+p+1),b (2*n+p+1)) = σ n (a (2*n+p)) (b (2*n+p))) →
        ∃! x : ℝ, (∀ n, x ∈ Icc (a n) (b n)) ∧ x ∉ M) := by
  classical
  obtain ⟨S,hs,hc,hcover⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  obtain ⟨F,hF⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty ∅ S)
  have hFn (n : ℕ) : IsNowhereDense (F n) := by
    have hm : F n ∈ insert ∅ S := hF ▸ mem_range_self n
    rcases hm with he | hn
    · rw [he]; exact isNowhereDense_empty
    · exact hs _ hn
  have hMF : M ⊆ ⋃ n, F n := by
    intro x hx
    obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp (hcover hx)
    have hAr : A ∈ range F := hF.symm ▸ mem_insert_of_mem ∅ hA
    obtain ⟨n,rfl⟩ := hAr
    exact mem_iUnion.mpr ⟨n,hxA⟩
  have response (n : ℕ) (a b : ℝ) (hab : a < b) :
      ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ d-c ≤ 1/((n : ℝ)+2) ∧ Disjoint (F n) (Icc c d) := by
    obtain ⟨x,r,hr,hsub,hdis⟩ := theorem_78 (F n) (Ioo a b) (hFn n) isOpen_Ioo (nonempty_Ioo.mpr hab)
    let δ := min r (1/(2*((n : ℝ)+2)))
    have hδ : 0 < δ := lt_min hr (by positivity)
    have hδr : δ ≤ r := min_le_left _ _
    have hI : Icc (x-δ) (x+δ) ⊆ closedBall x r := by
      rw [← Real.closedBall_eq_Icc]
      exact closedBall_subset_closedBall hδr
    have hl := hsub (hI (left_mem_Icc.mpr (by linarith)))
    have hu := hsub (hI (right_mem_Icc.mpr (by linarith)))
    refine ⟨x-δ,x+δ,hl.1.le,by linarith,hu.2.le,?_,hdis.mono_right hI⟩
    have hd : δ ≤ 1/(2*((n : ℝ)+2)) := min_le_right _ _
    have hpos : (0 : ℝ) < (n : ℝ)+2 := by positivity
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) hpos)).mp hd
    apply (le_div_iff₀ hpos).mpr
    nlinarith
  have responseAll (n : ℕ) (a b : ℝ) : ∃ c d : ℝ,
      a < b → a ≤ c ∧ c < d ∧ d ≤ b ∧ d-c ≤ 1/((n : ℝ)+2) ∧ Disjoint (F n) (Icc c d) := by
    by_cases h : a < b
    · obtain ⟨c,d,hr⟩ := response n a b h
      exact ⟨c,d,fun _ => hr⟩
    · exact ⟨a,b,fun hab => (h hab).elim⟩
  choose c d hresp using responseAll
  let σ : ℕ → ℝ → ℝ → ℝ × ℝ := fun n a b => (c n a b,d n a b)
  refine ⟨σ,?_,?_⟩
  · intro n a b hab
    exact ⟨(hresp n a b hab).1,(hresp n a b hab).2.1,(hresp n a b hab).2.2.1,
      (hresp n a b hab).2.2.2.1⟩
  · intro a b p hab hanti hlim hplay
    obtain ⟨x,hx,huniq⟩ := nestedIntervalsUniquePoint a b (fun n => (hab n).le) hanti hlim
    have hnot : x ∉ M := by
      intro hxM
      obtain ⟨n,hxn⟩ := mem_iUnion.mp (hMF hxM)
      have hxI := hx (2*n+p+1)
      have hp := hplay n
      have hpc := congrArg Prod.fst hp
      have hpd := congrArg Prod.snd hp
      change a (2*n+p+1) = c n (a (2*n+p)) (b (2*n+p)) at hpc
      change b (2*n+p+1) = d n (a (2*n+p)) (b (2*n+p)) at hpd
      rw [hpc,hpd] at hxI
      exact Set.disjoint_left.mp ((hresp n (a (2*n+p)) (b (2*n+p)) (hab _)).2.2.2.2) hxn hxI
    exact ⟨x,⟨hx,hnot⟩,fun y hy => huniq y hy.1⟩
abbrev MazurAvoidanceStrategy := mazurAvoidanceStrategy
end Kaplansky.SetTheoryAndMetricSpaces.Section6_3
