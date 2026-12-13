import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Data.Nat.Nth

/-! Exercises 3.5.8–11. Splitting by sign and selecting increasing subsequences. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem note_3_5_8 (x : ℝ) :
    max x 0 - max (-x) 0 = x ∧ max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]

abbrev SignedPartsRecoverValueAndMagnitude := note_3_5_8

namespace Criteria

abbrev Converges (a : ℕ → ℝ) : Prop := ∃ x, OrderedSum a x

abbrev Two (P Q R : Prop) : Prop := (P ∧ Q) ∨ (P ∧ R) ∨ (Q ∧ R)

theorem add {a b : ℕ → ℝ} (ha : Converges a) (hb : Converges b) :
    Converges (fun k => a k + b k) := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, theorem_3_8 ha hb⟩

theorem sub {a b : ℕ → ℝ} (ha : Converges a) (hb : Converges b) :
    Converges (fun k => a k - b k) := by
  obtain ⟨x, ha⟩ := ha
  obtain ⟨y, hb⟩ := hb
  refine ⟨x - y, ?_⟩
  unfold OrderedSum definition_3_6 at *
  simpa only [sum_sub_distrib] using ha.sub hb

theorem neg {a : ℕ → ℝ} (ha : Converges a) : Converges (fun k => -a k) := by
  obtain ⟨x, ha⟩ := ha
  have h := theorem_3_9 ha (-1)
  exact ⟨-x, by simpa only [neg_one_mul] using h⟩

theorem parts {a : ℕ → ℝ} (h : AbsolutelyConvergent a) :
    Converges (fun k => max (a k) 0) ∧ Converges (fun k => max (-a k) 0) := by
  obtain ⟨M, hM⟩ := (p154_l31 (fun k => abs_nonneg (a k))).mp h
  have part (b : ℕ → ℝ) (hb : ∀ k, b k ≤ |a k|) :
      Converges (fun k => max (b k) 0) := by
    apply (p154_l31 (fun k => le_max_right (b k) 0)).mpr
    exact ⟨M, fun n => (sum_le_sum (fun k _ =>
      max_le (hb k) (abs_nonneg _))).trans (hM n)⟩
  exact ⟨part a (fun _ => le_abs_self _), part (fun k => -a k) (fun _ => neg_le_abs _)⟩

end Criteria

open Criteria

theorem exercise_3_5_8 {a : ℕ → ℝ} (ha : AbsolutelyConvergent a) :
    ∃ x, OrderedSum a x := by
  obtain ⟨hp, hm⟩ := Criteria.parts ha
  simpa only [fun k => (note_3_5_8 (a k)).1] using Criteria.sub hp hm

abbrev AbsoluteImpliesConvergentViaMonotoneParts := @exercise_3_5_8

theorem exercise_3_5_10_ordered (a b : ℕ → ℝ) :
    Two (Converges a) (Converges b) (Converges (fun k => a k + b k)) →
      Converges a ∧ Converges b ∧ Converges (fun k => a k + b k) := by
  rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
  · exact ⟨ha, hb, Criteria.add ha hb⟩
  · exact ⟨ha, by simpa only [add_sub_cancel_left] using Criteria.sub hc ha, hc⟩
  · exact ⟨by simpa only [add_sub_cancel_right] using Criteria.sub hc hb, hb, hc⟩

abbrev AnyTwoOrderedSeriesGiveTheThird := exercise_3_5_10_ordered

theorem exercise_3_5_9 (a : ℕ → ℝ) :
    (AbsolutelyConvergent a ↔ Two (Converges a) (Converges (fun k => max (a k) 0))
      (Converges (fun k => max (-a k) 0))) ∧
    (AbsolutelyConvergent a → Converges a ∧ Converges (fun k => max (a k) 0) ∧
      Converges (fun k => max (-a k) 0)) := by
  have recover (k : ℕ) : a k + max (-a k) 0 = max (a k) 0 := by
    linarith [(note_3_5_8 (a k)).1]
  refine ⟨⟨fun h => Or.inr (Or.inr (Criteria.parts h)), ?_⟩,
    fun h => ⟨exercise_3_5_8 h, Criteria.parts h⟩⟩
  intro h
  have rule := exercise_3_5_10_ordered a (fun k => max (-a k) 0)
  simp only [recover] at rule
  have hs := rule (by
    rcases h with hap | ham | hpm
    · exact Or.inr (Or.inl hap)
    · exact Or.inl ham
    · exact Or.inr (Or.inr ⟨hpm.2, hpm.1⟩))
  unfold AbsolutelyConvergent definition_3_15
  simpa only [fun k => (note_3_5_8 (a k)).2] using Criteria.add hs.2.2 hs.2.1

abbrev AnyTwoSignedPartsCharacterizeAbsoluteConvergence := exercise_3_5_9

theorem exercise_3_5_10_absolute (a b : ℕ → ℝ) :
    Two (AbsolutelyConvergent a) (AbsolutelyConvergent b)
      (AbsolutelyConvergent (fun k => a k + b k)) →
    AbsolutelyConvergent a ∧ AbsolutelyConvergent b ∧
      AbsolutelyConvergent (fun k => a k + b k) := by
  simp only [Two, definition_3_15_iff]
  rintro (⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩)
  · exact ⟨ha, hb, ha.add hb⟩
  · exact ⟨ha, by simpa only [add_sub_cancel_left] using hc.sub ha, hc⟩
  · exact ⟨by simpa only [add_sub_cancel_right] using hc.sub hb, hb, hc⟩

abbrev AnyTwoAbsoluteSeriesGiveTheThird := exercise_3_5_10_absolute

theorem exercise_3_5_10_nonabsolute (a b : ℕ → ℝ) :
    Two (NonabsolutelyConvergent a) (NonabsolutelyConvergent b)
      (NonabsolutelyConvergent (fun k => a k + b k)) →
    Converges a ∧ Converges b ∧ Converges (fun k => a k + b k) := by
  intro h
  apply exercise_3_5_10_ordered
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact Or.inl ⟨ha.1, hb.1⟩
  · exact Or.inr (Or.inl ⟨ha.1, hc.1⟩)
  · exact Or.inr (Or.inr ⟨hb.1, hc.1⟩)

abbrev TwoConditionalSeriesStillGiveOrderedConvergence := exercise_3_5_10_nonabsolute

theorem exercise_3_5_10_mixed {a b : ℕ → ℝ} (ha : AbsolutelyConvergent a) :
    NonabsolutelyConvergent b ↔ NonabsolutelyConvergent (fun k => a k + b k) := by
  have h := exercise_3_5_8 ha
  constructor
  · rintro ⟨hb, hn⟩
    exact ⟨Criteria.add h hb, fun hc =>
      hn (exercise_3_5_10_absolute a b (Or.inr (Or.inl ⟨ha, hc⟩))).2.1⟩
  · rintro ⟨hc, hn⟩
    exact ⟨(exercise_3_5_10_ordered a b (Or.inr (Or.inl ⟨h, hc⟩))).2.1,
      fun hb => hn (exercise_3_5_10_absolute a b (Or.inl ⟨ha, hb⟩)).2.2⟩

abbrev AbsolutePerturbationPreservesConditionalConvergence := @exercise_3_5_10_mixed

theorem exercise_3_5_10_examples :
    ∃ a b : ℕ → ℝ, NonabsolutelyConvergent a ∧ NonabsolutelyConvergent b ∧
      AbsolutelyConvergent (fun k => a k + b k) ∧
      NonabsolutelyConvergent (fun k => a k + a k) := by
  obtain ⟨a, ha⟩ := p157_l23.1
  refine ⟨a, fun k => -a k, ha, ⟨Criteria.neg ha.1, ?_⟩, ?_,
    ⟨Criteria.add ha.1 ha.1, ?_⟩⟩
  · simpa only [AbsolutelyConvergent, definition_3_15, abs_neg] using ha.2
  · rw [definition_3_15_iff]
    simpa only [add_neg_cancel] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  · intro h
    apply ha.2
    rw [definition_3_15_iff] at h ⊢
    exact (h.mul_left (1 / 2 : ℝ)).congr (fun k => by ring)

abbrev ConditionalSummandsMayCancelOrReinforce := exercise_3_5_10_examples

private theorem positiveSubseries {a : ℕ → ℝ}
    (h : ∀ u : ℕ → ℕ, StrictMono u → Converges (a ∘ u)) :
    Converges (fun k => max (a k) 0) := by
  let P := fun k => 0 < a k
  let b := fun k => max (a k) 0
  have h0 (k) : 0 ≤ b k := le_max_right _ _
  have hoff (k) (hk : ¬ P k) : b k = 0 := max_eq_right (le_of_not_gt hk)
  apply (Criteria.nonneg h0).mpr
  rcases (setOf P).finite_or_infinite with hfin | hinf
  · apply summable_of_ne_finset_zero (s := hfin.toFinset)
    intro k hk
    exact hoff k (fun hp => hk (hfin.mem_toFinset.mpr hp))
  · have hu := Nat.nth_strictMono hinf
    have hp (k) : 0 < a (Nat.nth P k) := Nat.nth_mem_of_infinite hinf k
    have hs := (Criteria.nonneg (fun k => (hp k).le)).mp (h _ hu)
    have hz (k) (hk : k ∉ Set.range (Nat.nth P)) : b k = 0 := by
      rw [Nat.range_nth_of_infinite hinf] at hk
      exact hoff k hk
    exact (hu.injective.summable_iff hz).mp (hs.congr (fun k => (max_eq_left (hp k).le).symm))

theorem exercise_3_5_11 (a : ℕ → ℝ) :
    AbsolutelyConvergent a ↔ ∀ u : ℕ → ℕ, StrictMono u → ∃ x, OrderedSum (a ∘ u) x := by
  constructor
  · intro ha u hu
    exact ⟨_, (((definition_3_15_iff _).mp ha).comp_injective hu.injective).hasSum.tendsto_sum_nat⟩
  · intro h
    apply (exercise_3_5_9 a).1.mpr
    exact Or.inr (Or.inr ⟨positiveSubseries h,
      positiveSubseries (a := fun k => -a k) (fun u hu => Criteria.neg (h u hu))⟩)

abbrev AbsoluteConvergenceIffAllSubseriesConverge := exercise_3_5_11

end Bruckner.ElementaryRealAnalysis.Chapter03
