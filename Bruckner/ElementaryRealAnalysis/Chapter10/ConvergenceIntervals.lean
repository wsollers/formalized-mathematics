import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Mathlib.Tactic.Linarith

/-! §10.2. The two endpoint decisions are independent for ordered
convergence. For absolute convergence either decision forces the other. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set
open Chapter03 (PowerAbsolutely PowerConverges)
open scoped ENNReal

variable {a : ℕ → ℝ} {c r : ℝ}

theorem p619_l23 (hr : 0 < r) (he : SeriesRadius a = ENNReal.ofReal r) (c : ℝ) :
    (∀ x ∈ Ioo (c - r) (c + r), PowerAbsolutely a (x - c)) ∧
      ConvergenceSet a c ⊆ Icc (c - r) (c + r) := by
  constructor
  · intro x hx
    apply (theorem_10_8 a c).2.2.1
    rw [he, ENNReal.ofReal_lt_ofReal_iff hr, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    have h := (Chapter03.PowerConverges.le_radius (a := a) (x := x - c) hx).trans_eq he
    rw [ENNReal.ofReal_le_ofReal_iff hr.le, abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

abbrev ConvergenceContainsTheInteriorAndExcludesTheExterior := @p619_l23

private theorem endpoints {S : Set ℝ} {l u : ℝ} (hi : Ioo l u ⊆ S) (ho : S ⊆ Icc l u) :
    S = Ioo l u ∨ S = Ico l u ∨ S = Ioc l u ∨ S = Icc l u := by
  have inside {x : ℝ} (h : x ∈ Icc l u) (hl : x = l → l ∈ S) (hu : x = u → u ∈ S) :
      x ∈ S := by
    rcases h.1.eq_or_lt with e | hx
    · exact e ▸ hl e.symm
    rcases h.2.eq_or_lt with e | hy
    · exact e.symm ▸ hu e
    exact hi ⟨hx, hy⟩
  have left (h : l ∉ S) {x : ℝ} (hx : x ∈ S) : l < x :=
    (ho hx).1.lt_of_ne (fun e => h (e.symm ▸ hx))
  have right (h : u ∉ S) {x : ℝ} (hx : x ∈ S) : x < u :=
    (ho hx).2.lt_of_ne (fun e => h (e ▸ hx))
  by_cases hl : l ∈ S
  · by_cases hu : u ∈ S
    · exact Or.inr (Or.inr (Or.inr (Subset.antisymm ho fun _ h =>
        inside h (fun _ => hl) (fun _ => hu))))
    · exact Or.inr (Or.inl (Subset.antisymm (fun _ h => ⟨(ho h).1, right hu h⟩)
        fun _ h => inside ⟨h.1, h.2.le⟩ (fun _ => hl) (fun e => (h.2.ne e).elim)))
  · by_cases hu : u ∈ S
    · exact Or.inr (Or.inr (Or.inl (Subset.antisymm (fun _ h => ⟨left hl h, (ho h).2⟩)
        fun _ h => inside ⟨h.1.le, h.2⟩ (fun e => (h.1.ne e.symm).elim) (fun _ => hu))))
    · exact Or.inl (Subset.antisymm (fun _ h => ⟨left hl h, right hu h⟩) hi)

theorem p619_l29 (hr : 0 < r) (he : SeriesRadius a = ENNReal.ofReal r) (c : ℝ) :
    ConvergenceSet a c = Ioo (c - r) (c + r) ∨ ConvergenceSet a c = Ico (c - r) (c + r) ∨
    ConvergenceSet a c = Ioc (c - r) (c + r) ∨ ConvergenceSet a c = Icc (c - r) (c + r) := by
  obtain ⟨hi, ho⟩ := p619_l23 hr he c
  exact endpoints (fun x hx => (hi x hx).converges) ho

abbrev FourPossibleConvergenceIntervalsAtFinitePositiveRadius := @p619_l29

theorem p619_l32 (a : ℕ → ℝ) (c : ℝ) :
    (RootGrowth a = 0 → ConvergenceSet a c = Set.univ) ∧
    (RootGrowth a = ⊤ → ConvergenceSet a c = {c}) := by
  obtain ⟨_, htop, hzero⟩ := definition_10_7_iff a
  exact ⟨fun h => eq_univ_of_forall fun x =>
    ((theorem_10_8 a c).2.1 (htop.mpr h) x).converges,
    fun h => (theorem_10_8 a c).1 (hzero.mpr h)⟩

abbrev ZeroOrInfiniteRootGrowthDeterminesTheEntireDomain := p619_l32

theorem p619_l35 (a : ℕ → ℝ) (c : ℝ) : (ConvergenceSet a c).OrdConnected := by
  refine ordConnected_def.mpr ?_
  intro x hx y hy z hz
  rcases hz.1.eq_or_lt with h | hl
  · rwa [← h]
  rcases hz.2.eq_or_lt with h | hr
  · rwa [h]
  rcases le_total c z with h | h
  · apply Chapter03.PowerAbsolutely.converges (a := a) (x := z - c)
    apply Chapter03.exercise_3_6_25_b (a := a) (x₀ := y - c) hy
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (h.trans hr.le))]
    exact sub_lt_sub_right hr c
  · apply Chapter03.PowerAbsolutely.converges (a := a) (x := z - c)
    apply Chapter03.exercise_3_6_25_b (a := a) (x₀ := x - c) hx
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (hl.le.trans h))]
    exact neg_lt_neg (sub_lt_sub_right hl c)

abbrev ConvergenceSetIsAlwaysAnInterval := p619_l35

theorem p621_l07 (hr : 0 < r) (he : SeriesRadius a = ENNReal.ofReal r) :
    ConvergenceSet a 0 = Ioo (-r) r ∨ ConvergenceSet a 0 = Ico (-r) r ∨
    ConvergenceSet a 0 = Ioc (-r) r ∨ ConvergenceSet a 0 = Icc (-r) r := by
  simpa only [zero_sub, zero_add] using p619_l29 hr he 0

abbrev FourCenteredAtZeroConvergenceIntervals := @p621_l07

theorem p621_l19 (h : PowerAbsolutely a r ∨ PowerAbsolutely a (-r)) :
    ∀ x ∈ Icc (-r) r, PowerAbsolutely a x := by
  intro x hx
  have hx' : |x| ≤ |r| := (abs_le.mpr hx).trans (le_abs_self r)
  rcases h with h | h
  · exact Chapter03.exercise_3_6_25_a h hx'
  · exact Chapter03.exercise_3_6_25_a h (by rwa [abs_neg])

abbrev AbsoluteConvergenceAtOneEndControlsTheClosedInterval := @p621_l19

end Bruckner.ElementaryRealAnalysis.Chapter10
