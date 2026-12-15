import Bartle.RealAnalysis.AppendixC.Envelopes
import Bartle.RealAnalysis.AppendixC.Oscillation
import Bartle.RealAnalysis.Chapter07.Discontinuities

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Chapter07 Set

variable {a b ε M : ℝ} {P : Panels} {I : Panel} {f : ℝ → ℝ}

theorem p360_l29 :
    R popcorn 0 1 ∧ {x ∈ Icc (0 : ℝ) 1 | ¬ContinuousWithinAt popcorn (Icc 0 1) x}.Countable ∧
    ¬ContinuousOn popcorn (Icc 0 1) := by
  refine ⟨⟨0, example_7_1_6⟩, (countable_range (fun q : ℚ => (q : ℝ))).mono ?_, ?_⟩
  · rintro x ⟨hx, h⟩
    exact not_not.mp (fun n => h ((example_7_3_13_e hx).mpr n))
  intro C
  have i : (0 : ℝ) ∈ Icc 0 1 := by simp
  exact (example_7_3_13_e i).mp (C 0 i) ⟨0, by simp⟩

theorem weightedMono (p : Chain a b P) {g h : Panel → ℝ} (e : ∀ I ∈ P, g I ≤ h I) :
    weighted g P ≤ weighted h P := by
  induction p with
  | single l _ =>
    rw [weightedOne, weightedOne]
    exact mul_le_mul_of_nonneg_right (e _ (List.mem_singleton_self _)) (sub_nonneg.mpr l.le)
  | join _ _ l r =>
    rw [weightedAppend, weightedAppend]
    exact add_le_add (l fun _ i => e _ (List.mem_append_left _ i))
      (r fun _ i => e _ (List.mem_append_right _ i))

theorem weightedConst (p : Chain a b P) (k : ℝ) : weighted (fun _ => k) P = k * (b - a) :=
  sConst p k

theorem weightedNonneg (p : Chain a b P) {g : Panel → ℝ} (e : ∀ I ∈ P, 0 ≤ g I) :
    0 ≤ weighted g P := by
  simpa only [weightedConst p, zero_mul] using weightedMono p (g := fun _ => 0) e

theorem termLe (p : Chain a b P) {g : Panel → ℝ} (e : ∀ I ∈ P, 0 ≤ g I) (i : I ∈ P) :
    g I * (I.r - I.l) ≤ weighted g P := by
  induction p with
  | single _ _ =>
    obtain rfl := List.mem_singleton.mp i
    exact (weightedOne _ _).ge
  | @join _ _ _ P Q p q l r =>
    have L : ∀ J ∈ P, 0 ≤ g J := fun J j => e J (List.mem_append_left _ j)
    have R : ∀ J ∈ Q, 0 ≤ g J := fun J j => e J (List.mem_append_right _ j)
    rw [weightedAppend]
    rcases List.mem_append.mp i with i|i
    · exact (l L i).trans (le_add_of_nonneg_right (weightedNonneg q R))
    · exact (r R i).trans (le_add_of_nonneg_left (weightedNonneg p L))

theorem p360_l34 (l : a < b) (B : Bnd f a b) (h : R f a b) (he : 0 < ε) :
    ∃ P, Chain a b P ∧ weighted (spread f) P < ε ∧
      ∀ I ∈ P, 0 ≤ spread f I * (I.r - I.l) ∧
        spread f I * (I.r - I.l) ≤ weighted (spread f) P := by
  obtain ⟨P, p, t⟩ := (theorem_c_1 l B).2.mp ((theorem_c_1 l B).1.mp h) (ε / 2) (by positivity)
  have n := fun I i => spreadNonneg B p (I := I) i
  exact ⟨P, p, by linarith, fun I i =>
    ⟨mul_nonneg (n I i) (sub_nonneg.mpr (panelIn p I i).1.le), termLe p n i⟩⟩

theorem panelOsc (B : Bnd f a b) (p : Chain a b P) (i : I ∈ P) :
    W f I.span = spread f I := p360_l51 B (panelIn p I i).2.2

theorem p360_l35 (p : Chain a b P) (i : I ∈ P) (he : 0 < ε) (hM : 0 < M)
    (H : ∀ x ∈ Icc a b, |f x| ≤ M)
    (small : spread f I < ε / (b - a) ∨ I.r - I.l < ε / (2 * M)) :
    spread f I * (I.r - I.l) < ε := by
  obtain ⟨l, _, s⟩ := panelIn p I i
  have B : Bnd f a b := ⟨M, hM, H⟩
  rcases small with h|h
  · have u := (s (left_mem_Icc.mpr l.le)).1
    have v := (s (right_mem_Icc.mpr l.le)).2
    exact (mul_le_mul_of_nonneg_left (show I.r - I.l ≤ b - a by linarith)
      (spreadNonneg B p i)).trans_lt ((lt_div_iff₀ (sub_pos.mpr (chainLt p))).mp h)
  · rw [← panelOsc B p i]
    exact (mul_le_mul_of_nonneg_right (oscTwice hM.le H s) (sub_nonneg.mpr l.le)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h)

theorem p360_l37_counterexample (M : ℝ) (hM : 0 < M) :
    ∃ I : Panel, Chain 0 M [I] ∧ ContinuousOn (id : ℝ → ℝ) I.span ∧
      Bounded id I.span ∧ spread id I = M := by
  let I : Panel := ⟨0, M, 0⟩
  have p : Chain 0 M [I] := .single hM (left_mem_Icc.mpr hM.le)
  have C : ContinuousOn (id : ℝ → ℝ) (Icc 0 M) := continuous_id.continuousOn
  refine ⟨I, p, C, theorem_5_3_2 C, ?_⟩
  simp [spread, high, low, I, Panel.span, csSup_Icc hM.le, csInf_Icc hM.le]

theorem p360_l37_corrected (C : ContinuousOn f (Icc a b)) (he : 0 < ε) :
    ∃ δ > 0, ∀ I : Panel, I.span ⊆ Icc a b → I.r - I.l < δ → spread f I < ε := by
  obtain ⟨δ, hd, H⟩ := definition_5_4_1.mp (theorem_5_4_3 C) (ε / 2) (half_pos he)
  refine ⟨δ, hd, fun I s d => ?_⟩
  have t : W f I.span ≤ ε / 2 := by
    apply oscLe (half_pos he).le
    intro x hx y hy
    refine (H x (s hx) y (s hy) ?_).le
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [p360_l51 (theorem_5_3_2 C) s] at t
  exact t.trans_lt (half_lt_self he)

abbrev CountablyDiscontinuousIntegrand := @p360_l29
abbrev EachSpreadTermControlled := @p360_l34
abbrev SmallRangeOrShortPanel := @p360_l35
abbrev LargeContinuousPanelRange := @p360_l37_counterexample
abbrev UniformSpreadOnShortPanels := @p360_l37_corrected

end
end Bartle.RealAnalysis.AppendixC
