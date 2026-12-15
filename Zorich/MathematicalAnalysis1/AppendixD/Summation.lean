import Zorich.MathematicalAnalysis1.AppendixD.Panel

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Set MeasureTheory intervalIntegral Finset Filter
open scoped Topology

def p595_l53 (m : ℕ) (x : ℝ) := W m (Int.fract x)
abbrev PeriodicWeight := @p595_l53

def residue (f : Jet) (m : ℕ) (a b : ℝ) :=
  (-1 : ℝ)^(m+1) * ∫ x in a..b, PeriodicWeight m x * f m x

lemma cell_weight (j : ℤ) (m : ℕ) {x : ℝ} (h : x ∈ Set.Ico (j : ℝ) (j+1)) :
    PeriodicWeight m x = W m (x-j) := by
  rw [PeriodicWeight, p595_l53, Int.fract, Int.floor_eq_iff.mpr h]

lemma panel_integrable {g : ℝ → ℝ} (j : ℤ) (m : ℕ)
    (h : ContinuousOn g (Set.Icc (j : ℝ) (j+1))) :
    IntervalIntegrable (fun x => PeriodicWeight m x * g x) volume j (j+1) := by
  have c : Continuous (fun x : ℝ => W m (x-j)) := (w_cont m).comp (by fun_prop)
  have l : (j : ℝ) ≤ j+1 := by linarith
  apply ((c.continuousOn.mul h).intervalIntegrable_of_Icc l).congr_uIoo
  rw [uIoo_of_le l]
  exact fun x hx => by dsimp only [Pi.mul_apply]; rw [cell_weight j m ⟨hx.1.le,hx.2⟩]

theorem problem_d_5_5_hint (j : ℤ) (m : ℕ) (f : Jet) :
    panel (shift f j) m = ∫ x in (j : ℝ)..(j+1), PeriodicWeight m x * f m x := by
  have e := integral_comp_add_left (a := (0 : ℝ)) (b := 1)
    (fun x => PeriodicWeight m x * f m x) (j : ℝ)
  rw [add_zero] at e
  rw [← e]
  apply integral_congr_Ioo_of_le zero_le_one
  intro x hx
  simp only [shift, PeriodicWeight, p595_l53, Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩]
abbrev TranslateOneCell := @problem_d_5_5_hint

variable {f : Jet} {m : ℕ}

lemma translated (j : ℤ) (hm : 0 < m) (h : Ladder f m j (j+1)) :
    f 0 j = (∫ x in (j : ℝ)..(j+1), f 0 x) +
      correction f m j (j+1) + residue f m j (j+1) := by
  have e := problem_d_4_4 hm (shiftLadder h)
  rw [problem_d_5_5_hint] at e
  simpa only [residue, correction, shift, integral_comp_add_left, add_zero] using e

lemma corr_add (f : Jet) (m : ℕ) (a b c : ℝ) :
    correction f m a b + correction f m b c = correction f m a c := by
  rw [correction, correction, correction, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma last_cont {a b : ℝ} (hm : 0 < m) (h : Ladder f m a b) :
    ContinuousOn (f m) (Set.Icc a b) := by
  obtain _ | m := m
  · omega
  exact (h m (by omega)).2.1

lemma join_cells (a : ℤ) (N : ℕ) (hm : 0 < m) (h : Ladder f m a ((a : ℝ)+N)) :
    IntervalIntegrable (fun t => PeriodicWeight m t * f m t) volume a ((a : ℝ)+N) ∧
    (∑ i ∈ range N, f 0 ((a : ℝ)+i)) = (∫ x in (a : ℝ)..((a : ℝ)+N), f 0 x) +
      correction f m a ((a : ℝ)+N) + residue f m a ((a : ℝ)+N) := by
  induction N with
  | zero => simp [correction, residue]
  | succ N ih =>
    rw [Nat.cast_succ, ← add_assoc] at h ⊢
    have l : (a : ℝ) ≤ (a : ℝ)+N := by simp
    have r : (a : ℝ)+N ≤ (a : ℝ)+N+1 := by linarith
    have h₁ := restrictLadder h le_rfl r
    have h₂ := restrictLadder h l le_rfl
    obtain ⟨u,e⟩ := ih h₁
    have aux (j : ℤ) (g : Ladder f m j (j+1)) :=
      And.intro (panel_integrable j m (last_cont hm g)) (translated j hm g)
    specialize aux (a+N)
    push_cast at aux
    obtain ⟨v,w⟩ := aux h₂
    refine ⟨u.trans v, ?_⟩
    rw [sum_range_succ, e, w, ← integral_add_adjacent_intervals
      ((h₁ 0 hm).1.intervalIntegrable_of_Icc l) ((h₂ 0 hm).1.intervalIntegrable_of_Icc r),
      ← corr_add f m a ((a : ℝ)+N) ((a : ℝ)+N+1)]
    unfold residue
    rw [← integral_add_adjacent_intervals u v]
    ring

lemma sum_cells (a : ℤ) (N : ℕ) (g : ℝ → ℝ) :
    (∑ i ∈ range N, g ((a : ℝ)+i)) = ∑ j ∈ Finset.Ico a (a+N), g j := by
  refine sum_bij (fun i _ => a+(i : ℤ)) ?_ ?_ ?_ ?_
  · intro i h; rw [Finset.mem_range] at h; rw [Finset.mem_Ico]; omega
  · intro i _ j _ e; omega
  · intro j h; rw [Finset.mem_Ico] at h
    exact ⟨(j-a).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; push_cast; rfl

theorem problem_d_5_5 {a b : ℤ} (hab : a ≤ b) (hm : 0 < m) (h : Ladder f m a b) :
    (∑ j ∈ Finset.Ico a b, f 0 j) =
      (∫ x in (a : ℝ)..b, f 0 x) + correction f m a b + residue f m a b := by
  let N := (b-a).toNat
  have z : a + (N : ℤ) = b := by dsimp [N]; omega
  have c : (a : ℝ) + N = b := by exact_mod_cast z
  have e := (join_cells a N hm (show Ladder f m a ((a : ℝ)+N) by rwa [c])).2
  rwa [sum_cells, z, c] at e
abbrev IntegerEulerMaclaurin := @problem_d_5_5

theorem p594_l68_corrected {a b : ℤ} (hab : a ≤ b)
    (h : ∀ m, Ladder f m a b) (r : Tendsto (fun m => residue f m a b) atTop (𝓝 0)) :
    Tendsto (fun m => (∫ x in (a : ℝ)..b, f 0 x) + correction f m a b)
      atTop (𝓝 (∑ j ∈ Finset.Ico a b, f 0 j)) := by
  have l := (tendsto_const_nhds (x := ∑ j ∈ Finset.Ico a b, f 0 j)).sub r
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact sub_eq_iff_eq_add.mpr (problem_d_5_5 hab hm (h m))
abbrev EndpointSeriesWithErrorControl := @p594_l68_corrected

end
end Zorich.MathematicalAnalysis1.AppendixD
