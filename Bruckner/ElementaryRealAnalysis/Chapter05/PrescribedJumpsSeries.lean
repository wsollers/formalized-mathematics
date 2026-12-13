import Bruckner.ElementaryRealAnalysis.Chapter05.Discontinuities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Denumerable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! §5.9, Example 5.62. Assign a position to each member of `C`, not a
point to each natural number. This also works for a finite or empty list.
Position `n` in Lean is position `n + 1` in the book. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

noncomputable section

variable {C : Set ℝ}

namespace PrescribedJumps

def weight (n : ℕ) : ℝ := 1 / 2 ^ (n + 1)

theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

theorem weight_sum : HasSum weight 1 := by
  change HasSum (fun n : ℕ => (1 : ℝ) / 2 ^ (n + 1)) 1
  simpa only [div_div, pow_succ'] using hasSum_geometric_two' 1

def step (e : C ↪ ℕ) (x : ℝ) (c : C) : ℝ :=
  if (c : ℝ) < x then weight (e c) else 0

end PrescribedJumps

open PrescribedJumps

def p358_l19 (e : C ↪ ℕ) (x : ℝ) : ℝ := ∑' c : C, step e x c

abbrev PrescribedJumpSum := @p358_l19

namespace PrescribedJumps

theorem summable_weight (e : C ↪ ℕ) : Summable (fun c => weight (e c)) :=
  weight_sum.summable.comp_injective e.injective

theorem step_bounds (e : C ↪ ℕ) (x : ℝ) (c : C) :
    0 ≤ step e x c ∧ step e x c ≤ weight (e c) := by
  by_cases h : (c : ℝ) < x <;> simp [step, h, (weight_pos (e c)).le]

theorem summable_step (e : C ↪ ℕ) (x : ℝ) : Summable (step e x) :=
  Summable.of_nonneg_of_le (fun c => (step_bounds e x c).1)
    (fun c => (step_bounds e x c).2) (summable_weight e)

private theorem step_mono (e : C ↪ ℕ) {x y : ℝ} (h : x ≤ y) : step e x ≤ step e y := by
  intro c
  by_cases hc : (c : ℝ) < x
  · simp [step, hc, hc.trans_le h]
  · rw [step, if_neg hc]
    exact (step_bounds e y c).1

theorem monotone (e : C ↪ ℕ) : Monotone (p358_l19 e) := by
  intro x y h
  exact (summable_step e x).tsum_le_tsum (step_mono e h) (summable_step e y)

theorem increase (e : C ↪ ℕ) {x y : ℝ} (c : C) (hx : x ≤ (c : ℝ)) (hy : (c : ℝ) < y) :
    p358_l19 e x < p358_l19 e y := by
  have h : step e x c < step e y c := by
    simp only [step, if_neg hx.not_gt, if_pos hy]
    exact weight_pos _
  exact (summable_step e x).tsum_lt_tsum (step_mono e (hx.trans hy.le)) h (summable_step e y)

theorem strict_on (e : C ↪ ℕ) {I : Set ℝ} (hi : I.OrdConnected)
    (hd : I ⊆ closure C) : StrictMonoOn (p358_l19 e) I := by
  intro x hx y hy hxy
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  have hz := hd (hi.out hx hy (show z ∈ Icc x y from ⟨hxz.le, hzy.le⟩))
  obtain ⟨c, ⟨hxc, hcy⟩, hc⟩ := mem_closure_iff.mp hz (Ioo x y) isOpen_Ioo ⟨hxz, hzy⟩
  exact increase e ⟨c, hc⟩ hxc.le hcy

theorem constant_on (e : C ↪ ℕ) {I : Set ℝ} (hi : I.OrdConnected) (hd : Disjoint I C)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : p358_l19 e x = p358_l19 e y := by
  unfold p358_l19
  apply tsum_congr
  intro c
  have h {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (hc : (c : ℝ) < u) : (c : ℝ) < v := by
    by_contra! hvc
    exact disjoint_left.mp hd (hi.out hv hu ⟨hvc, hc.le⟩) c.property
  simp only [step, show (c : ℝ) < x ↔ (c : ℝ) < y from ⟨h hx hy, h hy hx⟩]

/- After removing the possible atom at `x`, each summand is locally
constant there. Only finitely many of their neighborhoods are needed. -/
private def rest (e : C ↪ ℕ) (x y : ℝ) (c : C) : ℝ :=
  if (c : ℝ) = x then 0 else step e y c

private theorem rest_bounds (e : C ↪ ℕ) (x y : ℝ) (c : C) :
    0 ≤ rest e x y c ∧ rest e x y c ≤ weight (e c) := by
  by_cases h : (c : ℝ) = x
  · simp [rest, h, (weight_pos (e c)).le]
  · simpa only [rest, if_neg h] using step_bounds e y c

private theorem summable_rest (e : C ↪ ℕ) (x y : ℝ) : Summable (rest e x y) :=
  Summable.of_nonneg_of_le (fun c => (rest_bounds e x y c).1)
    (fun c => (rest_bounds e x y c).2) (summable_weight e)

private def remainder (e : C ↪ ℕ) (x y : ℝ) : ℝ := ∑' c : C, rest e x y c

private theorem tail_bound (e : C ↪ ℕ) (x y z : ℝ) (F : Finset C)
    (he : ∀ c ∈ F, rest e x y c = rest e x z c) :
    remainder e x y - remainder e x z ≤
      (∑' c : C, weight (e c)) - ∑ c ∈ F, weight (e c) := by
  have hs := summable_weight e
  have hy := summable_rest e x y
  have hz := summable_rest e x z
  have h : (∑ c ∈ F, weight (e c)) ≤
      (∑' c : C, weight (e c)) - (remainder e x y - remainder e x z) := by
    unfold remainder
    rw [← hy.tsum_sub hz, ← hs.tsum_sub (hy.sub hz)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
      ((hs.sub (hy.sub hz)).sum_le_tsum F ?_)
    · intro c hc
      simp only [he c hc, sub_self, sub_zero]
    · intro c _
      exact sub_nonneg.mpr ((sub_le_self _ (rest_bounds e x z c).1).trans
        (rest_bounds e x y c).2)
  linarith

private theorem remainder_estimate (e : C ↪ ℕ) (x ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ →
      |remainder e x y - remainder e x x| < ε := by
  have ht : Tendsto (fun F : Finset C => ∑ c ∈ F, weight (e c)) atTop
      (𝓝 (∑' c : C, weight (e c))) := (summable_weight e).hasSum
  obtain ⟨F, hF⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  change (∑' c : C, weight (e c)) - ε < ∑ c ∈ F, weight (e c) at hF
  have hh : ∀ᶠ y in 𝓝 x, ∀ c ∈ F, rest e x y c = rest e x x c := by
    rw [eventually_all_finset]
    intro c _
    rcases lt_trichotomy (c : ℝ) x with h | h | h
    · filter_upwards [Ioi_mem_nhds h] with y hy
      simp only [rest, step, if_pos h, if_pos (mem_Ioi.mp hy)]
    · exact Eventually.of_forall fun y => by simp [rest, h]
    · filter_upwards [Iio_mem_nhds h] with y hy
      simp only [rest, step, if_neg h.not_gt, if_neg (mem_Iio.mp hy).not_gt]
  rw [Metric.eventually_nhds_iff] at hh
  simp only [Real.dist_eq] at hh
  obtain ⟨δ, hδ, hd⟩ := hh
  refine ⟨δ, hδ, fun y hy => abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [tail_bound e x x y F (fun c hc => (hd hy c hc).symm)]
  · linarith [tail_bound e x y x F (hd hy)]

private theorem split_at (e : C ↪ ℕ) (c : C) (y : ℝ) :
    p358_l19 e y = step e y c + remainder e c y := by
  rw [p358_l19, (summable_step e y).tsum_eq_add_tsum_ite c, remainder]
  apply congrArg (step e y c + ·)
  apply tsum_congr
  intro d
  simp only [rest, Subtype.val_inj]

theorem jump (e : C ↪ ℕ) (c : C) {E : Set ℝ} (hE : E ∈ 𝓝 (c : ℝ)) :
    HasSignedJump E (p358_l19 e) c (weight (e c)) := by
  have ht : Tendsto (remainder e c) (𝓝 (c : ℝ)) (𝓝 (remainder e c c)) := by
    change ContinuousAt (remainder e c) (c : ℝ)
    apply Metric.continuousAt_iff.mpr
    simpa only [Real.dist_eq] using remainder_estimate e c
  unfold HasSignedJump exercise_5_1_27_jump
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hE : E ∈ 𝓝[>] (c : ℝ)),
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hE : E ∈ 𝓝[<] (c : ℝ))]
  refine ⟨inferInstance, inferInstance, weight (e c) + remainder e c c, remainder e c c,
    ?_, ?_, (lt_add_of_pos_left _ (weight_pos _)).ne', add_sub_cancel_right _ _⟩
  · refine (tendsto_const_nhds.add (ht.mono_left nhdsWithin_le_nhds)).congr'
      (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    rw [split_at e c, step, if_pos (mem_Ioi.mp hy)]
  · refine (ht.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall ?_)
    intro y hy
    rw [split_at e c, step, if_neg (mem_Iio.mp hy).not_gt, zero_add]

end PrescribedJumps

theorem note_139 (e : C ↪ ℕ) {x : ℝ} (hx : x ∉ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, |y - x| < δ → |p358_l19 e y - p358_l19 e x| < ε := by
  have he : p358_l19 e = remainder e x := by
    funext y
    unfold p358_l19 remainder
    apply tsum_congr
    intro c
    have hc : (c : ℝ) ≠ x := fun h => hx (h ▸ c.property)
    simp only [rest, if_neg hc]
  rw [he]
  exact remainder_estimate e x ε hε

abbrev JumpSumEpsilonDeltaOffTheList := @note_139

end

end Bruckner.ElementaryRealAnalysis.Chapter05
