import Tao.Analysis2.Chapter07.MeasureGoal
import Mathlib.Algebra.Order.Disjointed
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Exercise 7.2.3, PDF 168. Write the increasing union as a union
of successive differences. For decreasing sets take complements
relative to the first set of finite measure. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Filter Topology
open scoped ENNReal

variable {n : ℕ} {H : Set (Coordinates n) → Prop} {m : Set (Coordinates n) → ℝ≥0∞}

theorem MeasureGoal.split (goal : MeasureGoal H m) {A B : Set (Coordinates n)}
    (hA : H A) (hB : H B) (sub : A ⊆ B) : m B = m A + m (B \ A) := by
  have eq := pairAdd goal.finiteAdd hA (differenceClosed goal.complement goal.boolean hB hA)
    disjoint_sdiff_self_right
  rwa [union_sdiff_cancel sub] at eq

theorem exercise_7_2_3_a (goal : MeasureGoal H m) {A : ℕ → Set (Coordinates n)}
    (h : ∀ j, H (A j)) (ha : Monotone A) :
    Tendsto (fun j => m (A j)) atTop (𝓝 (m (⋃ j, A j))) := by
  have hd (j) : H (disjointed A j) := by
    cases j with
    | zero => simpa only [disjointed_zero] using h 0
    | succ j =>
      rw [ha.disjointed_add_one]
      exact differenceClosed goal.complement goal.boolean (h _) (h _)
  have eq (j : ℕ) : m (A j) = ∑ i ∈ Finset.range (j+1), m (disjointed A i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,← ih,ha.disjointed_add_one]
      exact goal.split (h j) (h (j+1)) (ha (Nat.le_succ _))
  rw [← iUnion_disjointed (f := A),goal.countableAdd _ hd (disjoint_disjointed A)]
  simp_rw [eq]
  exact (ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)

abbrev ContinuityFromBelow := @exercise_7_2_3_a

theorem exercise_7_2_3_b (goal : MeasureGoal H m) {A : ℕ → Set (Coordinates n)}
    (h : ∀ j, H (A j)) (ha : Antitone A) (hfin : m (A 0) < ∞) :
    Tendsto (fun j => m (A j)) atTop (𝓝 (m (⋂ j, A j))) := by
  let B (j : ℕ) := A 0 \ A j
  have hb : Monotone B := fun _ _ hij => sdiff_subset_sdiff Subset.rfl (ha hij)
  have hm (j) : H (B j) := differenceClosed goal.complement goal.boolean (h 0) (h j)
  have lim := exercise_7_2_3_a goal hm hb
  have hu : (⋃ i, B i) = A 0 \ ⋂ i, A i := by
    ext x
    simp [B,not_forall,exists_and_left]
  rw [hu] at lim
  have eq {s} (hs : H s) (sub : s ⊆ A 0) : m (A 0) - m (A 0 \ s) = m s := by
    have he := goal.split hs (h 0) sub
    have hf : m (A 0 \ s) ≠ ∞ :=
      ne_top_of_le_ne_top hfin.ne (goal.mono _ _
        (differenceClosed goal.complement goal.boolean (h 0) hs) (h 0) sdiff_subset)
    exact (congrArg (fun v => v - m (A 0 \ s)) he).trans (ENNReal.add_sub_cancel_right hf)
  have t := ENNReal.Tendsto.sub (tendsto_const_nhds (x := m (A 0))) lim (.inl hfin.ne)
  rw [eq (goal.sigma A h).2 (iInter_subset A 0)] at t
  exact t.congr' (.of_forall fun i => eq (h i) (ha (Nat.zero_le _)))

abbrev ContinuityFromAbove := @exercise_7_2_3_b

end

end Tao.Analysis2.Chapter07
