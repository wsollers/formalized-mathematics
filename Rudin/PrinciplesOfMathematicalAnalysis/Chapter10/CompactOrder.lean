import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.CellMeasure

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b : R n} {f : (R n) → ℝ}
local notation "S" => definition_10_1_slice
local notation "J" => definition_10_1_iterated

theorem helper_bounded_stages (m : Measurable f) (h : ∃ M, ∀ x, ‖f x‖ ≤ M)
    (a b : R n) (l : List (Fin n)) :
    Measurable (J a b l f) ∧ ∃ M, ∀ x, ‖J a b l f x‖ ≤ M := by
  induction l with
  | nil => exact ⟨m,h⟩
  | cons i l ih =>
    obtain ⟨p,M,q⟩ := ih
    have u : Continuous (fun z : (R n) × ℝ => update z.1 i z.2) := by fun_prop
    constructor
    · exact ((p.comp u.measurable).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Icc (a i) (b i)))).measurable
    · refine ⟨_,fun x => norm_setIntegral_le_of_norm_le_const (μ := volume)
        (f := fun t => J a b l f (update x i t))
        (isCompact_Icc.measure_lt_top (K := Icc (a i) (b i))) (fun t _ => q _)⟩
noncomputable abbrev BoundedMeasurableStages := @helper_bounded_stages

theorem helper_bounded_swap (m : Measurable f) (h : ∃ M, ∀ x, ‖f x‖ ≤ M) (i j : Fin n) :
    S a b i (S a b j f) = S a b j (S a b i f) := by
  by_cases e : i = j
  · subst i; rfl
  funext x
  let A := Icc (a i) (b i)
  let B := Icc (a j) (b j)
  let F := fun u v : ℝ => f (update (update x i u) j v)
  have L : Continuous (fun p : ℝ × ℝ => update (update x i p.1) j p.2) := by fun_prop
  have I : Integrable (uncurry F) ((volume.restrict A).prod (volume.restrict B)) := by
    obtain ⟨M,q⟩ := h
    exact (integrable_const M).mono' (m.comp L.measurable).aestronglyMeasurable
      (Eventually.of_forall fun _ => q _)
  unfold definition_10_1_slice
  simpa only [F,A,B,update_comm e] using integral_integral_swap I
noncomputable abbrev BoundedAdjacentSwap := @helper_bounded_swap

theorem exercise_10_1 {K : Set (R n)} (k : IsCompact K) (c : ContinuousOn f K)
    {l r : List (Fin n)} (p : l.Perm r) :
    J a b l (K.indicator f) = J a b r (K.indicator f) := by
  have m : Measurable (K.indicator f) := by
    apply measurable_of_restrict_of_restrict_compl k.measurableSet
    · convert (continuousOn_iff_continuous_restrict.mp c).measurable using 1
      ext x; simp [Set.restrict]
    · convert (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : ↥(Kᶜ) => (0:ℝ))) using 1
      ext x; simp [Set.restrict,Set.indicator_of_notMem (show x.val ∉ K from x.property)]
  obtain ⟨M,q⟩ := k.exists_bound_of_continuousOn c
  have h : ∃ M, ∀ x, ‖K.indicator f x‖ ≤ M := by
    refine ⟨max M 0,fun x => ?_⟩
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact (q x hx).trans (le_max_left _ _)
    simp [indicator_of_notMem hx]
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (S a b i) ih
  | swap i j l =>
    obtain ⟨u,v⟩ := helper_bounded_stages m h a b l
    exact helper_bounded_swap u v j i
  | trans _ _ ih jh => exact ih.trans jh
noncomputable abbrev CompactIntegralOrder := @exercise_10_1

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
