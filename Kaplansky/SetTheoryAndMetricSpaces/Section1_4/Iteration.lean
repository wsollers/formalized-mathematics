import Kaplansky.SetTheoryAndMetricSpaces.Section1_4.Powers
import Mathlib.Dynamics.PeriodicPts.Lemmas

set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_4
universe u
variable {α : Type u}

theorem exercise_7 (f : α → α) (n : ℕ) (hn : 0 < n) (hf : f^[n] = id) :
    Function.Bijective f := by
  have hp : Function.periodicPts f = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Function.mk_mem_periodicPts hn (show f^[n] x = x by rw [hf]; rfl)
  simpa only [hp, Set.bijOn_univ] using Function.bijOn_periodicPts f
abbrev PositivePeriodImpliesBijection := @exercise_7

theorem exercise_8 (f : α → α) (hf : ∀ x, ∃ n > 0, f^[n] x = x) :
    Function.Bijective f := by
  have hp : Function.periodicPts f = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn, hx⟩ := hf x
    exact Function.mk_mem_periodicPts hn hx
  simpa only [hp, Set.bijOn_univ] using Function.bijOn_periodicPts f
abbrev LocalPeriodicityImpliesBijection := @exercise_8
end Kaplansky.SetTheoryAndMetricSpaces.Section1_4
