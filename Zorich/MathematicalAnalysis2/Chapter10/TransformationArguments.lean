import Zorich.MathematicalAnalysis2.Chapter10.CompleteTransformationSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
namespace ArgumentSplit

-- Split n = m + k, allowing k = 0 as required for m = n.
variable {m k : ℕ} (X : Fin (m + k) → Type*)

abbrev First (i : Fin m) := X (i.castAdd k)
abbrev Last (j : Fin k) := X (j.natAdd m)

def first (z : ∀ i, X i) (i : Fin m) : First X i := z (i.castAdd k)
def last (z : ∀ i, X i) (j : Fin k) : Last X j := z (j.natAdd m)
def join (x : ∀ i, First X i) (y : ∀ j, Last X j) : ∀ i, X i := Fin.addCases x y

@[simp] theorem first_join (x : ∀ i, First X i) (y : ∀ j, Last X j) :
    first X (join X x y) = x := by
  funext i
  exact Fin.addCases_left i

@[simp] theorem last_join (x : ∀ i, First X i) (y : ∀ j, Last X j) :
    last X (join X x y) = y := by
  funext j
  exact Fin.addCases_right j

@[simp] theorem join_parts (z : ∀ i, X i) : join X (first X z) (last X z) = z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.addCases_left j
  · exact Fin.addCases_right j

-- Changes in one group do not affect the other group.
theorem updateFirst (z : ∀ i, X i) (i : Fin m) (u : First X i) :
    first X (Function.update z (i.castAdd k) u) = Function.update (first X z) i u ∧
    last X (Function.update z (i.castAdd k) u) = last X z := by
  constructor
  · funext j
    by_cases same : j = i
    · subst j
      simp [first]
    have different : j.castAdd k ≠ i.castAdd k := by
      simp only [Ne, Fin.ext_iff, Fin.val_castAdd]
      omega
    simp [first, Function.update_of_ne same, Function.update_of_ne different]
  funext j
  have different : j.natAdd m ≠ i.castAdd k := by
    simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  exact Function.update_of_ne different _ _

theorem updateLast (z : ∀ i, X i) (j : Fin k) (v : Last X j) :
    first X (Function.update z (j.natAdd m) v) = first X z ∧
    last X (Function.update z (j.natAdd m) v) = Function.update (last X z) j v := by
  constructor
  · funext i
    have different : i.castAdd k ≠ j.natAdd m := by
      simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    exact Function.update_of_ne different _ _
  funext i
  by_cases same : i = j
  · subst i
    simp [last]
  have different : i.natAdd m ≠ j.natAdd m := by
    simp only [Ne, Fin.ext_iff, Fin.val_natAdd]
    omega
  simp [last, Function.update_of_ne same, Function.update_of_ne different]

theorem join_updateFirst (x : ∀ i, First X i) (y : ∀ j, Last X j) (i : Fin m) (u : First X i) :
    join X (Function.update x i u) y = Function.update (join X x y) (i.castAdd k) u := by
  have result := join_parts X (Function.update (join X x y) (i.castAdd k) u)
  rwa [(updateFirst X _ i u).1, (updateFirst X _ i u).2, first_join, last_join] at result

theorem join_updateLast (x : ∀ i, First X i) (y : ∀ j, Last X j) (j : Fin k) (v : Last X j) :
    join X x (Function.update y j v) = Function.update (join X x y) (j.natAdd m) v := by
  have result := join_parts X (Function.update (join X x y) (j.natAdd m) v)
  rwa [(updateLast X _ j v).1, (updateLast X _ j v).2, first_join, last_join] at result

end ArgumentSplit
end
end Zorich.MathematicalAnalysis2.Chapter10
