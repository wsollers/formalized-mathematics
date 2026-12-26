import Zorich.MathematicalAnalysis2.Chapter10.DifferentialAsMultilinearMap
import Zorich.MathematicalAnalysis2.Chapter10.HigherProductPartials

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget ArgumentSplit

universe u
variable {m : ℕ}

-- PDF 102:46–58. List the spaces for the multilinear partial
-- in the same order as the derivative indices. The first index
-- is separate, so the tuple always has at least one slot.
def slotCount : List (Fin m) → ℕ
  | [] => 1
  | _ :: rest => 1 + slotCount rest

theorem slotCount_eq (i : Fin m) (rest : List (Fin m)) :
    slotCount rest = (i :: rest).length := by
  induction rest generalizing i with
  | nil => rfl
  | cons j rest previous =>
    rw [slotCount, previous j, Nat.add_comm]
    rfl

def partialAxes (i : Fin m) : (rest : List (Fin m)) → Fin (slotCount rest) → Fin m
  | [] => fun _ => i
  | j :: rest => Fin.append (fun _ : Fin 1 => i) (partialAxes j rest)

variable (K : Type*) [RCLike K] (X : Fin m → Type u) (Y : Type u)
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]

abbrev axisMaps {r : ℕ} (axes : Fin r → Fin m) :=
  p074_l22 K (fun j => X (axes j)) Y

-- Proposition 4 of §10.2 groups the first space separately
-- from the remaining ones without changing the norm.
def prependPartialAxis {r : ℕ} (i : Fin m) (axes : Fin r → Fin m) :
    p074_l22 K (fun _ : Fin 1 => X i) (axisMaps K X Y axes) ≃ₗᵢ[K]
      axisMaps K X Y (Fin.append (fun _ : Fin 1 => i) axes) := by
  let all := Fin.append (fun _ : Fin 1 => i) axes
  let firstAxes := fun j : Fin 1 => all (j.castAdd r)
  let remaining := fun j : Fin r => all (j.natAdd 1)
  have head : firstAxes = fun _ => i := funext fun j => Fin.append_left _ _ j
  have tail : remaining = axes := funext fun j => Fin.append_right _ _ j
  have grouping : axisMaps K X (axisMaps K X Y remaining) firstAxes ≃ₗᵢ[K]
      axisMaps K X Y all :=
    proposition_10_2_4 (m := 1) (k := r) (fun j => X (all j))
  rw [head, tail] at grouping
  exact grouping

def partialArguments (i : Fin m) : (rest : List (Fin m)) →
    (partialRange K X Y (i :: rest)).carrier ≃ₗᵢ[K] axisMaps K X Y (partialAxes i rest)
  | [] => firstDifferentialInput K (X i) Y
  | j :: rest =>
    (transportDifferentialRange (X i) (partialArguments j rest)).trans
      ((firstDifferentialInput K (X i) _).trans (prependPartialAxis K X Y i (partialAxes j rest)))

end
end Zorich.MathematicalAnalysis2.Chapter10
