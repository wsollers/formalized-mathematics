import Zorich.MathematicalAnalysis2.Chapter10.AttachedHigherDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y} {x : X} {k : ℕ}

-- PDF 101:18–24. A choice of one coordinate in each argument
-- is a tuple of indices. A basis indexed by Fin k records the
-- finite dimension without choosing any particular basis.
theorem p101_l18 (basis : Module.Basis (Fin k) K X) (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) (h : Fin (n + 1) → X) :
    let A := (multilinearDifferential n member).val
    let coordinate := fun j => basis.equivFun (h j)
    A h = A (fun j => ∑ i, coordinate j i • basis i) ∧
    A h = ∑ indices : Fin (n + 1) → Fin k,
      (∏ j, coordinate j (indices j)) • A (fun j => basis (indices j)) := by
  let A := (multilinearDifferential n member).val
  let coordinate := fun j => basis.equivFun (h j)
  let component := fun j i => coordinate j i • basis i
  have expand : (fun j => ∑ i, component j i) = h :=
    funext fun j => basis.sum_equivFun (h j)
  refine ⟨congrArg A expand.symm, ?_⟩
  -- Distribute the sums, then take each scalar out of its slot.
  have distribute := A.map_sum component
  rw [expand] at distribute
  apply distribute.trans
  refine Finset.sum_congr rfl ?_
  intro indices _
  exact A.map_smul_univ (fun j => coordinate j (indices j)) (fun j => basis (indices j))

abbrev HigherDifferentialInBasis := @p101_l18

end
end Zorich.MathematicalAnalysis2.Chapter10
