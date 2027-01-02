import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariance
import Kinsey.TopologyOfSurfaces.Chapter05.AngleTotals

/-! Theorem 5.13 without connectedness: the count for a compact surface does
not depend on the finite complex that fills it. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Topology Module Chapter04 Angles
noncomputable section

variable {I J X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem cells_same {C : Cells I X} {K : Set I} {C' : Cells J X} {K' : Set J}
    (hK : CellComplex C K) (hK' : CellComplex C' K') (hR : Realization C K = univ)
    (hR' : Realization C' K' = univ) (le : ∀ i ∈ K, C.dim i ≤ 2) (le' : ∀ i ∈ K', C'.dim i ≤ 2)
    (hX : definition_4_6 1 X) : CellEuler C K hK = CellEuler C' K' hK' := by
  have (n : ℕ) := layer_finite hK n
  have (n : ℕ) := layer_finite hK' n
  letI (n : ℕ) : Fintype (Layer C K n) := Fintype.ofFinite _
  letI (n : ℕ) : Fintype (Layer C' K' n) := Fintype.ofFinite _
  obtain ⟨P,N,f⟩ := cells_pieces hK hR le
  obtain ⟨Q,M,g⟩ := cells_pieces hK' hR' le'
  have rk := count_same hX P N f Q M g
  rw [layer_card hK,layer_card hK,layer_card hK,layer_card hK',layer_card hK',layer_card hK'] at rk
  unfold CellEuler definition_5_9
  rw [p103_l17 C.dim hK.1.toFinset fun i hi => le i (hK.1.mem_toFinset.mp hi),
    p103_l17 C'.dim hK'.1.toFinset fun i hi => le' i (hK'.1.mem_toFinset.mp hi)]
  exact rk

end
end Kinsey.TopologyOfSurfaces.Chapter05
