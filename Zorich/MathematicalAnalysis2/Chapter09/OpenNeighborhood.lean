import Mathlib.Topology.Defs.Basic

namespace Zorich.MathematicalAnalysis2.Chapter09

variable {X : Type*} [TopologicalSpace X]

-- PDF 28:13–14. Here a neighborhood must itself be open.
def definition_9_2_5 (x : X) (U : Set X) : Prop := IsOpen U ∧ x ∈ U

abbrev TopologicalNeighborhood := @definition_9_2_5

end Zorich.MathematicalAnalysis2.Chapter09
