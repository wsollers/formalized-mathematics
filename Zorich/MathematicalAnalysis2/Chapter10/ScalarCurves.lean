import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.ContinuousMap.Algebra

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set

-- The same space on a closed segment occurs in (10.11), (10.12) and (10.15).
abbrev ScalarCurve (K : Type) [RCLike K] (a b : ℝ) := C(↥(Icc a b), K)

end Zorich.MathematicalAnalysis2.Chapter10
