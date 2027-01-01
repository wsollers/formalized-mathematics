import Wilansky.TopologyForAnalysis.Chapter02.SevenPoints
import Wilansky.TopologyForAnalysis.Chapter04.FiniteSpaces

namespace Wilansky.TopologyForAnalysis.Chapter04
open Chapter02

-- Supplied proof of the note to §4.1 Problem 106 (printed p. 50, PDF 70:49–50).
theorem p070_l49_seven : LabeledKolmogorovCount 7 = 6129859 :=
  (labeledKolmogorovCount_eq 7).trans FinitePreorders.partialOrders_seven

abbrev SevenPointTZeroCount := p070_l49_seven

end Wilansky.TopologyForAnalysis.Chapter04
