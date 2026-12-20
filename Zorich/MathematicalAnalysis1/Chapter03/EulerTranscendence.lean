import Bruckner.ElementaryRealAnalysis.Chapter02.HermiteExponential

namespace Zorich.MathematicalAnalysis1.Chapter03

-- 124:55-56 The earlier factorial estimate gives only irrationality.
theorem p124_l55 : Transcendental ℚ (Real.exp 1) :=
  Bruckner.ElementaryRealAnalysis.Chapter02.p063_l20_rat
abbrev EulerTranscendental := p124_l55

end Zorich.MathematicalAnalysis1.Chapter03
