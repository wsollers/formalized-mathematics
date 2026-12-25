import Tao.Analysis2.Chapter03.DarbouxAssociativity

/-! Remark 3.8.12 uses the integral over the real line to interchange
two integrations. Lemma 3.8.14 instead uses reflection of step functions
for commutativity and the three intervals of Exercise 3.8.6. -/

namespace Tao.Analysis2.Chapter03

abbrev compactIntegralBridge := @compactAreaBridge
abbrev convolutionBridge := @convolutionAreaBridge
abbrev convolutionCommutativeForEstimates := @proposition_3_8_11_b

end Tao.Analysis2.Chapter03
