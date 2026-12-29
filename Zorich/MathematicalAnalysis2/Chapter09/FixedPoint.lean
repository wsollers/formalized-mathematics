namespace Zorich.MathematicalAnalysis2.Chapter09

universe u

-- PDF 51:20–21. Equality with the image makes sense before
-- a metric or a contraction coefficient has been specified.
def definition_9_7_1 {X : Type u} (f : X → X) (a : X) := f a = a

abbrev FixedPointOfMapping := @definition_9_7_1

end Zorich.MathematicalAnalysis2.Chapter09
