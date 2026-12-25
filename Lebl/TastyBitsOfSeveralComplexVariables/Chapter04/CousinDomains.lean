import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.AffineExtension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cousin

namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02

/-- Page 153, lines 3–4. On a plane domain the pole construction of
Exercise 2.1.1 gives a domain of holomorphy. Vanishing in degree (0, 1)
then supplies the common primitive used later in Theorem 4.6.5. -/
theorem p153_l03 {U : Set (Space 1)} {ι : Type*} {A : Cover U ι}
    {h : ι → ι → Space 1 → ℂ} (domain : Chapter00.p006_l08 U)
    (data : definition_4_6_1 A h) : p151_l34 A h := by
  have holomorphy := exercise_2_1_1 domain
  have vanishing := p139_l42 holomorphy 0 1 le_rfl
  exact theorem_4_6_5 domain.1 vanishing data
abbrev CousinIOnPlaneDomains := @p153_l03

/-- Page 153, lines 4–5. In any dimension, vanishing in bidegree (0, 1)
on a domain of holomorphy lets us solve the ∂̄ problem in Theorem 4.6.5. -/
theorem p153_l04 {n : ℕ} {U : Set (Space n)} {ι : Type*} {A : Cover U ι}
    {h : ι → ι → Space n → ℂ} (domain : definition_2_1_1 U)
    (data : definition_4_6_1 A h) : p151_l34 A h :=
  theorem_4_6_5 domain.1.1 (p139_l42 domain 0 1 le_rfl) data
abbrev CousinIOnDomainsOfHolomorphy := @p153_l04

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
