import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.AffineExtension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cousin
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Logarithms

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

/-- Page 155, lines 24–26. Lebl omits this proof. Take local logarithms
of the continuous units. Their differences are holomorphic, so first
vanishing gives a splitting whose exponentials descend to the cover. -/
theorem p155_l24 {n : ℕ} {U : Set (Space n)} {ι : Type*} {A : Cover U ι}
    {h : ι → ι → Space n → ℂ} (domain : definition_2_1_1 U)
    (data : definition_4_6_7 A h) {v : ι → Space n → ℂ}
    (continuous : ∀ i, ContinuousOn (v i) (A.W i))
    (nonzero : ∀ i z, z ∈ A.W i → v i z ≠ 0)
    (ratios : ∀ i j, Set.EqOn (fun z => v i z / v j z) (h i j) (A.W i ∩ A.W j)) :
    p154_l32 A h :=
  p155_l25 domain.1.1 (p139_l42 domain 0 1 le_rfl) data continuous nonzero ratios
abbrev ContinuousCousinIISufficesOnDomainsOfHolomorphy := @p155_l24

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
