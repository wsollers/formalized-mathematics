import Tao.Analysis2.Chapter08.SignedSections

/-! Theorem 8.5.1 and the integral identity of Remark 8.5.2.
Section integrability holds almost everywhere, so changing the
representatives on the remaining points does not affect the result. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {f : Plane → ℝ}

theorem theorem_8_5_1 (hf : RealIntegrable univ f) :
    ∃ F G : Line → ℝ, RealIntegrable univ F ∧ RealIntegrable univ G ∧
      AlmostEvery univ (fun x : Line =>
        RealIntegrable univ (fun y : Line => f ![x 0,y 0]) ∧
        F x = realIntegral univ (fun y : Line => f ![x 0,y 0])) ∧
      AlmostEvery univ (fun y : Line =>
        RealIntegrable univ (fun x : Line => f ![x 0,y 0]) ∧
        G y = realIntegral univ (fun x : Line => f ![x 0,y 0])) ∧
      realIntegral univ F = realIntegral univ f ∧ realIntegral univ f = realIntegral univ G := by
  obtain ⟨F,hF,hi,hx⟩ := p200_l03 false hf
  obtain ⟨G,hG,hj,hy⟩ := p200_l03 true hf
  exact ⟨F,G,hF,hG,hx,hy,hi,hj.symm⟩

abbrev Fubini := @theorem_8_5_1

theorem remark_8_5_2 (hf : RealIntegrable univ f) :
    RealIntegrable univ (fun x : Line => realIntegral univ (fun y : Line => f ![x 0,y 0])) ∧
    RealIntegrable univ (fun y : Line => realIntegral univ (fun x : Line => f ![x 0,y 0])) ∧
    realIntegral univ (fun x : Line => realIntegral univ (fun y : Line => f ![x 0,y 0])) =
      realIntegral univ f ∧
    realIntegral univ f =
      realIntegral univ (fun y : Line => realIntegral univ (fun x : Line => f ![x 0,y 0])) := by
  obtain ⟨F,G,hF,hG,hx,hy,hi,hj⟩ := theorem_8_5_1 hf
  obtain ⟨hu,hu'⟩ := p196_l20 (g := fun x : Line =>
    realIntegral univ (fun y : Line => f ![x 0,y 0])) hF
    (aeConsequence hx fun _ _ h => h.2)
  obtain ⟨hv,hv'⟩ := p196_l20 (g := fun y : Line =>
    realIntegral univ (fun x : Line => f ![x 0,y 0])) hG
    (aeConsequence hy fun _ _ h => h.2)
  exact ⟨hu,hv,hu'.trans hi,hj.trans hv'.symm⟩

abbrev IteratedIntegralIdentity := @remark_8_5_2

end

end Tao.Analysis2.Chapter08
