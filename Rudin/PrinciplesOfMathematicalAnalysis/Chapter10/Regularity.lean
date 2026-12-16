import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Curl

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

local notation "R" n:max => Fin n → ℝ
local notation "curl" => definition_10_42_curl
local notation "grad" => definition_10_42_grad
variable {E V : Set (R 3)} {F G H T S : (R 3) → R 3}

theorem helper_curl_sub (o : IsOpen E) (h : ContDiffOn ℝ 1 H E)
    (g : ContDiffOn ℝ 1 G E) :
    EqOn (curl (H - G)) (curl H - curl G) E := by
  intro x hx
  have sub (i : Fin 3) :
      fderiv ℝ (fun y => (H - G) y i) x =
      fderiv ℝ (fun y => H y i) x - fderiv ℝ (fun y => G y i) x :=
    fderiv_sub ((contDiffOn_pi.mp h i).differentiableOn one_ne_zero x hx |>.differentiableAt
      (o.mem_nhds hx)) ((contDiffOn_pi.mp g i).differentiableOn one_ne_zero x hx |>.differentiableAt
      (o.mem_nhds hx))
  simp only [definition_10_42_curl, sub]
  funext i
  fin_cases i <;> simp [definition_10_42_curl] <;> ring
noncomputable abbrev CurlOfDifference := @helper_curl_sub

theorem helper_curl_gauge (o : IsOpen E) (v : IsOpen V) (w : Convex ℝ V)
    (t : MapsTo T V E) (s : MapsTo S E V)
    (a : ContDiffOn ℝ 2 T V) (b : ContDiffOn ℝ 2 S E) (r : RightInvOn S T E)
    (g : ContDiffOn ℝ 1 G E) (q : EqOn F (curl G) E) :
    (∃ H, ContDiffOn ℝ 2 H E ∧ EqOn F (curl H) E) ↔
      ∃ u, ContDiffOn ℝ 2 u E ∧ ContDiffOn ℝ 2 (G + grad u) E := by
  constructor
  · rintro ⟨H,h,p⟩
    have j : ContDiffOn ℝ 1 H E := h.of_le (by decide)
    have z : EqOn (curl (H - G)) 0 E := by
      intro x hx
      rw [helper_curl_sub o j g hx, Pi.sub_apply, ← p hx, ← q hx, sub_self, Pi.zero_apply]
    obtain ⟨u,k,l⟩ := theorem_10_43_a_converse o v w t s a b r (j.sub g) z
    refine ⟨u,k,h.congr ?_⟩
    intro x hx
    rw [Pi.add_apply, ← l hx]
    change G x + (H x - G x) = H x
    abel
  · rintro ⟨u,k,l⟩
    refine ⟨_,l,fun x hx => ?_⟩
    have e := helper_curl_sub o (l.of_le (show 1 ≤ 2 by decide)) g hx
    rw [add_sub_cancel_left, theorem_10_43_a o k hx, Pi.zero_apply, Pi.sub_apply] at e
    exact (q hx).trans (sub_eq_zero.mp e.symm).symm
noncomputable abbrev VectorPotentialGaugeCriterion := @helper_curl_gauge

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
