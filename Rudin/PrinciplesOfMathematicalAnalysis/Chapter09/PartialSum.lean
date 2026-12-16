import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.PartialStep

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

theorem theorem_9_21_sum (hs : IsOpen s) (hx : x ∈ s) (d : Fin n → E n → ℝ)
    (hd : ∀ j z, z ∈ s → HasLineDerivAt ℝ g (d j z) z (vec j))
    (hc : ∀ j, ContinuousOn (d j) s) (I : Finset (Fin n)) :
    (fun h : E n => g (x + ∑ j ∈ I, h j • vec j) - g x - ∑ j ∈ I, h j * d j x) =o[𝓝 0] id := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    let p := fun h : E n => x + ∑ k ∈ I, h k • vec k
    have H := theorem_9_21_step hs hx j (d j) (hd j) (hc j) p
      (by unfold p; fun_prop) (by simp [p])
    refine (H.add ih).congr_left (fun h => ?_)
    simp only [Pi.add_apply, p, Finset.sum_insert hj]
    rw [add_comm (h j • vec j), ← add_assoc]
    ring
noncomputable abbrev CoordinateTelescoping := @theorem_9_21_sum

theorem theorem_9_21_scalar (hs : IsOpen s) (d : Fin n → E n → ℝ)
    (hd : ∀ j z, z ∈ s → HasLineDerivAt ℝ g (d j z) z (vec j))
    (hc : ∀ j, ContinuousOn (d j) s) : ContDiffOn ℝ 1 g s := by
  let P : Fin n → E n →L[ℝ] ℝ := fun j => PiLp.proj 2 (fun _ : Fin n => ℝ) j
  let A := fun z => ∑ j, d j z • P j
  have D : ∀ z ∈ s, HasFDerivAt g (A z) z := by
    intro z hz
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine (theorem_9_21_sum hs hz d hd hc Finset.univ).congr_left
      (fun h => ?_)
    rw [definition_9_1_standard]
    simp [A, P, ContinuousLinearMap.sum_apply, mul_comm]
  have C : ContinuousOn A s := by
    unfold A
    exact continuousOn_finsetSum _ fun j _ => (hc j).smul continuousOn_const
  have L := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := g) hs)
  simp only [zero_add, contDiffOn_zero] at L
  exact L.mpr ⟨fun z hz => (D z hz).differentiableAt.differentiableWithinAt,
    by simp, C.congr (fun z hz => (D z hz).fderiv)⟩
noncomputable abbrev ScalarContinuousPartials := @theorem_9_21_scalar

theorem theorem_9_21 (hs : IsOpen s) (f : E n → E m) :
    ContDiffOn ℝ 1 f s ↔ ∀ (i : Fin m) (j : Fin n),
      (∀ z ∈ s, LineDifferentiableAt ℝ (fun y => f y i) z (vec j)) ∧
      ContinuousOn (fun z => lineDeriv ℝ (fun y => f y i) z (vec j)) s := by
  constructor
  · intro H i j
    obtain ⟨D, C⟩ := (definition_9_20 hs).mp H
    have L (z) (hz : z ∈ s) := theorem_9_17
      ((D z hz).differentiableAt (hs.mem_nhds hz)).hasFDerivAt i j
    refine ⟨fun z hz => (L z hz).lineDifferentiableAt, ?_⟩
    have Q : ContinuousOn (fun z => helper_entries (fderiv ℝ f z) i j) s := by
      unfold helper_entries
      fun_prop
    exact Q.congr fun z hz => (L z hz).lineDeriv
  · intro h
    apply contDiffOn_piLp'
    intro i
    exact theorem_9_21_scalar hs (fun j z => lineDeriv ℝ (fun y => f y i) z (vec j))
      (fun j z hz => ((h i j).1 z hz).hasLineDerivAt) (fun j => (h i j).2)
noncomputable abbrev ContinuousPartialCriterion := @theorem_9_21

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
