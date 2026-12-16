import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.PartialSum
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Mixed

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

def exercise_9_29_partial (j : Fin n) (f : E n → ℝ) (z : E n) :=
  lineDeriv ℝ f z (vec j)
noncomputable abbrev CoordinateDerivative := @exercise_9_29_partial
local notation "D" => exercise_9_29_partial

def exercise_9_29_iterated (l : List (Fin n)) (f : E n → ℝ) := l.foldr D f
noncomputable abbrev RepeatedPartial := @exercise_9_29_iterated
local notation "P" => exercise_9_29_iterated

theorem exercise_9_29_recursive (hs : IsOpen s) (k : ℕ) :
    ContDiffOn ℝ (k+1 : ℕ) g s ↔ ∀ j : Fin n,
      (∀ z ∈ s, LineDifferentiableAt ℝ g z (vec j)) ∧ ContDiffOn ℝ k (D j g) s := by
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen hs]
  constructor
  · rintro ⟨d,_,c⟩ j
    have H (z) (hz : z ∈ s) :=
      (d.differentiableAt (hs.mem_nhds hz)).hasFDerivAt.hasLineDerivAt (vec j)
    exact ⟨fun z hz => (H z hz).lineDifferentiableAt,
      (c.clm_apply (contDiffOn_const (c := vec j))).congr (fun z hz => (H z hz).lineDeriv)⟩
  intro h
  have C := theorem_9_21_scalar (g := g) hs (fun j => D j g)
    (fun j z hz => ((h j).1 z hz).hasLineDerivAt) (fun j => (h j).2.continuousOn)
  have d := C.differentiableOn one_ne_zero
  let L : Fin n → E n →L[ℝ] ℝ := fun j => PiLp.proj 2 (fun _ : Fin n => ℝ) j
  have A : ContDiffOn ℝ k (fun z => ∑ j, D j g z • L j) s :=
    ContDiffOn.sum (fun j _ => (h j).2.smul contDiffOn_const)
  refine ⟨d,by simp,A.congr ?_⟩
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  have eqv := congrArg (fderiv ℝ g z) (definition_9_1_standard n v)
  have H (j : Fin n) :=
    (d.differentiableAt (hs.mem_nhds hz)).hasFDerivAt.hasLineDerivAt (vec j)
  rw [← eqv,map_sum]
  simp [exercise_9_29_partial, fun j => (H j).lineDeriv, L,mul_comm]
noncomputable abbrev RecursiveSmoothness := @exercise_9_29_recursive

theorem helper_partial_order (hs : IsOpen s) (l : List (Fin n))
    (C : ContDiffOn ℝ (k+l.length : ℕ) g s) : ContDiffOn ℝ k (P l g) s := by
  induction l generalizing k with
  | nil => simpa [exercise_9_29_iterated] using C
  | cons i l ih =>
    have h : ContDiffOn ℝ (k+1+l.length : ℕ) g s := by
      rw [show k+1+l.length = k+(i::l).length by simp; omega]; exact C
    exact ((exercise_9_29_recursive hs k).mp (ih h) i).2
noncomputable abbrev OrderOfPartial := @helper_partial_order

theorem helper_partial_swap (hs : IsOpen s) (C : ContDiffOn ℝ 2 g s) (hx : x ∈ s)
    (i j : Fin n) : D i (D j g) x = D j (D i g) x := by
  have p := (exercise_9_29_recursive (g := g) hs 1).mp (by simpa)
  have q := (exercise_9_29_recursive (g := D i g) hs 0).mp (by simpa using (p i).2)
  let F := fun u v : ℝ => x + u • vec i + v • vec j
  have T : Tendsto (fun z : ℝ × ℝ => F z.1 z.2) (𝓝 (0,0)) (𝓝 x) := by
    have c : Continuous (fun z : ℝ × ℝ => F z.1 z.2) := by unfold F; fun_prop
    simpa [F] using c.tendsto (0,0)
  have H := theorem_9_41 (a := 0) (b := 0)
    (f := fun u v => g (F u v)) (p := fun u v => D i g (F u v))
    (q := fun u v => D j g (F u v)) (d := fun u v => D j (D i g) (F u v))
  have K := H (by
    filter_upwards [T.eventually (hs.mem_nhds hx)] with z hz
    refine ⟨?_,helper_line_at ((q j).1 _ hz).hasLineDerivAt,
      helper_line_at ((p j).1 _ hz).hasLineDerivAt⟩
    have e (t : ℝ) : F t z.2 = x + z.2 • vec j + t • vec i := add_right_comm _ _ _
    rw [show (fun u => g (F u z.2)) = fun u => g (x + z.2 • vec j + u • vec i) by
      simp only [e],e]
    rw [e] at hz
    exact helper_line_at ((p i).1 _ hz).hasLineDerivAt) (by
      have L := ((q j).2.continuousOn.continuousAt (hs.mem_nhds hx)).tendsto.comp T
      simpa [Function.comp_def,F,ContinuousAt] using L)
  have R : HasLineDerivAt ℝ (D j g) (D j (D i g) x) x (vec i) := by
    simpa [F,HasLineDerivAt] using K
  exact R.lineDeriv
noncomputable abbrev SwapPartials := @helper_partial_swap

theorem exercise_9_29 (hs : IsOpen s) {l r : List (Fin n)} (p : l.Perm r)
    (C : ContDiffOn ℝ l.length g s) : EqOn (P l g) (P r g) s := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons i p ih =>
    have H := ih (C.of_le (by simp))
    intro z hz
    have e := H.eventuallyEq_of_mem (hs.mem_nhds hz)
    exact e.lineDeriv_eq
  | swap i j l =>
    have H := helper_partial_order (g := g) (k := 2) hs l
      (by rw [show 2+l.length = (j::i::l).length by simp; omega]; exact C)
    intro z hz
    exact helper_partial_swap (g := P l g) hs (by simpa using H) hz j i
  | trans p q ih jh =>
    exact (ih C).trans (jh (by rwa [← p.length_eq]))
noncomputable abbrev PermutedPartials := @exercise_9_29

theorem exercise_9_29_example (hs : IsOpen s) (C : ContDiffOn ℝ 4 g s) (i j k : Fin n) :
    EqOn (P [i,j,i,k] g) (P [k,i,i,j] g) s := by
  apply exercise_9_29 hs
  · exact ((List.Perm.swap k i []).cons j |>.cons i).trans
      (((List.Perm.swap k j [i]).cons i).trans
        ((List.Perm.swap k i [j,i]).trans ((List.Perm.swap i j []).cons i |>.cons k)))
  simpa using C
noncomputable abbrev FourthPartialPermutation := @exercise_9_29_example

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
