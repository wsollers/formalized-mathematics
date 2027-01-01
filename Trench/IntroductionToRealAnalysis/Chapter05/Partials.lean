import Trench.IntroductionToRealAnalysis.Chapter05.Vectors
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05.Partials
open Set Filter Metric
open scoped Topology
variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev axis (i : Fin n) : E n := EuclideanSpace.single i 1
abbrev coord (i : Fin n) : E n →L[ℝ] ℝ := PiLp.proj _ _ i

abbrev HasPartial (f : E n → W) (a : W) (x : E n) (i : Fin n) := HasLineDerivAt ℝ f a x (axis i)
abbrev part (f : E n → W) (x : E n) (i : Fin n) := lineDeriv ℝ f x (axis i)

-- The first index is differentiated last.
def Mixed (f : E n → ℝ) (i j : Fin n) (x : E n) := part (fun y => part f y j) x i

-- The head of the list is differentiated first.
def IteratedPartial (f : E n → ℝ) : List (Fin n) → E n → ℝ
  | [] => f
  | i :: l => IteratedPartial (fun x => part f x i) l

def ContinuousPartials (f : E n → ℝ) (U : Set (E n)) :=
  ∀ i, (∀ x ∈ U, HasPartial f (part f x i) x i) ∧ ContinuousOn (fun x => part f x i) U

theorem sumAxes (x : E n) : ∑ i, x i • axis i = x := by
  ext j
  simp [axis,Finset.sum_apply,Pi.single_apply]

theorem normSquarePlane (x : E 2) : ‖x‖^2 = x 0^2+x 1^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem axisExpansion {f : E n → W} {A : E n →L[ℝ] W} {x : E n} (h : HasFDerivAt f A x)
    (v : E n) : A v = ∑ i, v i • part f x i := by
  have e (i : Fin n) : part f x i = A (axis i) := (h.hasLineDerivAt (axis i)).lineDeriv
  simp only [e,← map_smul,← map_sum,sumAxes]

theorem lineSlope {f : V → W} {x v : V} {t : ℝ} {a : W}
    (h : HasLineDerivAt ℝ f a (x+t • v) v) : HasDerivAt (fun s : ℝ => f (x+s • v)) a t := by
  have k : HasDerivAt (fun s : ℝ => f (x+t • v+s • v)) a (t-t) := by
    rw [sub_self]; exact h
  convert k.comp_sub_const t t using 3 with s
  rw [add_assoc,← add_smul]; congr 2; ring

private lemma oneStep {f : E n → ℝ} {y : E n} {i : Fin n} {r M : ℝ}
    (b : ∀ t ∈ Icc (0:ℝ) 1, ∃ a, HasPartial f a (y+t • (r • axis i)) i ∧ |a| ≤ M) :
    |f (y+r • axis i)-f y| ≤ |r| * M := by
  choose! d hd using b
  have q := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => f (y+t • (r • axis i))) (f' := fun t => r*d t) (C := |r| * M)
    (fun t ht => (lineSlope ((hd t ht).1.smul r)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hd t (Ico_subset_Icc_self ht)).2 (abs_nonneg r))
  simpa using q

-- Change one coordinate at a time, as in the book's proof of Theorem 5.3.10.
theorem coordinateSteps {f : E n → ℝ} (x h : E n) (M : ℝ) (m : 0 ≤ M)
    (b : ∀ y : E n, ‖y-x‖ ≤ (n+1:ℝ)*‖h‖ → ∀ i, ∃ a, HasPartial f a y i ∧ |a| ≤ M) :
    |f (x+h)-f x| ≤ n*(M*‖h‖) := by
  have c (i : Fin n) : |h i| ≤ ‖h‖ := PiLp.norm_apply_le h i
  have near (S : Finset (Fin n)) : ‖∑ i ∈ S, h i • axis i‖ ≤ S.card*‖h‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖h‖ fun i _ => ?_).trans_eq
      (nsmul_eq_mul _ _))
    simpa [axis,norm_smul] using c i
  have all (S : Finset (Fin n)) : |f (x+∑ i ∈ S, h i • axis i)-f x| ≤ S.card*(M*‖h‖) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have s := oneStep (f := f) (y := x+∑ i ∈ S, h i • axis i) (i := i) (r := h i) (M := M) (by
        intro t ht
        apply b
        rw [add_assoc,add_sub_cancel_left]
        refine (norm_add_le _ _).trans ?_
        have k : ‖t • (h i • (axis i : E n))‖ ≤ ‖h‖ := by
          simp only [norm_smul,axis,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs,
            abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (c i)
        have l : (S.card:ℝ) ≤ n := by
          exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
        nlinarith [near S,norm_nonneg h])
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_comm (h i • axis i),← add_assoc]
      push_cast
      have u := abs_sub_le (f (x+∑ i ∈ S, h i • axis i+h i • axis i))
        (f (x+∑ i ∈ S, h i • axis i)) (f x)
      have w := mul_le_mul_of_nonneg_right (c i) m
      linarith
  simpa [sumAxes] using all Finset.univ

end Trench.IntroductionToRealAnalysis.Chapter05.Partials
