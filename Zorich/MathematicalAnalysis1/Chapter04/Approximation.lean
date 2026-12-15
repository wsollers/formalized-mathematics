import Zorich.MathematicalAnalysis1.Chapter04.Modulus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.Lagrange

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Polynomial Set Metric
variable {a b : ℝ} {f : ℝ → ℝ} {P Q : ℝ[X]} {n : ℕ}

-- 190:4-9 definition PolynomialError | Uniform error for a bounded target on the given closed interval.
def exercise_4_2_10_delta (a b : ℝ) (f : ℝ → ℝ) (P : ℝ[X]) :=
  exercise_4_2_9_distance (Icc a b) f P.eval

-- 190:10-14 definition BestValue | Infimize over the indicated degree class, exact or bounded.
def exercise_4_2_10_E (a b : ℝ) (f : ℝ → ℝ) (D : Set ℝ[X]) :=
  sInf (exercise_4_2_10_delta a b f '' D)

-- 190:14-15 definition BestApproximation | Attainment includes membership in the prescribed class.
def exercise_4_2_10_best (a b : ℝ) (f : ℝ → ℝ) (D : Set ℝ[X]) (P : ℝ[X]) :=
  P ∈ D ∧ exercise_4_2_10_delta a b f P = exercise_4_2_10_E a b f D

abbrev PolynomialError := @exercise_4_2_10_delta
abbrev BestValue := @exercise_4_2_10_E
abbrev BestApproximation := @exercise_4_2_10_best
def exactClass (n : ℕ) : Set ℝ[X] := {P | P.degree = n}
def polyClass (n : ℕ) : Set ℝ[X] := {P | P.degree ≤ n}
def boundedTarget (a b : ℝ) (f : ℝ → ℝ) := ∃ M, ∀ x ∈ Icc a b, |f x| ≤ M

lemma boundedContinuous (h : ContinuousOn f (Icc a b)) : boundedTarget a b f := by
  obtain ⟨M,k⟩ := (isCompact_Icc.image_of_continuousOn h.abs).bddAbove
  exact ⟨M,fun x i => k (mem_image_of_mem _ i)⟩

lemma errorBound (h : boundedTarget a b f) (P : ℝ[X]) :
    BddAbove ((fun x => |f x-P.eval x|) '' Icc a b) := by
  obtain ⟨M,k⟩ := h
  obtain ⟨N,u⟩ := boundedContinuous (P.continuous.continuousOn (s := Icc a b))
  refine ⟨M+N,?_⟩
  rintro _ ⟨x,i,rfl⟩
  exact (abs_sub _ _).trans (add_le_add (k x i) (u x i))

lemma pointError (h : boundedTarget a b f) (P : ℝ[X]) {x} (i : x ∈ Icc a b) :
    |f x-P.eval x| ≤ PolynomialError a b f P :=
  le_csSup (errorBound h P) (mem_image_of_mem _ i)

lemma errorLe (p : a ≤ b) {M} (t : ∀ x ∈ Icc a b, |f x-P.eval x| ≤ M) :
    PolynomialError a b f P ≤ M := by
  apply csSup_le ((nonempty_Icc.mpr p).image _)
  rintro _ ⟨x,i,rfl⟩
  exact t x i

lemma boundBest (p : a ≤ b) (h : boundedTarget a b f) {D : Set ℝ[X]} (i : P ∈ D) :
    BestValue a b f D ≤ PolynomialError a b f P := by
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ i)
  rintro _ ⟨Q,_,rfl⟩
  exact (abs_nonneg _).trans (pointError h Q (left_mem_Icc.mpr p))

lemma bestIff (p : a ≤ b) (h : boundedTarget a b f) {D : Set ℝ[X]} :
    BestApproximation a b f D P ↔ P ∈ D ∧ ∀ Q ∈ D, PolynomialError a b f P ≤ PolynomialError a b f Q := by
  refine ⟨fun ⟨i,k⟩ => ⟨i,fun Q j => k.trans_le (boundBest p h j)⟩,fun ⟨i,k⟩ =>
    ⟨i,le_antisymm ?_ (boundBest p h i)⟩⟩
  apply le_csInf ⟨_,mem_image_of_mem _ i⟩
  rintro _ ⟨Q,j,rfl⟩; exact k Q j

-- A finite-dimensional space of competitors; the target need not belong to C[a,b].
lemma leastOnRange {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (p : a ≤ b) (h : boundedTarget a b f) (L : V →ₗ[ℝ] C(↥(Icc a b),ℝ)) :
    ∃ v, ∀ w, (⨆ x : Icc a b, |f x-L v x|) ≤ ⨆ x : Icc a b, |f x-L w x| := by
  letI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr p⟩⟩
  let φ (g : L.range) := ⨆ x : Icc a b, |f x-g.val x|
  obtain ⟨M,q⟩ := h
  have u (g : L.range) (x : Icc a b) : |f x-g.val x| ≤ φ g := by
    apply le_ciSup _ x
    refine ⟨M+‖g.val‖,forall_mem_range.mpr fun y => ?_⟩
    exact (abs_sub _ _).trans (add_le_add (q y y.2) (by
      simpa [Real.norm_eq_abs] using g.val.norm_coe_le_norm y))
  have t (g k : L.range) : φ g ≤ φ k + dist g k := by
    apply ciSup_le
    intro x
    have d : |k.val x-g.val x| ≤ dist g k := by
      rw [dist_comm]
      change _ ≤ dist k.val g.val
      simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := k.val) (g := g.val) x)
    exact (abs_sub_le _ _ _).trans (add_le_add (u k x) d)
  have c : Continuous φ := LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul
    fun g k => by
      simpa [Real.dist_eq] using (show |φ g-φ k| ≤ dist g k from abs_sub_le_iff.mpr
        ⟨by linarith [t g k],by linarith [t k g,dist_comm k g]⟩))
  have r (g : L.range) : ‖g‖ ≤ M+φ g := by
    apply (ContinuousMap.norm_le_of_nonempty g.val).mpr
    intro x
    rw [Real.norm_eq_abs]
    linarith [q x x.2,u g x,abs_sub_abs_le_abs_sub (g.val x) (f x),abs_sub_comm (f x) (g.val x)]
  have n : (0 : L.range) ∈ closedBall 0 (M+φ 0) := by
    simpa [mem_closedBall] using r 0
  obtain ⟨g,i,j⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,n⟩ c.continuousOn
  obtain ⟨v,k⟩ := g.2
  refine ⟨v,fun w => ?_⟩
  rw [k]
  let z : L.range := ⟨L w,w,rfl⟩
  change φ g ≤ φ z
  rcases le_total (φ 0) (φ z) with e|e
  · exact (j n).trans e
  exact j (show z ∈ closedBall 0 (M+φ 0) by
    rw [mem_closedBall,dist_zero_right]; exact (r z).trans (by linarith))

def onInterval (a b : ℝ) : ℝ[X] →ₗ[ℝ] C(↥(Icc a b),ℝ) where
  toFun P := ⟨fun x => P.eval x,P.continuous.comp continuous_subtype_val⟩
  map_add' P Q := by ext; simp
  map_smul' c P := by ext; simp [eval_smul]

lemma errorI (a b : ℝ) (f : ℝ → ℝ) (P : ℝ[X]) :
    PolynomialError a b f P = ⨆ x : Icc a b, |f x-onInterval a b P x| := by
  unfold PolynomialError exercise_4_2_10_delta exercise_4_2_9_distance iSup
  congr 1
  ext y
  exact ⟨fun ⟨x,i,k⟩ => ⟨⟨x,i⟩,k⟩,fun ⟨x,k⟩ => ⟨x,x.2,k⟩⟩

-- 190:18-21 exercise BestMultiple | Minimize on the image of the scalar line, including the zero direction.
theorem exercise_4_2_10_b (p : a ≤ b) (h : boundedTarget a b f) (P : ℝ[X]) :
    ∃ c : ℝ, ∀ d : ℝ, PolynomialError a b f (c • P) ≤ PolynomialError a b f (d • P) := by
  let L : ℝ →ₗ[ℝ] ℝ[X] := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight P
  obtain ⟨c,k⟩ := leastOnRange p h ((onInterval a b).comp L)
  exact ⟨c,fun d => by rw [errorI,errorI]; exact k d⟩

-- 190:24-25 correction BestBoundedDegree | The degree-at-most space has a finite-dimensional restriction image.
theorem exercise_4_2_10_d_corrected (p : a ≤ b) (h : boundedTarget a b f) (n : ℕ) :
    ∃ P, BestApproximation a b f (polyClass n) P := by
  letI : FiniteDimensional ℝ (degreeLT ℝ (n+1)) :=
    FiniteDimensional.of_injective (degreeLTEquiv ℝ (n+1)).toLinearMap (degreeLTEquiv ℝ (n+1)).injective
  obtain ⟨P,k⟩ := leastOnRange p h ((onInterval a b).comp (degreeLT ℝ (n+1)).subtype)
  have u (R : ℝ[X]) : R ∈ degreeLT ℝ (n+1) ↔ R ∈ polyClass n := by
    rw [degreeLT_succ_eq_degreeLE,mem_degreeLE] <;> rfl
  refine ⟨P,(bestIff p h).mpr ⟨(u _).mp P.2,fun Q i => ?_⟩⟩
  rw [errorI,errorI]
  exact k ⟨Q,(u _).mpr i⟩

-- 190:17-17 correction BestConstant | Including the zero constant gives a minimizer.
theorem exercise_4_2_10_a_corrected (p : a ≤ b) (h : boundedTarget a b f) :
    ∃ c : ℝ, BestApproximation a b f (polyClass 0) (C c) := by
  obtain ⟨P,i⟩ := exercise_4_2_10_d_corrected p h 0
  have e := eq_C_of_degree_le_zero (show P.degree ≤ 0 by simpa [polyClass] using i.1)
  exact ⟨P.coeff 0,by rw [← e]; exact i⟩

-- 190:22-23 correction RaiseDegree | The next closed degree space works for the same bounded target.
theorem exercise_4_2_10_c_corrected (p : a ≤ b) (h : boundedTarget a b f)
    (_ : ∃ P, BestApproximation a b f (polyClass n) P) :
    ∃ Q, BestApproximation a b f (polyClass (n+1)) Q :=
  exercise_4_2_10_d_corrected p h _

-- 190:17-17 counterexample ExactConstantFailure | A nonzero constant competing against zero is improved by halving.
theorem exercise_4_2_10_a_obstruction :
    ¬ ∃ P, BestApproximation 0 1 (fun _ => 0) (exactClass 0) P := by
  rintro ⟨P,i⟩
  have h : boundedTarget 0 1 (fun _ => 0) := ⟨0,by simp⟩
  have d : P.degree = 0 := by simpa [exactClass] using i.1
  obtain ⟨c,rfl⟩ : ∃ c, P = C c := ⟨_,eq_C_of_degree_le_zero d.le⟩
  have u : c ≠ 0 := by rintro rfl; simp at d
  have t := (bestIff zero_le_one h).mp i |>.2 (C (c/2))
    (by simp [exactClass,degree_C (div_ne_zero u (by norm_num : (2:ℝ) ≠ 0))])
  have v := (pointError h (C c) (left_mem_Icc.mpr zero_le_one)).trans
    (t.trans (errorLe zero_le_one (M := |c|/2) (by intros; simp [abs_div])))
  simp at v
  linarith [abs_pos.mpr u]

-- 190:22-23 counterexample ExactStepFailure | Constant one fits exactly in degree zero but has no best exact linear fit.
theorem exercise_4_2_10_c_obstruction :
    (∃ P, BestApproximation 0 1 (fun _ => 1) (exactClass 0) P) ∧
    ¬ ∃ P, BestApproximation 0 1 (fun _ => 1) (exactClass 1) P := by
  have h : boundedTarget 0 1 (fun _ => 1) := ⟨1,by simp⟩
  constructor
  · refine ⟨1,(bestIff zero_le_one h).mpr ⟨by simp [exactClass],fun Q _ =>
      (errorLe zero_le_one (M := 0) (by simp)).trans ?_⟩⟩
    exact (abs_nonneg _).trans (pointError h Q (left_mem_Icc.mpr zero_le_one))
  rintro ⟨P,i⟩
  have d : P.degree = 1 := by simpa [exactClass] using i.1
  let Q := C (1/2:ℝ)*P + C (1/2)
  have j : Q ∈ exactClass 1 := by
    have l : (C (1/2:ℝ)*P).degree = 1 := by rw [degree_mul,degree_C (by norm_num),zero_add,d]
    change Q.degree = _
    rw [show Q.degree = (C (1/2:ℝ)*P).degree from
      degree_add_eq_left_of_degree_lt (by rw [l,degree_C (by norm_num)]; norm_num),l]; simp
  have t := (bestIff zero_le_one h).mp i |>.2 Q j
  have k : PolynomialError 0 1 (fun _ => 1) Q ≤ PolynomialError 0 1 (fun _ => 1) P / 2 := by
    apply errorLe zero_le_one
    intro x hx
    have eq : 1-Q.eval x = (1-P.eval x)/2 := by simp [Q] <;> ring
    rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (pointError h P hx) (by norm_num)
  have e (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : P.eval x = 1 := by
    have v := pointError h P hx
    linarith [le_abs_self (1-P.eval x),neg_le_abs (1-P.eval x)]
  have z : P = 1 := eq_of_degrees_lt_of_eval_finset_eq (s := {0,1})
    (by norm_num [d]) (by norm_num) (by
      intro x hx; simp at hx; rw [eval_one]; apply e; rcases hx with rfl|rfl <;> norm_num)
  simp [z] at d

-- 190:24-25 counterexample ExactExistenceFailure | Failure already occurs at degree one on a nondegenerate interval.
theorem exercise_4_2_10_d_obstruction :
    boundedTarget 0 1 (fun _ => 1) ∧ ¬ ∃ P, BestApproximation 0 1 (fun _ => 1) (exactClass 1) P :=
  ⟨⟨1,by simp⟩,exercise_4_2_10_c_obstruction.2⟩

abbrev BestMultiple := @exercise_4_2_10_b
abbrev BestBoundedDegree := @exercise_4_2_10_d_corrected
abbrev BestConstant := @exercise_4_2_10_a_corrected
abbrev RaiseDegree := @exercise_4_2_10_c_corrected
abbrev ExactConstantFailure := @exercise_4_2_10_a_obstruction
abbrev ExactStepFailure := @exercise_4_2_10_c_obstruction
abbrev ExactExistenceFailure := @exercise_4_2_10_d_obstruction

end
end Zorich.MathematicalAnalysis1.Chapter04
