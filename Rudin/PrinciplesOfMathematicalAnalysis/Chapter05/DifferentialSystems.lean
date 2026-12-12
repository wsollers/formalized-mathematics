import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.InitialValues
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exercise_5_28 {φ : ℝ → V → V} {u v : ℝ → V} {s : Set V}
    (H : ∀ t ∈ Icc a b, ∀ y ∈ s, ∀ z ∈ s, ‖φ t y-φ t z‖ ≤ m*‖y-z‖)
    (hu : MapsTo u (Icc a b) s) (hv : MapsTo v (Icc a b) s) (e : u a = v a)
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt u (φ t (u t)) (Icc a b) t)
    (k : ∀ t ∈ Icc a b, HasDerivWithinAt v (φ t (v t)) (Icc a b) t) :
    EqOn u v (Icc a b) := by
  have E := exercise_5_26 (u := fun t => u t - v t) (v := fun t => φ t (u t)-φ t (v t))
    (a := a) (b := b) (m := m) (fun t ht => (h t ht).sub (k t ht))
    (by simp [e]) (fun t ht => H t ht _ (hu ht) _ (hv ht))
  exact fun t ht => sub_eq_zero.mp (E t ht)
noncomputable abbrev VectorInitialValueUniqueness := @exercise_5_28

variable {n : ℕ}

theorem exercise_5_28_components {φ : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u v : ℝ → Fin n → ℝ} {s : Set (Fin n → ℝ)}
    (H : ∀ t ∈ Icc a b, ∀ y ∈ s, ∀ z ∈ s, ‖φ t y-φ t z‖ ≤ m*‖y-z‖)
    (hu : MapsTo u (Icc a b) s) (hv : MapsTo v (Icc a b) s) (e : ∀ i, u a i = v a i)
    (h : ∀ t ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => u y i) (φ t (u t) i) (Icc a b) t)
    (k : ∀ t ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => v y i) (φ t (v t) i) (Icc a b) t) :
    EqOn u v (Icc a b) :=
  exercise_5_28 H hu hv (funext e) (fun t ht => hasDerivWithinAt_pi.mpr (h t ht))
    (fun t ht => hasDerivWithinAt_pi.mpr (k t ht))
noncomputable abbrev CoordinateSystemUniqueness := @exercise_5_28_components

noncomputable def exercise_5_29_system (f : ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ)
    (t : ℝ) (y : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if h : i.val < n then y ⟨i.val+1,by omega⟩ else f t - ∑ j, g j t*y j
noncomputable abbrev CompanionDifferentialSystem := @exercise_5_29_system

theorem exercise_5_29_lipschitz (f : ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ)
    (h : ∀ j, ContinuousOn (g j) (Icc a b)) :
    ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ y z, ‖exercise_5_29_system f g t y -
      exercise_5_29_system f g t z‖ ≤ M * ‖y-z‖ := by
  have C : ContinuousOn (fun t => ∑ j, |g j t|) (Icc a b) :=
    continuousOn_finsetSum _ (fun j _ => (h j).abs)
  obtain ⟨M,B⟩ := isCompact_Icc.exists_bound_of_continuousOn C
  refine ⟨max 1 M,fun t ht y z => ?_⟩
  have HM : 1 ≤ max 1 M := le_max_left _ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [Pi.sub_apply,exercise_5_29_system]
  split
  · exact (norm_le_pi_norm (y-z) _).trans (le_mul_of_one_le_left (norm_nonneg _) HM)
  rw [sub_sub_sub_cancel_left,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have T : (∑ j, |g j t|) ≤ max 1 M :=
    (le_abs_self _).trans ((B t ht).trans (le_max_right _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_right T (norm_nonneg (y-z)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub,norm_mul,Real.norm_eq_abs,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y-z) j) (abs_nonneg _)
noncomputable abbrev UniformBoundForCompanionSystem := @exercise_5_29_lipschitz

theorem exercise_5_29 (f : ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ)
    (h : ∀ j, ContinuousOn (g j) (Icc a b)) (D E : ℕ → ℝ → ℝ)
    (d : ∀ t ∈ Icc a b, ∀ i ≤ n, HasDerivWithinAt (D i) (D (i+1) t) (Icc a b) t)
    (e : ∀ t ∈ Icc a b, ∀ i ≤ n, HasDerivWithinAt (E i) (E (i+1) t) (Icc a b) t)
    (p : ∀ t ∈ Icc a b, D (n+1) t + ∑ i, g i t * D i.val t = f t)
    (q : ∀ t ∈ Icc a b, E (n+1) t + ∑ i, g i t * E i.val t = f t)
    (c : ∀ i ≤ n, D i a = E i a) :
    ∀ i ≤ n, EqOn (D i) (E i) (Icc a b) := by
  obtain ⟨M,H⟩ := exercise_5_29_lipschitz f g h
  have A (U : ℕ → ℝ → ℝ)
      (k : ∀ t ∈ Icc a b, ∀ i ≤ n, HasDerivWithinAt (U i) (U (i+1) t) (Icc a b) t)
      (r : ∀ t ∈ Icc a b, U (n+1) t + ∑ i, g i t * U i.val t = f t)
      (t : ℝ) (ht : t ∈ Icc a b) (i : Fin (n+1)) :
      HasDerivWithinAt (U i.val) (exercise_5_29_system f g t (fun j => U j.val t) i) (Icc a b) t := by
    unfold exercise_5_29_system
    split
    · exact k t ht i.val (by omega)
    rw [show i.val = n by omega,← eq_sub_iff_add_eq.mpr (r t ht)]
    exact k t ht n le_rfl
  have K := exercise_5_28_components (φ := exercise_5_29_system f g) (a := a) (b := b)
    (u := fun t i => D i.val t) (v := fun t i => E i.val t) (s := univ) (m := M)
    (fun t ht y _ z _ => H t ht y z) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun i => c i.val (by omega)) (A D d p) (A E e q)
  exact fun i hi _ ht => congrFun (K ht) ⟨i,by omega⟩
noncomputable abbrev HigherOrderLinearEquationUniqueness := @exercise_5_29

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
