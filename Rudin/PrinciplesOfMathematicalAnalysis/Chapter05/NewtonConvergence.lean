import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.NewtonStep
import Mathlib.Dynamics.FixedPoints.Topology

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Function
variable {r δ M : ℝ}

theorem exercise_5_25_b (hr : f r = 0) (hx : x ∈ Ioo r b)
    (h : ∀ t ∈ Ico r b, HasDerivAt f (F t) t)
    (k : ∀ t ∈ Ico r b, HasDerivAt F (G t) t)
    (p : ∀ t ∈ Ico r b, δ ≤ F t) (hd : 0 < δ)
    (q : ∀ t ∈ Ico r b, G t ∈ Icc 0 M) :
    let z := fun n : ℕ => (exercise_5_25_step f F)^[n] x
    Antitone z ∧ Tendsto z atTop (𝓝 r) ∧
    ∀ n, r ≤ z n ∧ (r < z n → z (n+1) < z n) ∧
      z (n+1)-r ≤ M/(2*δ)*(z n-r)^2 := by
  intro z
  have S (y : ℝ) (hy : y ∈ Ico r b) :
      exercise_5_25_step f F y ∈ Icc r y ∧
      (r < y → exercise_5_25_step f F y < y) ∧
      exercise_5_25_step f F y-r ≤ M/(2*δ)*(y-r)^2 := by
    rcases hy.1.eq_or_lt with e|e
    · subst y; simp [exercise_5_25_step,hr]
    have H (t : ℝ) (ht : t ∈ Icc r y) : t ∈ Ico r b := ⟨ht.1,ht.2.trans_lt hy.2⟩
    have P := hd.trans_le (p y hy)
    obtain ⟨t,ht,T⟩ := exercise_5_25_c hr e (fun t ht => h t (H t ht)) (fun t ht => k t (H t ht)) P
    obtain ⟨s,hs,E⟩ := theorem_5_10 (F := F) e
      (fun t ht => (h t (H t ht)).continuousAt.continuousWithinAt)
      (fun t ht => h t (H t (Ioo_subset_Icc_self ht)))
    have Y : exercise_5_25_step f F y < y := by
      rw [hr,sub_zero] at E
      exact sub_lt_self _ (div_pos (E.symm ▸ mul_pos (sub_pos.mpr e)
        (hd.trans_le (p s (H s (Ioo_subset_Icc_self hs)))) : 0 < f y) P)
    obtain ⟨Q,R⟩ := q t (H t (Ioo_subset_Icc_self ht))
    refine ⟨⟨sub_nonneg.mp (T.symm ▸ (by positivity : 0 ≤ G t/(2*F y)*(y-r)^2)),Y.le⟩,
      fun _ => Y, T.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (div_le_div₀ (Q.trans R) R (by positivity)
      (by linarith [p y hy])) (sq_nonneg _)
  have Z (n : ℕ) : z n ∈ Ico r b := by
    induction n with
    | zero => exact ⟨hx.1.le,hx.2⟩
    | succ n ih =>
      have A := (S _ ih).1
      unfold z
      rw [iterate_succ_apply']
      exact ⟨A.1,A.2.trans_lt ih.2⟩
  have T (n : ℕ) : z (n+1) = exercise_5_25_step f F (z n) := iterate_succ_apply' _ _ _
  have D : Antitone z := antitone_nat_of_succ_le fun n => (T n).trans_le (S _ (Z n)).1.2
  refine ⟨D,?_,fun n => ⟨(Z n).1,by rw [T]; exact (S _ (Z n)).2⟩⟩
  have L := tendsto_atTop_ciInf D ⟨r,forall_mem_range.mpr fun n => (Z n).1⟩
  have I : iInf z ∈ Ico r b := ⟨ge_of_tendsto L (Eventually.of_forall fun n => (Z n).1),
    lt_of_le_of_lt (le_of_tendsto L (Eventually.of_forall fun n => D (Nat.zero_le n))) hx.2⟩
  have C : ContinuousAt (exercise_5_25_step f F) (iInf z) :=
    continuousAt_id.sub ((h _ I).continuousAt.div (k _ I).continuousAt (hd.trans_le (p _ I)).ne')
  have W : exercise_5_25_step f F (iInf z) = iInf z := isFixedPt_of_tendsto_iterate L C
  rcases I.1.eq_or_lt with e|e
  · rwa [e]
  exact ((S _ I).2.1 e).ne W |>.elim
noncomputable abbrev NewtonMonotoneConvergenceAndQuadraticBound := @exercise_5_25_b

theorem exercise_5_25_d {z : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (h : ∀ n, r ≤ z n) (k : ∀ n, z (n+1)-r ≤ A*(z n-r)^2) (n : ℕ) :
    0 ≤ z n-r ∧ z n-r ≤ 1/A*(A*(z 0-r))^(2^n) := by
  refine ⟨sub_nonneg.mpr (h n),?_⟩
  have H (i : ℕ) : A*(z i-r) ≤ (A*(z 0-r))^(2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_mul]
      exact (mul_le_mul_of_nonneg_left (k i) ha.le).trans
        ((show A*(A*(z i-r)^2) = (A*(z i-r))^2 by ring).trans_le
          (pow_le_pow_left₀ (mul_nonneg ha.le (sub_nonneg.mpr (h i))) ih 2))
  rw [one_div,inv_mul_eq_div,le_div_iff₀ ha,mul_comm]
  exact H n
noncomputable abbrev NewtonDoublyExponentialErrorEstimate := @exercise_5_25_d


theorem exercise_5_25_e (hr : f r = 0) (hd : 0 < δ)
    (h : ∀ᶠ t in 𝓝 r, HasDerivAt f (F t) t ∧ HasDerivAt F (G t) t ∧ δ ≤ F t ∧ |G t| ≤ M) :
    (∀ᶠ t in 𝓝 r, HasDerivAt (exercise_5_25_step f F) (f t*G t/(F t)^2) t) ∧
    Tendsto (deriv (exercise_5_25_step f F)) (𝓝 r) (𝓝 0) := by
  have D : ∀ᶠ t in 𝓝 r, HasDerivAt (exercise_5_25_step f F) (f t*G t/(F t)^2) t := by
    filter_upwards [h] with t ht
    have P := hd.trans_le ht.2.2.1
    convert! (hasDerivAt_id' t).sub (ht.1.div ht.2.1 P.ne') using 1
    field_simp; ring
  refine ⟨D,?_⟩
  have T := (h.self_of_nhds.1.continuousAt.tendsto.abs.mul_const M).div_const (δ^2)
  rw [hr,abs_zero,zero_mul,zero_div] at T
  apply squeeze_zero_norm' _ T
  filter_upwards [D,h] with t H ht
  have P := hd.trans_le ht.2.2.1
  rw [H.deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (F t)^2)]
  have hm := (abs_nonneg _).trans ht.2.2.2
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht.2.2.2 (abs_nonneg _))
    (by positivity) (pow_le_pow_left₀ hd.le ht.2.2.1 2)
noncomputable abbrev NewtonMapDerivativeVanishesAtRoot := @exercise_5_25_e

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
