import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.TaylorTuples

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

local notation "D" => exercise_9_29_partial
local notation "P" => exercise_9_29_iterated

def exercise_9_30_polynomial (m : ℕ) (f : E n → ℝ) (a v : E n) :=
  ∑ k ∈ Finset.range (m+1), (k.factorial : ℝ)⁻¹ * exercise_9_30_sum k f a v
noncomputable abbrev TaylorTuplePolynomial := @exercise_9_30_polynomial

theorem exercise_9_30_remainder (hs : IsOpen s) (C : ContDiffOn ℝ (m+1 : ℕ) g s)
    (v : E n) (h : ∀ t ∈ Icc (0:ℝ) 1, x+t • v ∈ s) :
    ∃ t ∈ Ioo (0:ℝ) 1, g (x+v) - exercise_9_30_polynomial m g x v =
      iteratedFDeriv ℝ (m+1) g (x+t • v) (fun _ => v) / (m+1).factorial := by
  let f := fun t : ℝ => g (x+t • v)
  have smooth (t) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ (m+1 : ℕ) f t :=
    (C.contDiffAt (hs.mem_nhds (h t ht))).comp t
      (show ContDiffAt ℝ (m+1 : ℕ) (fun u : ℝ => x+u • v) t by fun_prop)
  have J : ContDiffOn ℝ (m+1) f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simpa using (smooth _ ht).contDiffWithinAt (s := Icc 0 1)
  obtain ⟨t,ht,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := m) (zero_ne_one : (0:ℝ) ≠ 1) J
  rw [uIoo_of_lt zero_lt_one] at ht
  have l : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have p : taylorWithinEval f m (uIcc 0 1) 0 1 = exercise_9_30_polynomial m g x v := by
    rw [Chapter05.theorem_5_15_polynomial, uIcc_of_le zero_le_one]
    apply Finset.sum_congr rfl
    intro k hk
    have a : k ≤ m+1 := (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((smooth _ l).of_le (by exact_mod_cast a)) l]
    unfold f
    rw [exercise_9_30 hs (h 0 l) (C.of_le (by exact_mod_cast a))]
    simp
  rw [p,show f 1 = g (x+v) by simp [f],sub_zero,one_pow,mul_one] at e
  refine ⟨t,ht,?_⟩
  rw [e,← exercise_9_30_line hs (h t (Ioo_subset_Icc_self ht)) C]
noncomputable abbrev SegmentTaylorRemainder := @exercise_9_30_remainder

theorem exercise_9_30_limit (hs : IsOpen s) (hx : x ∈ s) (C : ContDiffOn ℝ (m+1 : ℕ) g s) :
    Tendsto (fun v => (g (x+v) - exercise_9_30_polynomial m g x v) / ‖v‖^m)
      (𝓝[≠] (0:E n)) (𝓝 0) := by
  let L := iteratedFDeriv ℝ (m+1) g
  let M := ‖L x‖ + 1
  have c : ContinuousAt L x := by
    have K := C.continuousOn_iteratedFDerivWithin le_rfl hs.uniqueDiffOn
    apply (K.congr (g := L) ?_).continuousAt (hs.mem_nhds hx)
    intro y hy
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
      (C.contDiffAt (hs.mem_nhds hy)) hy).symm
  have H : ∀ᶠ v in 𝓝 (0:E n), ∀ t ∈ Icc (0:ℝ) 1,
      x+t • v ∈ s ∧ ‖L (x+t • v)‖ < M := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have T : Tendsto (fun p : E n × ℝ => x+p.2 • p.1) (𝓝 (0,t)) (𝓝 x) := by
      have h : Continuous (fun p : E n × ℝ => x+p.2 • p.1) := by fun_prop
      simpa using h.tendsto (0,t)
    exact (T.eventually (hs.mem_nhds hx)).and ((c.norm.tendsto.comp T).eventually
      (gt_mem_nhds (show ‖L x‖ < M by unfold M; linarith)))
  let r := ((m+1).factorial : ℝ)
  have hr : 0 < r := by unfold r; positivity
  apply squeeze_zero_norm' _ (show Tendsto (fun v : E n => M*‖v‖/r) (𝓝[≠] 0) (𝓝 0) by
    simpa using (((continuous_norm.tendsto (0:E n)).const_mul M).div_const r).mono_left
      (nhdsWithin_le_nhds (s := {(0:E n)}ᶜ)))
  filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with v hv h
  obtain ⟨t,ht,e⟩ := exercise_9_30_remainder hs C v (fun t ht => (h t ht).1)
  have hp := norm_pos_iff.mpr (show v ≠ 0 from hv)
  have B := (L (x+t • v)).le_opNorm (fun _ => v)
  rw [e,norm_div,Real.norm_of_nonneg (pow_nonneg hp.le _),norm_div,
    Real.norm_of_nonneg hr.le]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at B
  calc
    _ ≤ (M * ‖v‖^(m+1) / r) / ‖v‖^m := by
      gcongr
      exact B.trans (mul_le_mul_of_nonneg_right (h t (Ioo_subset_Icc_self ht)).2.le (by positivity))
    _ = _ := by field_simp; ring
noncomputable abbrev NormalizedTaylorError := @exercise_9_30_limit

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
