import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.TrigPolynomials
import Mathlib.Analysis.Fourier.AddCircle

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real AddCircle

theorem helper_fourier_mode (i : ℤ) (x : ℝ) :
    fourier i (x : AddCircle (2*π)) = Mode i x := by
  rw [fourier_coe_apply,Mode,definition_8_9_mode]
  congr 1
  push_cast
  field_simp
noncomputable abbrev CircleCharacterAsMode := @helper_fourier_mode

theorem helper_trig_reverse (c : ℤ → ℂ) (N : ℕ) :
    TrigonometricPolynomial (TrigPartial c N) := by
  let a := fun n : ℕ => if n = 0 then c 0 else c n + c (-n)
  let b := fun n : ℕ => (c n - c (-n))*Complex.I
  refine ⟨N,a,b,fun x => ?_⟩
  unfold TrigPartial definition_8_9_partial
  induction N with
  | zero => simp [a,Mode,definition_8_9_mode]
  | succ N ih =>
    have S : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
        insert ((N+1:ℕ):ℤ) (insert (-((N+1:ℕ):ℤ)) (Finset.Icc (-(N:ℤ)) N)) := by
      ext; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have G : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
      ext; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    rw [G,Finset.sum_insert (by simp),S,Finset.sum_insert (by
      simp only [Finset.mem_insert,Finset.mem_Icc]; omega),Finset.sum_insert (by
      simp only [Finset.mem_Icc]; omega),ih,← helper_pair]
    have E : (a (N+1) - b (N+1)*Complex.I)/2 = c (N+1:ℕ) := by
      simp only [a,b,Nat.succ_ne_zero,if_false,mul_assoc,Complex.I_mul_I]; ring
    have F : (a (N+1) + b (N+1)*Complex.I)/2 = c (-((N+1:ℕ):ℤ)) := by
      simp only [a,b,Nat.succ_ne_zero,if_false,mul_assoc,Complex.I_mul_I]; ring
    rw [E,F]; ring
noncomputable abbrev ExponentialToTrigonometric := @helper_trig_reverse

theorem theorem_8_15 {f : ℝ → ℂ} (Cf : Continuous f) (P : Function.Periodic f (2*π))
    {ε : ℝ} (p : 0 < ε) :
    ∃ g, TrigonometricPolynomial g ∧ ∀ t, ‖g t - f t‖ < ε := by
  letI : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  let F : C(AddCircle (2*π),ℂ) := ⟨P.lift,by
    rw [isQuotientMap_quotient_mk'.continuous_iff]; exact Cf⟩
  have A : F ∈ closure (↑(Submodule.span ℂ (range (@fourier (2*π)))) : Set C(AddCircle (2*π),ℂ)) := by
    change F ∈ (Submodule.span ℂ (range (@fourier (2*π)))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g,hg,E⟩ := Metric.mem_closure_iff.mp A ε p
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let N := c.support.sup Int.natAbs
  have U : c.support ⊆ Finset.Icc (-(N:ℤ)) N := by
    intro i hi
    have R : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hi
    rw [Finset.mem_Icc]; omega
  refine ⟨_,helper_trig_reverse c N,fun t => ?_⟩
  have D := (ContinuousMap.dist_apply_le_dist (t : AddCircle (2*π)) (f := F)
    (g := c.sum (fun i a => a • fourier i))).trans_lt E
  rw [dist_comm,dist_eq_norm] at D
  unfold TrigPartial definition_8_9_partial
  rw [← Finset.sum_subset U (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,zero_mul])]
  simpa only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,helper_fourier_mode] using! D
noncomputable abbrev TrigonometricApproximation := @theorem_8_15
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
