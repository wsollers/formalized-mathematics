import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Modes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real Chapter06
open scoped ComplexConjugate

theorem helper_pair (a b : ℂ) (n : ℕ) (x : ℝ) :
    (a - b*Complex.I)/2 * Mode n x + (a + b*Complex.I)/2 * Mode (-(n:ℤ)) x =
    a*cos (n*x) + b*sin (n*x) := by
  have A (t : ℝ) := (trig_definitions t).2.2.1
  simp only [helper_mode_circle,Int.cast_neg,Int.cast_natCast,neg_mul,A,cos_neg,sin_neg,
    Complex.ofReal_neg]
  linear_combination -(b * (sin (n*x) : ℂ)) * Complex.I_sq
noncomputable abbrev PairedModes := @helper_pair

theorem definition_8_9_convert {f : ℝ → ℂ} (H : TrigonometricPolynomial f) :
    ∃ N c, f = TrigPartial c N := by
  obtain ⟨N,a,b,F⟩ := H
  let c := fun n : ℤ => if n = 0 then a 0 else
    if 0 < n then (a n.natAbs - b n.natAbs * Complex.I)/2
    else (a n.natAbs + b n.natAbs * Complex.I)/2
  refine ⟨N,c,?_⟩
  funext x
  rw [F]
  clear F
  induction N with
  | zero => simp [TrigPartial,definition_8_9_partial,Mode,definition_8_9_mode,c]
  | succ N ih =>
    have S : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
        insert ((N+1:ℕ):ℤ) (insert (-((N+1:ℕ):ℤ)) (Finset.Icc (-(N:ℤ)) N)) := by
      ext; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have G : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
      ext; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    unfold TrigPartial definition_8_9_partial at *
    rw [G,Finset.sum_insert (by simp),S,Finset.sum_insert (by
      simp only [Finset.mem_insert,Finset.mem_Icc]; omega),Finset.sum_insert (by
      simp only [Finset.mem_Icc]; omega)]
    have R : c (N+1 : ℕ) * Mode (N+1:ℕ) x + c (-((N+1:ℕ):ℤ)) * Mode (-((N+1:ℕ):ℤ)) x =
        a (N+1)*cos ((N+1:ℕ)*x) + b (N+1)*sin ((N+1:ℕ)*x) := by
      unfold c
      rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)]
      simpa only [Int.natAbs_neg,Int.natAbs_natCast] using helper_pair (a (N+1)) (b (N+1)) (N+1) x
    rw [← R,← ih]
    ring
noncomputable abbrev TrigonometricToExponential := @definition_8_9_convert

theorem definition_8_9_periodic {f : ℝ → ℂ} (H : TrigonometricPolynomial f) :
    Function.Periodic f (2*π) := by
  obtain ⟨N,c,rfl⟩ := definition_8_9_convert H
  intro x
  exact Finset.sum_congr rfl (fun n _ => congrArg (c n * ·) (definition_8_9_period n x))
noncomputable abbrev TrigonometricPolynomialPeriod := @definition_8_9_periodic

theorem helper_conj_mode (n : ℤ) (x : ℝ) : conj (Mode n x) = Mode (-n) x := by
  simp [Mode,definition_8_9_mode,← Complex.exp_conj]
noncomputable abbrev ConjugateMode := @helper_conj_mode

theorem definition_8_9_real (c : ℤ → ℂ) (N : ℕ) :
    (∀ x, conj (TrigPartial c N x) = TrigPartial c N x) ↔
      ∀ n ∈ Finset.Icc (-(N:ℤ)) N, c (-n) = conj (c n) := by
  let d := fun n => conj (c (-n))
  have A (x) : conj (TrigPartial c N x) = TrigPartial d N x := by
    unfold TrigPartial definition_8_9_partial
    rw [map_sum]
    refine Finset.sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_
    · simp only [Finset.mem_Icc]; intros; omega
    · simp only [Finset.mem_Icc]; intros; omega
    · simp
    · simp
    · intro i hi; simp [d,helper_conj_mode]
  simp_rw [A]
  constructor
  · intro h n hn
    have Q := congrArg (fun f => FourierCoefficient f n) (funext h)
    simp only [definition_8_9_recover,if_pos hn] at Q
    simpa [d] using congrArg (conj : ℂ → ℂ) Q
  intro h x
  apply Finset.sum_congr rfl
  intro n hn
  simp [d,h n hn]
noncomputable abbrev RealPolynomialSymmetry := @definition_8_9_real
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
