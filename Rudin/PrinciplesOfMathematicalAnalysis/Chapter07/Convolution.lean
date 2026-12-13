import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Kernel
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Polynomials
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Transport

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Chapter06 Polynomial

theorem helper_translated_moment (n : ℕ) (g : ℝ → ℝ) (G : Continuous g) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x =
      RiemannIntegral (fun t => g t*(t-x)^n) 0 1 := by
  induction n generalizing g with
  | zero => exact ⟨C (RiemannIntegral g 0 1),fun x => by simp⟩
  | succ n ih =>
    obtain ⟨p,P⟩ := ih (fun t => g t*t) (by fun_prop)
    obtain ⟨q,Q⟩ := ih g G
    refine ⟨p-Polynomial.X*q,fun x => ?_⟩
    have A : RiemannIntegrable (fun t => g t*t*(t-x)^n) 0 1 :=
      theorem_6_8 zero_le_one (monotone_id.monotoneOn _) (by fun_prop)
    have B : RiemannIntegrable (fun t => g t*(t-x)^n) 0 1 :=
      theorem_6_8 zero_le_one (monotone_id.monotoneOn _) (by fun_prop)
    have H := theorem_6_12_scale B x
    have T := (helper_sub_integral A H.1).2
    rw [H.2] at T
    rw [eval_sub,eval_mul,eval_X,P,Q,show (fun t => g t*(t-x)^(n+1)) =
      fun t => g t*t*(t-x)^n-x*(g t*(t-x)^n) by ext; ring]
    exact T.symm
noncomputable abbrev TranslatedMomentPolynomial := @helper_translated_moment

theorem helper_kernel_polynomial (g : ℝ → ℝ) (G : Continuous g) (q : Polynomial ℝ) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x =
      RiemannIntegral (fun t => g t*q.eval (t-x)) 0 1 := by
  induction q using Polynomial.induction_on' with
  | add r s hr hs =>
    obtain ⟨p,P⟩ := hr
    obtain ⟨q,Q⟩ := hs
    refine ⟨p+q,fun x => ?_⟩
    have H (w : Polynomial ℝ) : RiemannIntegrable (fun t => g t*w.eval (t-x)) 0 1 :=
      theorem_6_8 zero_le_one (monotone_id.monotoneOn _) (by fun_prop)
    simp only [eval_add,mul_add,P,Q]
    exact (theorem_6_12 (H r) (H s)).2.symm
  | monomial n c =>
    obtain ⟨p,P⟩ := helper_translated_moment n (fun t => g t*c) (by fun_prop)
    exact ⟨p,fun x => by simpa only [eval_monomial,mul_assoc] using P x⟩
noncomputable abbrev PolynomialConvolutionOnUnitInterval := @helper_kernel_polynomial

theorem helper_translate_kernel {g Q : ℝ → ℝ} (G : Continuous g) (C : Continuous Q)
    (Z : ∀ t, t ≤ 0 ∨ 1 ≤ t → g t = 0) (hx : x ∈ Icc (0:ℝ) 1) :
    RiemannIntegral (fun t => g (x+t)*Q t) (-1) 1 =
    RiemannIntegral (fun t => g t*Q (t-x)) 0 1 := by
  let F := fun t => g t*Q (t-x)
  have h : x + -1 ≤ 0 := by linarith [hx.2]
  have k : 1 ≤ x+1 := by linarith [hx.1]
  have H : RiemannIntegrable F (x + -1) (x+1) :=
    theorem_6_8 (by linarith) (monotone_id.monotoneOn _) (by unfold F; fun_prop)
  have T := theorem_6_19_ordinary (φ := fun t => x+t) (d := fun _ => 1)
    (a := -1) (b := 1) (by norm_num) (fun _ _ _ _ l => by dsimp; linarith)
    (by fun_prop) H (fun t _ => (hasDerivAt_id' t).const_add x)
    (helper_constant (by norm_num) (monotone_id.monotoneOn _) 1).1
  have U : RiemannIntegral F (x + -1) (x+1) =
      RiemannIntegral (fun t => g (x+t)*Q t) (-1) 1 := by simpa [F] using T.2
  obtain ⟨A,B,E⟩ := theorem_6_12_c H h (zero_le_one.trans k)
  obtain ⟨_,D,J⟩ := theorem_6_12_c B zero_le_one k
  have L := helper_zero_samples A (fun u v _ l r =>
    ⟨v,right_mem_Icc.mpr l.le,by simp [F,Z v (.inl r)]⟩)
  have R := helper_zero_samples D (fun u v i l _ =>
    ⟨u,left_mem_Icc.mpr l.le,by simp [F,Z u (.inr i)]⟩)
  rw [← U]
  change RSIntegral F id _ _ = RSIntegral F id _ _
  rw [← E,L,zero_add,← J,R,add_zero]
noncomputable abbrev ShiftSupportedConvolution := @helper_translate_kernel

theorem kernel_convolution {g : ℝ → ℝ} (G : Continuous g)
    (Z : ∀ t, t ≤ 0 ∨ 1 ≤ t → g t = 0) :
    ∃ (c : ℕ → ℝ) (p : ℕ → Polynomial ℝ),
      (∀ n, 0 < c n ∧ c n < Real.sqrt (n+1) ∧
        RiemannIntegral (fun t => c n*(1-t^2)^(n+1)) (-1) 1 = 1) ∧
      (∀ n, ∀ x ∈ Icc (0:ℝ) 1, (p n).eval x =
        RiemannIntegral (fun t => g (x+t)*(c n*(1-t^2)^(n+1))) (-1) 1) ∧
      TendstoUniformlyOn (fun n x => (p n).eval x) g atTop (Icc 0 1) := by
  choose c H using fun n : ℕ => approximation_kernel (n+1) (by omega)
  let q := fun n => Polynomial.C (c n)*(1-Polynomial.X^2)^(n+1)
  choose p P using fun n => helper_kernel_polynomial g G (q n)
  let Q := fun n (t : ℝ) => c n*(1-t^2)^(n+1)
  have R (n) (x) (hx : x ∈ Icc (0:ℝ) 1) :
      (p n).eval x = RiemannIntegral (fun t => g (x+t)*Q n t) (-1) 1 := by
    rw [P,helper_translate_kernel G (show Continuous (Q n) by unfold Q; fun_prop) Z hx]
    simp [q,Q]
  refine ⟨c,p,fun n => ⟨(H n).1,by simpa using (H n).2.1,(H n).2.2.1⟩,R,
    Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  obtain ⟨M,B⟩ := helper_compact_bound (G.continuousOn (s := Icc (-1:ℝ) 2))
  obtain ⟨δ,d,U⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous G.continuousOn
      (s := Icc (-1:ℝ) 2)) _ (half_pos he)
  let η := min δ 1
  have hη := lt_min d zero_lt_one
  let w := fun n : ℕ => Real.sqrt ((n+1:ℕ):ℝ)*(1-η^2)^(n+1)
  have L : Tendsto w atTop (𝓝 0) := (theorem_7_26_decay hη (min_le_right _ _)).comp
    (tendsto_add_atTop_nat 1)
  have V := L.const_mul (4*M)
  rw [mul_zero] at V
  filter_upwards [V.eventually (gt_mem_nhds (half_pos he))] with n hn x hx
  rw [dist_comm,Real.dist_eq,R n x hx]
  have A : RiemannIntegrable (Q n) (-1) 1 :=
    theorem_6_8 (by norm_num) (monotone_id.monotoneOn _) (by unfold Q; fun_prop)
  have I : RSIntegral (Q n) id (-1) 1 = 1 := (H n).2.2.1
  have K : RiemannIntegrable (fun t => g (x+t)*Q n t) (-1) 1 :=
    theorem_6_8 (by norm_num) (monotone_id.monotoneOn _) (by unfold Q; fun_prop)
  have D := theorem_6_12_scale A (g x)
  have J := helper_sub_integral K D.1
  have Y := theorem_6_13_abs J.1
  have W := theorem_6_12_scale A (ε/2)
  have O := helper_constant A.1 A.2.1 (2*M*w n)
  have S := theorem_6_12 W.1 O.1
  have E := theorem_6_12_b Y.1 S.1 (by
    intro t ht
    have tx : x+t ∈ Icc (-1:ℝ) 2 := ⟨by linarith [hx.1,ht.1],by linarith [hx.2,ht.2]⟩
    have xx : x ∈ Icc (-1:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have i : 0 ≤ Q n t := mul_nonneg (H n).1.le (pow_nonneg (by nlinarith [ht.1,ht.2]) _)
    have j : 0 ≤ M := (abs_nonneg _).trans (B x xx)
    have k : 0 ≤ w n := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by
      have : η ≤ 1 := min_le_right _ _; nlinarith) _)
    rw [← sub_mul,abs_mul,abs_of_nonneg i]
    rcases lt_or_ge |t| η with l|l
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ i
      have r := U _ tx _ xx (by rw [Real.dist_eq,add_sub_cancel_left]; exact l.trans_le (min_le_left _ _))
      simpa only [Real.dist_eq] using r.le
    apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul _ ((H n).2.2.2 η hη t l (abs_le.mpr ht)).2 i (by positivity)
    linarith [abs_sub (g (x+t)) (g x),B (x+t) tx,B x xx])
  have F := Y.2.trans E
  rw [J.2,D.2,S.2,W.2,O.2,I,mul_one,mul_one] at F
  simp only [id_eq] at F
  exact F.trans_lt (by linarith)
noncomputable abbrev KernelConvolution := @kernel_convolution

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
