import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Convergence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

theorem ambient_convergence_example :
    definition_3_1 (fun n : ℕ => (1:ℝ)/(n+1)) 0 ∧
    ¬ converges (fun n : ℕ => (⟨1/(n+1),by positivity⟩ : {x : ℝ // 0 < x})) := by
  refine ⟨(helper_limit_iff _ _).mpr tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  rintro ⟨p,hp⟩
  have hreal := continuous_subtype_val.tendsto p |>.comp ((helper_limit_iff _ _).mp hp)
  have he : p.val = 0 := tendsto_nhds_unique hreal tendsto_one_div_add_atTop_nhds_zero_nat
  exact (ne_of_gt p.property) he
abbrev ConvergenceDependsOnAmbientSpace := @ambient_convergence_example

theorem example_3_1a :
    definition_3_1 (fun n : ℕ => (1:ℂ)/(n+1)) 0 ∧
    sequence_bounded (fun n : ℕ => (1:ℂ)/(n+1)) ∧
    (Set.range (fun n : ℕ => (1:ℂ)/(n+1))).Infinite := by
  have h : definition_3_1 (fun n : ℕ => (1:ℂ)/(n+1)) 0 :=
    (helper_limit_iff _ _).mpr tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨h,theorem_3_2c _ ⟨0,h⟩,Set.infinite_range_of_injective ?_⟩
  intro m n he
  have he' : (m:ℂ)+1=(n:ℂ)+1 := by simpa only [one_div,inv_inj] using he
  exact Nat.cast_injective (add_right_cancel he')
abbrev ReciprocalSequenceConvergesWithInfiniteBoundedRange := @example_3_1a

theorem example_3_1b :
    ¬ sequence_bounded (fun n : ℕ => ((n+1:ℕ):ℂ)^2) ∧
    diverges (fun n : ℕ => ((n+1:ℕ):ℂ)^2) ∧
    (Set.range (fun n : ℕ => ((n+1:ℕ):ℂ)^2)).Infinite := by
  have hn : ¬ sequence_bounded (fun n : ℕ => ((n+1:ℕ):ℂ)^2) := by
    intro h
    obtain ⟨C,hC⟩ := (Metric.isBounded_range_iff.mp ((helper_bounded_iff _).mp h))
    obtain ⟨n,hn⟩ := exists_nat_gt (max C 1)
    have hdist := hC n 0
    have hnR : (1:ℝ)<n := (le_max_right _ _).trans_lt hn
    have hnC : C<(n:ℝ) := (le_max_left _ _).trans_lt hn
    have he : dist (((n+1:ℕ):ℂ)^2) (((0+1:ℕ):ℂ)^2) = ((n:ℝ)+1)^2-1 := by
      rw [dist_eq_norm]
      have hz : (((n+1:ℕ):ℂ)^2 - ((0+1:ℕ):ℂ)^2) = (((n:ℝ)+1)^2-1 : ℝ) := by push_cast; ring
      rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by nlinarith)]
    rw [he] at hdist
    nlinarith
  refine ⟨hn,fun h => hn (theorem_3_2c _ h),Set.infinite_range_of_injective ?_⟩
  intro m n h
  have h' := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,pow_two,mul_zero,sub_zero] at h'
  have he : (m:ℝ)=(n:ℝ) := by push_cast at h'; nlinarith
  exact Nat.cast_injective he
abbrev SquareSequenceIsUnboundedDivergentAndInfinite := @example_3_1b

theorem helper_alternating_reciprocal_norm (n : ℕ) :
    ‖(-1:ℂ)^(n+1)/((n:ℂ)+1)‖ = 1/((n:ℝ)+1) := by
  rw [norm_div,norm_pow]
  simp only [norm_neg,norm_one,one_pow]
  congr 1
  have he : (n:ℂ)+1 = ((n+1:ℕ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_natCast]
  push_cast
  rfl

abbrev AlternatingReciprocalNormFormula := @helper_alternating_reciprocal_norm

theorem example_3_1c :
    definition_3_1 (fun n : ℕ => (1:ℂ)+(-1:ℂ)^(n+1)/(n+1)) 1 ∧
    sequence_bounded (fun n : ℕ => (1:ℂ)+(-1:ℂ)^(n+1)/(n+1)) ∧
    (Set.range (fun n : ℕ => (1:ℂ)+(-1:ℂ)^(n+1)/(n+1))).Infinite := by
  have ht := squeeze_zero_norm (fun n => (helper_alternating_reciprocal_norm n).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0))
  have h : definition_3_1 (fun n : ℕ => (1:ℂ)+(-1:ℂ)^(n+1)/(n+1)) 1 := by
    apply (helper_limit_iff _ _).mpr
    simpa only [add_zero] using tendsto_const_nhds.add ht
  refine ⟨h,theorem_3_2c _ ⟨1,h⟩,Set.infinite_range_of_injective ?_⟩
  intro m n he
  have he' := congrArg (fun z : ℂ => ‖z-1‖) he
  simp only [add_sub_cancel_left,helper_alternating_reciprocal_norm,one_div,inv_inj] at he'
  exact Nat.cast_injective (add_right_cancel he')
abbrev AlternatingReciprocalsConvergeWithInfiniteBoundedRange := @example_3_1c

theorem example_3_1d :
    diverges (fun n : ℕ => Complex.I^n) ∧ sequence_bounded (fun n : ℕ => Complex.I^n) ∧
    (Set.range (fun n : ℕ => Complex.I^n)).Finite := by
  have hf : (Set.range (fun n : ℕ => Complex.I^n)).Finite := by
    apply (Set.finite_range (fun n : Fin 4 => Complex.I^(n:ℕ))).subset
    rintro z ⟨n,rfl⟩
    exact ⟨⟨n%4,Nat.mod_lt n (by decide)⟩,(Complex.I_pow_eq_pow_mod n).symm⟩
  refine ⟨?_,(helper_bounded_iff _).mpr hf.isBounded,hf⟩
  rintro ⟨p,hp⟩
  have h1 := (all_subsequences_converge _ _).mp hp (fun n => 4*n) (by intro m n h; dsimp; omega)
  have h2 := (all_subsequences_converge _ _).mp hp (fun n => 4*n+2) (by intro m n h; dsimp; omega)
  have he1 : p = 1 := theorem_3_2b
    ((helper_limit_iff _ _).mpr tendsto_const_nhds)
    (by simpa only [Function.comp_def,pow_mul,Complex.I_pow_four,one_pow] using h1)
  have he2 : p = -1 := theorem_3_2b
    ((helper_limit_iff _ _).mpr tendsto_const_nhds)
    (by simpa only [Function.comp_def,pow_add,pow_mul,Complex.I_pow_four,one_pow,one_mul,Complex.I_sq] using h2)
  have hc := he1.symm.trans he2
  norm_num at hc
abbrev ImaginaryUnitPowersAreBoundedDivergentWithFiniteRange := @example_3_1d

theorem example_3_1e : definition_3_1 (fun _ : ℕ => (1:ℂ)) 1 ∧
    sequence_bounded (fun _ : ℕ => (1:ℂ)) ∧ (Set.range (fun _ : ℕ => (1:ℂ))).Finite := by
  have h := (helper_limit_iff (fun _ : ℕ => (1:ℂ)) 1).mpr tendsto_const_nhds
  exact ⟨h,theorem_3_2c _ ⟨1,h⟩,by simp⟩
abbrev ConstantSequenceConvergesWithFiniteBoundedRange := @example_3_1e

theorem helper_strict_maximum_counterexample :
    definition_3_1 (fun n : ℕ => if n=0 then (1:ℝ) else 0) 0 ∧
    ¬ dist (if (0:ℕ)=0 then (1:ℝ) else 0) 0 < max 1 (dist (1:ℝ) 0) := by
  constructor
  · intro ε hε
    exact ⟨1,fun n hn => by simp [show n≠0 by omega,hε]⟩
  · norm_num
abbrev InitialMaximumCanAttainThePrintedBound := @helper_strict_maximum_counterexample

theorem examples_3_1 :
    (definition_3_1 (fun n : ℕ => (1:ℂ)/(n+1)) 0 ∧
      sequence_bounded (fun n : ℕ => (1:ℂ)/(n+1)) ∧
      (Set.range (fun n : ℕ => (1:ℂ)/(n+1))).Infinite) ∧
    (¬ sequence_bounded (fun n : ℕ => ((n+1:ℕ):ℂ)^2) ∧
      diverges (fun n : ℕ => ((n+1:ℕ):ℂ)^2) ∧
      (Set.range (fun n : ℕ => ((n+1:ℕ):ℂ)^2)).Infinite) ∧
    (definition_3_1 (fun n : ℕ => (1:ℂ)+(-1:ℂ)^(n+1)/(n+1)) 1 ∧
      sequence_bounded (fun n : ℕ => (1:ℂ)+(-1:ℂ)^(n+1)/(n+1)) ∧
      (Set.range (fun n : ℕ => (1:ℂ)+(-1:ℂ)^(n+1)/(n+1))).Infinite) ∧
    (diverges (fun n : ℕ => Complex.I^n) ∧ sequence_bounded (fun n : ℕ => Complex.I^n) ∧
      (Set.range (fun n : ℕ => Complex.I^n)).Finite) ∧
    (definition_3_1 (fun _ : ℕ => (1:ℂ)) 1 ∧ sequence_bounded (fun _ : ℕ => (1:ℂ)) ∧
      (Set.range (fun _ : ℕ => (1:ℂ))).Finite) :=
  ⟨example_3_1a,example_3_1b,example_3_1c,example_3_1d,example_3_1e⟩
abbrev FiveBasicSequenceExamples := @examples_3_1

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
