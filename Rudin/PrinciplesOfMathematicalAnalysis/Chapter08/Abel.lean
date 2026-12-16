import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.AbelProduct

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Chapter03 Finset

theorem theorem_8_2 {c : ℕ → ℂ} {s : ℂ}
    (h : Tendsto (fun n => ∑ i ∈ range n, c i) atTop (𝓝 s)) :
    Tendsto (fun x : ℝ => ∑' n, c n * (x:ℂ)^n) (𝓝[<] 1) (𝓝 s) :=
  tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt h)
noncomputable abbrev AbelLimit := @theorem_8_2

theorem theorem_8_2_real {c : ℕ → ℝ} {s : ℝ}
    (h : Tendsto (fun n => ∑ i ∈ range n, c i) atTop (𝓝 s)) :
    Tendsto (fun x : ℝ => ∑' n, c n * x^n) (𝓝[<] 1) (𝓝 s) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt h
noncomputable abbrev RealAbelLimit := @theorem_8_2_real

theorem endpoint {c : ℕ → ℂ} {s : ℂ} {R : ℝ} (p : 0 < R)
    (h : Tendsto (fun n => ∑ i ∈ range n, c i * (R:ℂ)^i) atTop (𝓝 s)) :
    Tendsto (fun x : ℝ => ∑' n, c n * (x:ℂ)^n) (𝓝[<] R) (𝓝 s) := by
  have T : Tendsto (fun x : ℝ => x/R) (𝓝[<] R) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa [div_self p.ne'] using
        ((continuousAt_id.div_const R).tendsto (x := R)).mono_left
          (nhdsWithin_le_nhds (s := Iio R))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_lt_one p).mpr ht
  refine ((theorem_8_2 (c := fun n => c n*(R:ℂ)^n) h).comp T).congr fun x => ?_
  simp [Function.comp_def,mul_assoc,← mul_pow,mul_div_cancel₀, p.ne']
noncomputable abbrev AbelAtPositiveEndpoint := @endpoint

theorem abel_product (a b : ℕ → ℂ) (A B C : ℂ)
    (ha : definition_3_21 a A) (hb : definition_3_21 b B)
    (hc : definition_3_21 (definition_3_48 a b) C) : C = A*B :=
  theorem_3_51 a b A B C ha hb hc
noncomputable abbrev AbelProductApplication := @abel_product

theorem theorem_8_3 {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {a : ℕ → ℕ → E} (h : ∀ i, Summable fun j => ‖a i j‖)
    (H : Summable fun i => ∑' j, ‖a i j‖) :
    Summable (Function.uncurry a) ∧
      (∑' i, ∑' j, a i j) = ∑' j, ∑' i, a i j := by
  have S : Summable (Function.uncurry a) := Summable.of_norm
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨h,H⟩)
  exact ⟨S,S.tsum_comm.symm⟩
noncomputable abbrev AbsoluteDoubleSeries := @theorem_8_3
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
