import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Chapter06 Real

theorem approximation_kernel (n : ℕ) (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ c < √n ∧
      RiemannIntegral (fun t => c*(1-t^2)^n) (-1) 1 = 1 ∧
      ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, δ ≤ |t| → |t| ≤ 1 →
        0 ≤ c*(1-t^2)^n ∧ c*(1-t^2)^n ≤ √n*(1-δ^2)^n := by
  let u := fun t : ℝ => (1-t^2)^n
  let r := 1/√(n:ℝ)
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have q : 0 < √(n:ℝ) := by positivity
  have l : r ≤ 1 := (div_le_one q).mpr (by simpa using sqrt_le_sqrt p)
  have j : 0 < r := by unfold r; positivity
  have K : RSIntegrable u id (-1) 1 :=
    theorem_6_8 (by norm_num) (monotone_id.monotoneOn _) (by unfold u; fun_prop)
  have N (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 0 ≤ u t :=
    pow_nonneg (by nlinarith [ht.1,ht.2]) _
  obtain ⟨A,B,E⟩ := theorem_6_12_c K (c := -r) (by linarith) (by linarith)
  obtain ⟨C,D,F⟩ := theorem_6_12_c B (c := r) (by linarith) l
  have M := helper_integral_nonneg A (fun t ht => N t ⟨ht.1,by linarith [ht.2]⟩)
  have L := helper_integral_nonneg D (fun t ht => N t ⟨by linarith [ht.1],ht.2⟩)
  have V : RiemannIntegrable (fun t => 1-n*t^2) (-r) r :=
    theorem_6_8 (by linarith) (monotone_id.monotoneOn _) (by fun_prop)
  have W := theorem_6_12_b V C (by
    intro t ht
    have h : -2 ≤ -(t^2) := by nlinarith [ht.1,ht.2]
    simpa [u,sub_eq_add_neg] using one_add_mul_le_pow h n)
  have J := theorem_6_21 V (F := fun t => t-n*t^3/3) (by fun_prop) (by
    intro t _
    convert! (hasDerivAt_id' t).sub ((((hasDerivAt_id' t).pow 3).const_mul (n:ℝ)).div_const 3) using 1
    ring)
  have S : (n:ℝ)*r^2 = 1 := by
    unfold r; rw [div_pow,sq_sqrt (by positivity)]; field_simp
  change RSIntegral _ id _ _ = _ at J
  have G : r < RSIntegral u id (-1) 1 := by linarith [congrArg (fun z => z*r) S]
  let I := RSIntegral u id (-1) 1
  have P : 0 < I := j.trans G
  have U : 1/I < √n := (div_lt_iff₀ P).mpr (by
    have := (div_lt_iff₀ q).mp G; rwa [mul_comm])
  refine ⟨1/I,by positivity,U,(theorem_6_12_scale K (1/I)).2.trans (one_div_mul_cancel P.ne'),
    fun δ hd t ht ht' => ?_⟩
  have v : 0 ≤ 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
  exact ⟨by positivity,mul_le_mul U.le (pow_le_pow_left₀ v
    (by nlinarith [sq_abs t]) n) (by positivity) q.le⟩
noncomputable abbrev KernelEstimates := @approximation_kernel

theorem theorem_7_26_decay {δ : ℝ} (h : 0 < δ) (p : δ ≤ 1) :
    Tendsto (fun n : ℕ => √(n:ℝ)*(1-δ^2)^n) atTop (𝓝 0) := by
  have q : 0 ≤ 1-δ^2 := by nlinarith
  apply squeeze_zero' _ _ (tendsto_pow_const_mul_const_pow_of_lt_one 1 q (by nlinarith))
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [pow_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]⟩
noncomputable abbrev KernelDecayAwayFromOrigin := @theorem_7_26_decay

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
