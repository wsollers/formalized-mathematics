import Lebl.BasicAnalysis2.Chapter11.Differentiation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter
open scoped Topology ContDiff

private def cutoff : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
private def localized (n : ℕ) (t : ℝ) := cutoff t * t^n

private theorem smoothLocalized (n : ℕ) : ContDiff ℝ ∞ (localized n) :=
  cutoff.contDiff.mul (contDiff_id.pow n)

private theorem boundLocalized (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv j (localized n) x‖ ≤ C := by
  have h : HasCompactSupport (localized n) :=
    cutoff.hasCompactSupport.mul_right (f' := fun x => x^n)
  obtain ⟨C,b⟩ := (h.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    ((contDiff_infty.mp (smoothLocalized n) j).continuous_iteratedFDeriv')
  exact ⟨C,(norm_nonneg _).trans (b 0),fun x => by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact b x⟩

private def jetPiece (c : ℂ) (r : ℝ) (n : ℕ) (x : ℝ) :=
  (localized n (r*x)/r^n) • c

private theorem pieceDerivative (c : ℂ) (r : ℝ) (n j : ℕ) (x : ℝ) :
    iteratedDeriv j (jetPiece c r n) x =
      (r^j * iteratedDeriv j (localized n) (r*x)/r^n) • c := by
  have u := contDiff_infty.mp (smoothLocalized n) j
  have v : ContDiff ℝ j (fun x => localized n (r*x)/r^n) :=
    (u.comp (contDiff_const.mul contDiff_id)).div_const _
  unfold jetPiece
  rw [iteratedDeriv_smul_const v.contDiffAt,iteratedDeriv_div_const,iteratedDeriv_comp_const_mul u]

private theorem pieceOrigin (c : ℂ) (r : ℝ) (p : 0 < r) (n j : ℕ) :
    iteratedDeriv j (jetPiece c r n) 0 = if j = n then (n.factorial:ℂ)*c else 0 := by
  have e : localized n =ᶠ[𝓝 0] fun t => t^n := by
    filter_upwards [cutoff.eventuallyEq_one] with t ht
    simp [localized,show cutoff t = 1 from ht]
  rw [pieceDerivative,mul_zero,e.iteratedDeriv_eq j,iteratedDeriv_fun_pow_zero]
  by_cases b : j = n
  · subst j
    rw [if_pos rfl,if_pos rfl,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
    simp [Complex.real_smul]
  simp [b]

/- Shrink the nth support until all strictly lower derivatives cost at most
   2⁻ⁿ. At any fixed differentiation order only a finite «prefix» is exempt. -/
theorem p156_l69 (c : ℕ → ℂ) : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
    ∀ n, iteratedDeriv n f 0 / (n.factorial : ℂ) = c n := by
  choose C pos bound using boundLocalized
  let B (n : ℕ) := ∑ j ∈ Finset.range n, C n j
  have nn (n) : 0 ≤ B n := Finset.sum_nonneg (fun _ _ => pos _ _)
  let r (n : ℕ) := 1+2^n*‖c n‖*B n
  have one (n) : 1 ≤ r n := le_add_of_nonneg_right (mul_nonneg (by positivity) (nn n))
  have p (n) : 0 < r n := zero_lt_one.trans_le (one n)
  let u (n : ℕ) := jetPiece (c n) (r n) n
  have h (n) : ContDiff ℝ ∞ (u n) :=
    (((smoothLocalized n).comp (contDiff_const.mul contDiff_id)).div_const _).smul contDiff_const
  let v (j n : ℕ) := if j < n then (1/2:ℝ)^n else r n^j*C n j/r n^n*‖c n‖
  have a (j : ℕ) (_ : (j:ℕ∞) ≤ ⊤) : Summable (v j) := by
    rw [← summable_nat_add_iff (j+1)]
    have s := (summable_nat_add_iff (j+1)).mpr
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact s.congr (fun n => (if_pos (by omega : j < n+(j+1))).symm)
  have b (j n : ℕ) (x : ℝ) (_ : (j:ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ j (u n) x‖ ≤ v j n := by
    have pr := p n
    unfold u
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      pieceDerivative,norm_smul,norm_div,norm_mul,norm_pow,norm_pow,Real.norm_eq_abs,abs_of_pos pr]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bound n j _) (by positivity)) (by positivity))
      (norm_nonneg (c n))).trans ?_
    unfold v
    split_ifs with e
    · have low : C n j ≤ B n :=
        Finset.single_le_sum (f := C n) (fun i _ => pos n i) (Finset.mem_range.mpr e)
      have k : 2^n*‖c n‖*C n j ≤ r n :=
        (mul_le_mul_of_nonneg_left low (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
      rw [div_mul_eq_mul_div,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      calc
        _ = r n^j * (2^n*‖c n‖*C n j) := by ring
        _ ≤ r n^j * r n := mul_le_mul_of_nonneg_left k (by positivity)
        _ ≤ r n^n := by rw [← pow_succ]; exact pow_le_pow_right₀ (one n) e
    exact le_rfl
  refine ⟨fun x => ∑' n, u n x,contDiff_tsum (N := ⊤) h a b,fun j => ?_⟩
  have q (n) : iteratedDeriv j (u n) 0 = if j = n then (n.factorial:ℂ)*c n else 0 :=
    pieceOrigin _ _ (p n) _ _
  have z (n) (e : n ≠ j) : iteratedFDeriv ℝ j (u n) 0 = 0 := by
    rw [← norm_eq_zero,norm_iteratedFDeriv_eq_norm_iteratedDeriv,q,if_neg (Ne.symm e),norm_zero]
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_tsum_apply (N := ⊤) h a b le_top,
    tsum_eq_single j z,← iteratedDeriv_eq_iteratedFDeriv,q,if_pos rfl,mul_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero j)]
abbrev PrescribeSmoothTaylorData := p156_l69 -- 156:68-157:5 Independently scaled smooth cutoffs realize arbitrary complex Taylor data on the real axis.

theorem p156_l65 : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
    Radius (fun n => iteratedDeriv n f 0 / (n.factorial:ℂ)) = 0 := by
  obtain ⟨f,h,e⟩ := p156_l69 (fun n => (n:ℂ)^n)
  exact ⟨f,h,p157_l03 e⟩
abbrev SmoothZeroRadius := p156_l65 -- 156:65-157:5 Smoothness does not force a positive Taylor radius.

end Lebl.BasicAnalysis2.Chapter11
