import Abbott.UnderstandingAnalysis.Chapter02.IteratedLimits

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem SquaredRatioRowLimit (m : ℕ+) :
    Tendsto (fun n : ℕ+ => (m:ℝ)*(n:ℝ)/((m:ℝ)^2+(n:ℝ)^2)) atTop (𝓝 0) := by
  have he : (fun n : ℕ+ => (m:ℝ)*(n:ℝ)/((m:ℝ)^2+(n:ℝ)^2)) =
      (fun n : ℕ+ => ((m:ℝ)*(1/(n:ℝ)))/(((m:ℝ)*(1/(n:ℝ)))^2+1)) := by
    funext n
    field_simp
  rw [he]
  have h := PositiveReciprocalTendstoZero.const_mul (m:ℝ)
  convert h.div ((h.pow 2).add_const 1) (by norm_num) using 1 <;> norm_num <;> rfl

theorem SquaredRatioNoJointLimit : ¬ ∃ L, DoubleLimit
    (fun m n : ℕ+ => (m:ℝ)*(n:ℝ)/((m:ℝ)^2+(n:ℝ)^2)) L := by
  rintro ⟨L,hL⟩
  obtain ⟨N,hN⟩ := (definition_P068L028 _ _).1 hL (1/100) (by norm_num)
  have h1 := hN N le_rfl N le_rfl
  have h2 := hN N le_rfl (2*N) (by change (N:ℕ) ≤ 2*(N:ℕ); omega)
  have hp : (N:ℝ)≠0 := by positivity
  have e1 : (N:ℝ)*(N:ℝ)/((N:ℝ)^2+(N:ℝ)^2)=1/2 := by field_simp; ring
  have e2 : (N:ℝ)*(2*(N:ℝ))/((N:ℝ)^2+(2*(N:ℝ))^2)=2/5 := by field_simp; ring
  rw [e1] at h1
  norm_num only [PNat.mul_coe,PNat.val_ofNat,Nat.cast_mul,Nat.cast_ofNat] at h2
  rw [e2] at h2
  have hh1 := abs_lt.mp h1
  have hh2 := abs_lt.mp h2
  linarith

theorem exercise_2_3_13_b_ii :
    (∀ m : ℕ+, Tendsto (fun n : ℕ+ => (m:ℝ)*(n:ℝ)/((m:ℝ)^2+(n:ℝ)^2)) atTop (𝓝 0)) ∧
    (∀ n : ℕ+, Tendsto (fun m : ℕ+ => (m:ℝ)*(n:ℝ)/((m:ℝ)^2+(n:ℝ)^2)) atTop (𝓝 0)) ∧
    Tendsto (fun _ : ℕ+ => (0:ℝ)) atTop (𝓝 0) ∧
    ¬ ∃ L, DoubleLimit (fun m n : ℕ+ => (m:ℝ)*(n:ℝ)/((m:ℝ)^2+(n:ℝ)^2)) L := by
  exact ⟨SquaredRatioRowLimit,fun n => by simpa only [mul_comm,add_comm] using SquaredRatioRowLimit n,
    tendsto_const_nhds,SquaredRatioNoJointLimit⟩
abbrev EqualIteratedLimitsNeedNotGiveJointLimit := exercise_2_3_13_b_ii

noncomputable def OscillatingDoubleArray (m n : ℕ+) : ℝ :=
  AlternatingSigns n/(m:ℝ)+AlternatingSigns m/(n:ℝ)

theorem OscillatingArrayJointZero : DoubleLimit OscillatingDoubleArray 0 := by
  rw [definition_P068L028]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 PositiveReciprocalTendstoZero (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have h1 : 1/(m:ℝ)<ε/2 := by simpa using hN m hm
  have h2 : 1/(n:ℝ)<ε/2 := by simpa using hN n hn
  have habs (k : ℕ+) : |AlternatingSigns k|=1 := by simp [AlternatingSigns,abs_pow]
  rw [sub_zero]
  have hh := abs_add_le (AlternatingSigns n/(m:ℝ)) (AlternatingSigns m/(n:ℝ))
  rw [abs_div,abs_div,habs,habs,abs_of_pos (by positivity : (0:ℝ)<m),abs_of_pos (by positivity : (0:ℝ)<n)] at hh
  exact hh.trans_lt (by linarith)

theorem OscillatingArrayRowsDiverge (m : ℕ+) : Divergent (OscillatingDoubleArray m) := by
  rintro ⟨L,hL⟩
  have hzero : Tendsto (fun n : ℕ+ => AlternatingSigns m/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_mul,mul_zero] using PositiveReciprocalTendstoZero.const_mul (AlternatingSigns m)
  have hdiff : Tendsto (fun n : ℕ+ => AlternatingSigns n/(m:ℝ)) atTop (𝓝 L) := by
    simpa only [OscillatingDoubleArray,add_sub_cancel_right,sub_zero] using hL.sub hzero
  have hprod := hdiff.mul_const (m:ℝ)
  have he : (fun n : ℕ+ => AlternatingSigns n/(m:ℝ)*(m:ℝ)) = AlternatingSigns := by
    funext n
    exact div_mul_cancel₀ _ (by positivity)
  rw [he] at hprod
  exact AlternatingSignsDivergent ⟨_,hprod⟩

theorem exercise_2_3_13_c : DoubleLimit OscillatingDoubleArray 0 ∧
    (∀ m, Divergent (OscillatingDoubleArray m)) ∧
    (∀ n, Divergent (fun m => OscillatingDoubleArray m n)) := by
  exact ⟨OscillatingArrayJointZero,OscillatingArrayRowsDiverge,
    fun n => by
      have he : (fun m => OscillatingDoubleArray m n) = OscillatingDoubleArray n := by
        funext m; unfold OscillatingDoubleArray; ring
      rw [he]
      exact OscillatingArrayRowsDiverge n⟩
abbrev JointLimitCanExistWithNeitherIteratedLimit := exercise_2_3_13_c

end Abbott.UnderstandingAnalysis.Chapter02
