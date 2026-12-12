import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.PowerSeriesExamples
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem theorem_3_41 (a b : ℕ → ℂ) (p q : ℕ) (hpq : p ≤ q) :
    ∑ i ∈ Finset.Ico p (q+1), a i*b i =
      (∑ i ∈ Finset.Ico p q, (∑ k ∈ Finset.range (i+1), a k)*(b i-b (i+1))) +
      (∑ k ∈ Finset.range (q+1), a k)*b q - (∑ k ∈ Finset.range p, a k)*b p := by
  have h := Finset.sum_Ico_by_parts b a (by omega : p<q+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at h
  have he : (∑ i ∈ Finset.Ico p q, (b (i+1)-b i)*(∑ k ∈ Finset.range (i+1), a k)) =
      -(∑ i ∈ Finset.Ico p q, (∑ k ∈ Finset.range (i+1), a k)*(b i-b (i+1))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he] at h
  have hl : (∑ i ∈ Finset.Ico p (q+1), a i*b i) = ∑ i ∈ Finset.Ico p (q+1), b i*a i := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hl,h]
  ring
abbrev SummationByPartsIdentity := @theorem_3_41

theorem theorem_3_42_tail_bound (a : ℕ → ℂ) (b : ℕ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hA : ∀ n, ‖∑ i ∈ Finset.range n, a i‖ ≤ M)
    (hb : ∀ n, 0 ≤ b n) (hmono : Antitone b) (p q : ℕ) (hpq : p ≤ q) :
    ‖∑ i ∈ Finset.Ico p (q+1), (b i:ℂ)*a i‖ ≤ 2*M*b p := by
  have he : (∑ i ∈ Finset.Ico p (q+1), (b i:ℂ)*a i) =
      b q • (∑ i ∈ Finset.range (q+1), a i) - b p • (∑ i ∈ Finset.range p, a i) -
      ∑ i ∈ Finset.Ico p q, (b (i+1)-b i) • (∑ k ∈ Finset.range (i+1), a k) := by
    simpa only [Nat.add_sub_cancel,Complex.real_smul] using Finset.sum_Ico_by_parts b a (by omega : p<q+1)
  rw [he]
  have hterm (i : ℕ) : ‖(b (i+1)-b i) • (∑ k ∈ Finset.range (i+1), a k)‖ ≤ (b i-b (i+1))*M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hmono (Nat.le_succ i))),neg_sub]
    exact mul_le_mul_of_nonneg_left (hA _) (sub_nonneg.mpr (hmono (Nat.le_succ i)))
  have hsum : ‖∑ i ∈ Finset.Ico p q, (b (i+1)-b i) • (∑ k ∈ Finset.range (i+1), a k)‖ ≤
      (b p-b q)*M := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico p q, (b i-b (i+1))*M := norm_sum_le_of_le _ (fun i hi => hterm i)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        have hh := Finset.sum_Ico_sub b hpq
        have hh' := congrArg Neg.neg hh
        rw [← Finset.sum_neg_distrib] at hh'
        simpa only [neg_sub] using hh'
  calc
    _ ≤ ‖b q • (∑ i ∈ Finset.range (q+1), a i)‖ + ‖b p • (∑ i ∈ Finset.range p, a i)‖ +
      ‖∑ i ∈ Finset.Ico p q, (b (i+1)-b i) • (∑ k ∈ Finset.range (i+1), a k)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ b q*M+b p*M+(b p-b q)*M := by
      apply add_le_add _ hsum
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb q)]
        exact mul_le_mul_of_nonneg_left (hA _) (hb q)
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb p)]
        exact mul_le_mul_of_nonneg_left (hA _) (hb p)
    _ = _ := by ring
abbrev DirichletFiniteBlockEstimate := @theorem_3_42_tail_bound

theorem theorem_3_42 (a : ℕ → ℂ) (b : ℕ → ℝ)
    (hA : sequence_bounded (fun n => ∑ i ∈ Finset.range n, a i))
    (hb : Antitone b) (hb0 : definition_3_1 b 0) :
    definition_3_21_converges (fun n => a n*(b n:ℂ)) := by
  have hbounded := (Chapter02.helper_bounded_iff _).mp hA
  obtain ⟨M,hM⟩ := hbounded.exists_norm_le
  apply (helper_series_cauchy_iff _).mpr
  have h := hb.cauchySeq_series_mul_of_tendsto_zero_of_bounded ((helper_limit_iff _ _).mp hb0)
    (fun n => hM _ ⟨n,rfl⟩)
  simpa only [Complex.real_smul,mul_comm] using h
abbrev DirichletTestForSeries := @theorem_3_42

theorem theorem_3_43 (a : ℕ → ℝ) (hmono : Antitone (fun n => |a n|))
    (heven : ∀ n, 0 ≤ a (2*n)) (hodd : ∀ n, a (2*n+1) ≤ 0) (ha : definition_3_1 a 0) :
    definition_3_21_converges a := by
  have heq (n : ℕ) : (-1:ℝ)^n*|a n| = a n := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn' : n=2*(n/2) := by omega
      rw [hn',pow_mul]
      norm_num [abs_of_nonneg (heven (n/2))]
    · have hn' : n=2*(n/2)+1 := by omega
      rw [hn',pow_succ,pow_mul]
      norm_num [abs_of_nonpos (hodd (n/2))]
  have ht : Tendsto (fun n => |a n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ((helper_limit_iff _ _).mp ha).abs
  apply (helper_series_cauchy_iff _).mpr
  simpa only [heq] using hmono.cauchySeq_alternating_series_of_tendsto_zero ht
abbrev AlternatingSeriesTest := @theorem_3_43

theorem theorem_3_44 (c : ℕ → ℝ) (hc : Antitone c) (hc0 : definition_3_1 c 0)
    (_hR : theorem_3_39_radius (fun n => (c n:ℂ)) = 1) (z : ℂ) (hz : ‖z‖=1) (hz1 : z ≠ 1) :
    definition_3_21_converges (definition_3_38 (fun n => (c n:ℂ)) z) := by
  have hb : sequence_bounded (fun n => ∑ i ∈ Finset.range n, z^i) := by
    apply (Chapter02.helper_bounded_iff _).mpr
    exact (isBounded_iff_forall_norm_le.mpr ⟨2/‖z-1‖,fun x hx => by
      obtain ⟨n,rfl⟩ := hx
      exact helper_unit_circle_geometric_bound z hz hz1 n⟩)
  change definition_3_21_converges (fun n => (c n:ℂ)*z^n)
  simpa only [mul_comm] using theorem_3_42 (fun n => z^n) c hb hc hc0
abbrev MonotonePowerCoefficientsConvergeOnPuncturedUnitCircle := @theorem_3_44

theorem theorem_3_44_geometric_bound (z : ℂ) (hz : ‖z‖=1) (hz1 : z ≠ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range (n+1), z^i‖ ≤ 2/‖1-z‖ := by
  simpa only [norm_sub_rev] using helper_unit_circle_geometric_bound z hz hz1 (n+1)
abbrev UnitCircleGeometricBoundInSourceForm := @theorem_3_44_geometric_bound

def absolute_convergence {E : Type*} [NormedAddCommGroup E] (a : ℕ → E) : Prop :=
  definition_3_21_converges (fun n => ‖a n‖)
abbrev AbsoluteConvergenceOfSeries := @absolute_convergence

theorem theorem_3_45 {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (a : ℕ → E)
    (ha : absolute_convergence a) : definition_3_21_converges a := by
  have h := (helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mp ha
  obtain ⟨s,hs⟩ := h.of_norm
  exact ⟨s,(helper_series_limit_iff _ _).mpr hs.tendsto_sum_nat⟩
abbrev AbsoluteConvergenceImpliesConvergence := @theorem_3_45

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
