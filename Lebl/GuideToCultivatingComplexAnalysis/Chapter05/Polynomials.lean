import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Hurwitz

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {n : ℕ} {a b : ℕ → ℂ} {r : ℝ}

def monicFamily (n : ℕ) (a : ℕ → ℂ) (z : ℂ) := z^n + ∑ k ∈ Finset.range n, a k*z^k

lemma familyHolomorphic (n : ℕ) (a : ℕ → ℂ) : Holomorphic (monicFamily n a) univ := by
  intro z _
  unfold monicFamily
  fun_prop

lemma powerMass (n : ℕ) (h : 0 < r) : count (fun z => z^n) (ball 0 r) = n := by
  rcases n.eq_zero_or_pos with rfl|j
  · simpa using countNone (V := ball 0 r) (f := fun _ => 1)
      (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero)
  exact originPower h j

theorem example_5_4_4 (k : 0 < n) :
    let P := fun z : ℂ => z^n+1
    (∀ r : ℝ, 0 < r → r < 1 → count P (ball 0 r) = 0) ∧
    (∀ r : ℝ, 1 < r → count P (ball 0 r) = n) ∧
    ∀ z, P z = 0 → ‖z‖ = 1 := by
  intro P
  have d : Holomorphic P univ := fun _ _ => (differentiableAt_fun_id.pow n).add_const _
  refine ⟨fun r h l => ?_,fun r l => ?_,fun z e => ?_⟩
  · have E := strictDisc (p := 0) isOpen_univ h (subset_univ _) (f := fun _ => 1)
      (fun _ _ => differentiableAt_const _) d (by
        intro z hz
        have q : ‖z‖ = r := by simpa [mem_sphere] using hz
        simpa [P,norm_pow,q] using pow_lt_one₀ h.le l k.ne')
    exact E.symm.trans (countNone (fun _ _ => analyticAt_const) (fun _ _ => one_ne_zero))
  · have h := zero_lt_one.trans l
    refine Eq.trans ?_ (powerMass n h)
    symm
    apply strictDisc (p := 0) isOpen_univ h (subset_univ _) (fun _ _ => differentiableAt_fun_id.pow n) d
    intro z hz
    have q : ‖z‖ = r := by simpa [mem_sphere] using hz
    simpa [P,norm_pow,q] using one_lt_pow₀ l k.ne'
  have E : ‖z‖^n = 1 := by
    rw [← norm_pow,show z^n = -1 from eq_neg_of_add_eq_zero_left e,norm_neg,norm_one]
  rcases lt_trichotomy ‖z‖ 1 with l|l|l
  · exact ((pow_lt_one₀ (norm_nonneg _) l k.ne').ne E).elim
  · exact l
  exact ((one_lt_pow₀ l k.ne').ne E.symm).elim
abbrev UnitCircleRoots := @example_5_4_4

theorem exercise_5_4_9 (b : ∀ z ∈ sphere (0:ℂ) 1, monicFamily n a z ≠ 0) :
    ∃ ε > (0:ℝ), ∀ c : ℕ → ℂ, (∀ k < n, ‖c k-a k‖ < ε) →
      count (monicFamily n c) (ball 0 1) = count (monicFamily n a) (ball 0 1) := by
  obtain ⟨δ,h,m⟩ := lowerNorm (isCompact_sphere _ _)
    ((proposition_2_1_3 (familyHolomorphic n a)).mono (subset_univ _)) b
  let ε := δ/((n:ℝ)+1)
  have p : 0 < ε := by unfold ε; positivity
  refine ⟨ε,p,fun c j => ?_⟩
  symm
  apply strictDisc isOpen_univ one_pos (subset_univ _) (familyHolomorphic _ _) (familyHolomorphic _ _)
  intro z hz
  have Z : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  rw [monicFamily,monicFamily,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine lt_of_lt_of_le ?_ (m z hz)
  refine lt_of_le_of_lt (norm_sum_le _ _) (lt_of_le_of_lt
    (Finset.sum_le_sum (g := fun _ => ε) ?_) ?_)
  · intro i hi
    rw [← sub_mul,norm_mul,norm_pow,Z,one_pow,mul_one,norm_sub_rev]
    exact (j i (Finset.mem_range.mp hi)).le
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have H : ((n:ℝ)+1)*ε = δ := mul_div_cancel₀ _ (by positivity)
  linarith
abbrev CoefficientPerturbation := @exercise_5_4_9

theorem exercise_5_4_10 (h : max 1 (∑ k ∈ Finset.range n, ‖a k‖) < r) :
    count (monicFamily n a) (ball 0 r) = n ∧ ∀ z, r ≤ ‖z‖ → monicFamily n a z ≠ 0 := by
  obtain ⟨u,v⟩ := max_lt_iff.mp h
  have p := zero_lt_one.trans u
  have B (z : ℂ) (hz : r ≤ ‖z‖) : ‖z^n - monicFamily n a z‖ < ‖z^n‖ := by
    have t := u.trans_le hz
    rw [monicFamily,sub_add_cancel_left,norm_neg,norm_pow]
    rcases n.eq_zero_or_pos with e|e
    · simp [e]
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖a k*z^k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖a k‖*‖z‖^(n-1) := Finset.sum_le_sum fun i hi => by
        rw [norm_mul,norm_pow]
        have j := Finset.mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.le (by omega)) (norm_nonneg _)
      _ < ‖z‖^n := by
        rw [← Finset.sum_mul]
        have L := mul_lt_mul_of_pos_right (v.trans_le hz) (pow_pos (zero_lt_one.trans t) (n-1))
        rwa [← pow_succ' ‖z‖ (n-1),Nat.sub_add_cancel e] at L
  refine ⟨?_,fun z hz e => by simpa [e] using B z hz⟩
  refine Eq.trans ?_ (powerMass n p)
  symm
  exact strictDisc isOpen_univ p (subset_univ _) (fun _ _ => differentiableAt_fun_id.pow n)
    (familyHolomorphic n a) fun z hz => B z (by simpa [mem_sphere] using (mem_sphere.mp hz).ge)
abbrev MonicRootBound := @exercise_5_4_10

theorem exercise_5_4_18 (a : ℕ → ℝ → ℂ) (c : ∀ k < n, ContinuousOn (a k) (Icc 0 1))
    (b : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ sphere (0:ℂ) 1, monicFamily n (fun k => a k t) z ≠ 0) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      count (monicFamily n (fun k => a k x)) (ball 0 1) =
        count (monicFamily n (fun k => a k y)) (ball 0 1) := by
  let C := fun t => count (monicFamily n (fun k => a k t)) (ball 0 1)
  have H : ContinuousOn C (Icc 0 1) := by
    intro t ht
    obtain ⟨ε,h,j⟩ := exercise_5_4_9 (b t ht)
    have E : ∀ᶠ x in 𝓝[Icc 0 1] t, ∀ k ∈ (↑(Finset.range n) : Set ℕ), ‖a k x-a k t‖ < ε := by
      apply (eventually_all_finite (Finset.range n).finite_toSet).mpr
      intro k hk
      simpa [mem_ball,dist_eq_norm] using
        (c k (Finset.mem_range.mp hk) t ht).eventually (ball_mem_nhds (a k t) h)
    exact tendsto_const_nhds.congr' (E.mono fun x hx =>
      (j (fun k => a k x) fun k hk => hx k (Finset.mem_range.mpr hk)).symm)
  exact fun _ hx _ hy => isPreconnected_Icc.constant H hx hy
abbrev ConstantCountAlongPath := @exercise_5_4_18

theorem exercise_5_4_8 :
    let P := fun z : ℂ => z^7-4*z^3-11
    count P (Ann 0 1 (↑(2:ℝ))) = 7 := by
  classical
  intro P
  have D : Holomorphic P univ := by intro z _; unfold P; fun_prop
  have n (z : ℂ) (hz : ‖z‖ ≤ 1) : P z ≠ 0 := by
    intro e
    have L := norm_sub_le (z^7) (4*z^3)
    rw [show z^7-4*z^3 = 11 from sub_eq_zero.mp e,norm_mul,norm_pow,norm_pow] at L
    norm_num at L
    linarith [pow_le_one₀ (norm_nonneg _) hz (n := 7),pow_le_one₀ (norm_nonneg _) hz (n := 3)]
  have B (z) (hz : z ∈ sphere (0:ℂ) 2) : ‖z^7-P z‖ < ‖z^7‖ := by
    rw [show z^7-P z = 4*z^3+11 by unfold P; ring]
    have H : ‖z‖ = 2 := by simpa [mem_sphere] using hz
    exact (norm_add_le _ _).trans_lt (by norm_num [norm_mul,norm_pow,H])
  have C := strictDisc isOpen_univ (by norm_num : (0:ℝ) < 2) (subset_univ _)
    (fun _ _ => differentiableAt_fun_id.pow 7) D B
  have E : Ann (0:ℂ) 1 (↑(2:ℝ)) \ Good P = ball 0 2 \ Good P := by
    ext z
    simp only [Set.mem_sdiff,Ann,definition_4_4_1,mem_setOf_eq,mem_ball,dist_zero_right,
      sub_zero,WithTop.coe_lt_coe]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨lt_of_not_ge fun j =>
      h.2 ⟨analytic isOpen_univ D _ trivial,n z j⟩,h.1⟩,h.2⟩⟩
  have J : support P (Ann 0 1 (↑(2:ℝ))) = support P (ball 0 2) := by unfold support; rw [E]
  unfold count at C ⊢
  rw [J,← C]
  simpa using! originPower (by norm_num : (0:ℝ) < 2) (by norm_num : 0 < 7)
abbrev SepticAnnularCount := exercise_5_4_8

theorem exercise_5_4_15_b :
    let F := fun n : ℕ => fun z : ℂ => z^(n+1)
    (∀ n, Holomorphic (F n) (ball 0 1) ∧ F n '' ball 0 1 = ball 0 1) ∧
    CompactLimit F 0 (ball 0 1) ∧
    ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n => count (F n) (ball 0 r)) atTop atTop := by
  intro F
  refine ⟨fun n => ⟨fun _ _ => differentiableAt_fun_id.pow _,?_⟩,?_,?_⟩
  · ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mem_ball_zero_iff,show F n z = z^(n+1) from rfl,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (Nat.succ_ne_zero _)
    intro hw
    obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq w (Nat.succ_pos n)
    refine ⟨z,mem_ball_zero_iff.mpr (lt_of_not_ge fun l => ?_),e⟩
    exact (mem_ball_zero_iff.mp hw).not_ge (by rw [← e,norm_pow]; exact one_le_pow₀ l)
  · intro K m h
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl|v
    · simp
    obtain ⟨z,hz,a⟩ := h.exists_isMaxOn v continuous_norm.continuousOn
    have L := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z)
      (mem_ball_zero_iff.mp (m hz))).comp (tendsto_add_atTop_nat 1)
    filter_upwards [L.eventually (gt_mem_nhds hε)] with i hi
    intro x hx
    simp only [F,Pi.zero_apply,dist_zero_left,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (a hx) _).trans_lt hi
  intro r h _
  simpa only [F,originPower h (Nat.succ_pos _),Function.comp_def] using!
    (tendsto_natCast_atTop_atTop (R := ℤ)).comp (tendsto_add_atTop_nat 1)
abbrev SurjectivePowersConvergeToZero := exercise_5_4_15_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
