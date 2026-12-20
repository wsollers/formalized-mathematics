import Trench.IntroductionToRealAnalysis.Chapter07.Regions
import Lebl.BasicAnalysis2.Chapter10.Iteration
import Lebl.BasicAnalysis2.Chapter10.Intervals
import Lebl.BasicAnalysis1.Chapter05.Continuity

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Filter
open scoped Classical NNReal Matrix
variable {ι : Type} [Fintype ι] {s : Set (X ι)} {a b : X ι} {f : X ι → ℝ}

lemma decompose (c : IsCompact s) (h : IntegrableOn f s) (P : Grid ι) :
    (∫ x in s, f x) = ∑ d, ∫ x in Block s P d, f x := by
  have m (d) := (blockClosed c.isClosed P d).measurableSet
  have e : s.indicator f =ᵐ[volume] fun x => ∑ d, (Block s P d).indicator f x := by
    filter_upwards [walls P] with x w
    by_cases z : x ∈ s
    · rw [indicator_of_mem z,Finset.sum_eq_single (code P x),indicator_of_mem (show x ∈ Block s P (code P x) from inCell P z)]
      · intro d _ ne
        apply indicator_of_notMem
        intro u
        apply ne
        funext j
        have k := u.2 j
        have l := w j
        cases e : d j <;> simp [code,left,half,e] at k ⊢ <;> grind
      simp
    rw [indicator_of_notMem z,Finset.sum_eq_zero]
    intro d _
    exact indicator_of_notMem (fun k => z k.1) _
  rw [← integral_indicator c.measurableSet,integral_congr_ae e,integral_finsetSum]
  · exact Finset.sum_congr rfl fun d _ => integral_indicator (m d)
  exact fun d _ => (h.mono_set (show Block s P d ⊆ s from fun _ u => u.1)).integrable_indicator (m d)

theorem exercise_7_1_28_a (r : Riemann s f) (P : Grid ι) :
    (∀ d, Riemann (Block s P d) f) ∧ RInt s f = ∑ d, RInt (Block s P d) f := by
  have k (d) := exercise_7_1_26 r
    (r.1.of_isClosed_subset (blockClosed r.1.isClosed P d) (fun _ u => u.1)) (fun _ u => u.1)
  refine ⟨k,?_⟩
  simp_rw [bridge r,bridge (k _)]
  exact decompose r.1 (integrable r) P

theorem exercise_7_1_28_b (h : ContinuousOn f (Icc a b)) (P : Grid ι) :
    ∃ t, Tags (Icc a b) P t ∧ sample (Icc a b) P f t = RInt (Icc a b) f := by
  let B := Block (Icc a b) P
  have pick (d : Code P) : ∃ x, (B d).Nonempty →
      x ∈ B d ∧ f x * volume.real (B d) = RInt (B d) f := by
    obtain ⟨u,v,e,_⟩ := p092_l45 a b P d
    change B d = Icc u v at e
    by_cases n : (B d).Nonempty
    · have k : u ≤ v := nonempty_Icc.mp (e ▸ n)
      have l := theorem_7_1_28 k (h.mono (show Icc u v ⊆ Icc a b by
        rw [← e]; exact fun _ hx => hx.1)) (example_10_1_9 isCompact_Icc 1).1 (fun _ _ => zero_le_one)
      obtain ⟨x,hx,o⟩ := l
      refine ⟨x,fun _ => ?_⟩
      rw [e]
      exact ⟨hx,by simpa [(example_10_1_9 (s := Icc u v) isCompact_Icc 1).2] using o.symm⟩
    exact ⟨0,fun p => False.elim (n p)⟩
  choose t ht using pick
  refine ⟨t,fun d z => (ht d z).1,?_⟩
  rw [(exercise_7_1_28_a (theorem_10_1_15 isCompact_Icc h) P).2]
  apply Finset.sum_congr rfl; intro d _
  rcases (B d).eq_empty_or_nonempty with e|e
  · change f _ * volume.real (B d) = RInt (B d) f
    rw [e,bridge (theorem_10_1_15 isCompact_empty (continuousOn_empty _))]
    simp
  exact (ht d e).2

theorem exercise_7_1_29 (h : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ M : ℝ, ∀ (P : Grid ι) δ, 0 ≤ δ → MeshLE (Icc a b) P δ →
      ∀ t, Tags (Icc a b) P t → |sample (Icc a b) P f t - RInt (Icc a b) f| ≤ M*δ := by
  obtain ⟨K,k⟩ := (h.locallyLipschitzOn (convex_Icc a b)).exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨K * volume.real (Icc a b),fun P δ _ m t v => ?_⟩
  obtain ⟨u,w,e⟩ := exercise_7_1_28_b h.continuousOn P
  rw [← e,mul_right_comm,← (p092_l50 (s := Icc a b) isCompact_Icc P).2,Finset.mul_sum]
  unfold sample p448_l16
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro d _
  rcases (Block (Icc a b) P d).eq_empty_or_nonempty with z|z
  · simp [z]
  rw [← sub_mul,abs_mul,abs_of_nonneg measureReal_nonneg,← Real.dist_eq]
  exact mul_le_mul_of_nonneg_right ((k.dist_le_mul _ (v d z).1 _ (w d z).1).trans
    (mul_le_mul_of_nonneg_left (m d _ (v d z) _ (w d z)) (by positivity))) measureReal_nonneg

-- The auxiliary area is an additive bookkeeping weight. Neither the
-- existence nor the value of the tagged limit is assumed in this bound.
lemma direct (c : IsCompact s) (h : IntegrableOn f s) (M : ℝ) (m : 0 ≤ M)
    (l : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * dist x y) :
    Tagged s f (∫ x in s, f x) := by
  intro ε e
  let δ := ε / (M * volume.real s + 1)
  have V : 0 ≤ volume.real s := measureReal_nonneg
  have p : 0 < δ := by unfold δ; positivity
  refine ⟨δ,p,fun P k t v => ?_⟩
  have q : M*δ*volume.real s < ε := by
    have : δ*(M*volume.real s+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  rw [decompose c h P,sample,p448_l16,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt _ q
  rw [← (p092_l50 c P).2,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro d _
  let B := Block s P d
  rcases B.eq_empty_or_nonempty with z|z
  · change |f _ * volume.real B - ∫ x in B, f x| ≤ _ * volume.real B
    simp [z]
  have b : B ⊆ s := fun _ hx => hx.1
  have fin := (measure_mono (μ := volume) b).trans_lt c.measure_lt_top
  have j : IntegrableOn (fun _ => f (t d)) B := integrableOn_const fin.ne
  rw [mul_comm (f (t d)),← smul_eq_mul,← setIntegral_const,← integral_sub j (h.mono_set b),
    ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const fin
  intro x hx
  simpa using (l _ (v d z).1 x (b hx)).trans (mul_le_mul_of_nonneg_left (k d _ (v d z) x hx).le m)

abbrev planeBox (a b c d : ℝ) := Icc (![a,c] : X (Fin 2)) ![b,d]

lemma pairIntegral (a b c d : ℝ) (f g : ℝ → ℝ) :
    (∫ x in planeBox a b c d, f (x 0)*g (x 1)) =
      (∫ u in Icc a b, f u)*(∫ v in Icc c d, g v) := by
  have h := setIntegral_map_equiv (μ := volume) MeasurableEquiv.finTwoArrow
    (fun y : ℝ × ℝ => f y.1*g y.2) (Icc a b ×ˢ Icc c d)
  have k : MeasurableEquiv.finTwoArrow ⁻¹' (Icc a b ×ˢ Icc c d) = planeBox a b c d := by
    ext x
    change (x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d) ↔ _
    simp [planeBox,Pi.le_def,Fin.forall_fin_two]; tauto
  rw [(volume_preserving_finTwoArrow ℝ).map_eq,k,Measure.volume_eq_prod,setIntegral_prod_mul] at h
  exact h.symm

lemma linearBox {a b c d : ℝ} (p : a ≤ b) (q : c ≤ d) (A B : ℝ) :
    Tagged (planeBox a b c d) (fun x => A*x 0+B*x 1)
      ((A*(b^2-a^2)*(d-c)+B*(d^2-c^2)*(b-a))/2) := by
  have h (f : X (Fin 2) → ℝ) (c₁ : Continuous f) : IntegrableOn f (planeBox a b c d) :=
    c₁.continuousOn.integrableOn_compact isCompact_Icc
  have r := direct isCompact_Icc (h (fun x => A*x 0+B*x 1) (by fun_prop)) (|A|+|B|) (by positivity)
    (by
      intro x _ y _
      rw [show A*x 0+B*x 1-(A*y 0+B*y 1) = A*(x 0-y 0)+B*(x 1-y 1) by ring,add_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,← Real.dist_eq,← Real.dist_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 1) (abs_nonneg _)))
  have u := pairIntegral a b c d id (fun _ => 1)
  have v := pairIntegral a b c d (fun _ => 1) id
  simp only [id_eq,mul_one,one_mul,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le p,
    Real.volume_real_Icc_of_le q,integral_Icc_eq_integral_Ioc (x := a),integral_Icc_eq_integral_Ioc (x := c),← intervalIntegral.integral_of_le p,
    ← intervalIntegral.integral_of_le q,integral_id,intervalIntegral.integral_const,smul_eq_mul] at u v
  rw [integral_add (h (fun x => A*x 0) (by fun_prop)) (h (fun x => B*x 1) (by fun_prop)),
    integral_const_mul,integral_const_mul,u,v] at r
  convert! r using 1 <;> ring

theorem example_7_1_1 {a b c d : ℝ} (p : a ≤ b) (q : c ≤ d) :
    Tagged (planeBox a b c d) (fun x => x 0+x 1)
      (((d-c)*(b^2-a^2)+(b-a)*(d^2-c^2))/2) := by
  simpa [mul_comm] using linearBox p q 1 1

theorem example_7_1_2 {a b c d : ℝ} (p : a < b) (q : c < d) :
    let s := planeBox a b c d
    let f := fun x : X (Fin 2) => x 0+x 1
    let I := ((d-c)*(b^2-a^2)+(b-a)*(d^2-c^2))/2
    lower s f = I ∧ upper s f = I :=
  theorem_7_1_8 (by intro i; fin_cases i <;> simp [p,q]) (example_7_1_1 p.le q.le)

theorem exercise_7_1_2_a :
    Tagged (planeBox 0 2 1 3) (fun x => 3*x 0+2*x 1) 28 := by
  convert linearBox (show (0:ℝ) ≤ 2 by norm_num) (show (1:ℝ) ≤ 3 by norm_num) 3 2 using 1
  norm_num

theorem exercise_7_1_2_b :
    Tagged (planeBox 0 1 0 1) (fun x => x 0*x 1) (1/4) := by
  have v : (∫ x in planeBox 0 1 0 1, x 0*x 1) = 1/4 := by
    rw [pairIntegral 0 1 0 1 (fun x => x) (fun y => y),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,integral_id]
    norm_num
  rw [← v]
  apply direct isCompact_Icc (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)) 2
    (by norm_num)
  intro x hx y hy
  have a : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [show 0 ≤ x 0 from hx.1 0],hx.2 0⟩
  have b : |y 1| ≤ 1 := abs_le.mpr ⟨by linarith [show 0 ≤ y 1 from hy.1 1],hy.2 1⟩
  rw [show x 0*x 1-y 0*y 1 = x 0*(x 1-y 1)+y 1*(x 0-y 0) by ring,two_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,← Real.dist_eq,← Real.dist_eq]
  exact add_le_add ((mul_le_of_le_one_left dist_nonneg a).trans (dist_le_pi_dist x y 1))
    ((mul_le_of_le_one_left dist_nonneg b).trans (dist_le_pi_dist x y 0))

theorem exercise_7_1_3 :
    let v := fun x : ℝ => if x = 1 then (1 : ℝ) else 0
    let p := fun i j : Fin 2 => if i = 0 ∧ j = 0 then (0 : ℝ) else 1
    Lebl.BasicAnalysis1.Chapter05.RI v 0 2 ∧
    (∀ i j, p i j ∈ Icc (i.val : ℝ) (i.val+1) ∧ p i j ∈ Icc (j.val : ℝ) (j.val+1)) ∧
    ∀ a b : Fin 2 → ℝ, (∑ i, ∑ j, v (p i j)*v (p i j)) ≠
      (∑ i, v (a i)) * ∑ j, v (b j) := by
  intro v p
  refine ⟨(Lebl.BasicAnalysis1.Chapter05.proposition_5_2_10
    (Lebl.BasicAnalysis1.Chapter05.lemma_5_2_7 (show (0:ℝ) ≤ 2 by norm_num)
      (continuousOn_const (c := (0:ℝ)))) (finite_singleton 1)
    (g := v) (fun x hx => by simp [v,show x ≠ 1 from hx.2])).1,?_⟩
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [p]
  intro a b; simp only [Fin.sum_univ_two,p,v]; norm_num only [Fin.isValue,Fin.zero_eta,Fin.mk_one,one_ne_zero,and_self,if_true,false_and,and_false,if_false]
  split_ifs <;> norm_num at *

abbrev GridIntegralDecomposition := @exercise_7_1_28_a -- 471:68-80
abbrev ExactMeanTags := @exercise_7_1_28_b -- 472:3-6
abbrev FirstOrderMeshError := @exercise_7_1_29 -- 472:7-15
abbrev CoordinateSumLimit := @example_7_1_1 -- 449:29-451:15
abbrev CoordinateSumEnvelopes := @example_7_1_2 -- 453:58-455:6
abbrev DirectAffineSamples := @exercise_7_1_2_a -- 469:18-23
abbrev DirectProductSamples := @exercise_7_1_2_b -- 469:24-27
abbrev NonseparableTagChoices := @exercise_7_1_3 -- 469:28-470:24
end Trench.IntroductionToRealAnalysis.Chapter07
