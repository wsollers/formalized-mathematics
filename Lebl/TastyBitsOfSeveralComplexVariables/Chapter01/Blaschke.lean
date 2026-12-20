import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Automorphisms
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Function Metric Complex Set Filter
open scoped Topology ComplexConjugate
local notation "D" => ball (0 : ℂ) 1

private lemma remove_zero {a : ℂ} (ha : a ∈ D) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g D) (hb : ∀ z ∈ D, ‖g z‖ ≤ 1) (hz : g a = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G D ∧ ∀ z ∈ D,
      g z = ((z-a)/(1-conj a*z)) * G z ∧ ‖g z‖ ≤ ‖G z‖ ∧ ‖G z‖ ≤ 1 := by
  let T := p039_l44 a
  have e (z) (h : z ∈ D) := disc_shift (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp h)
  have hm : MapsTo T D D := fun _ h => mem_ball_zero_iff.mpr (e _ h).2.1
  have hd : DifferentiableOn ℂ T D :=
    DifferentiableOn.div (by fun_prop) (by fun_prop) (fun _ h => (e _ h).1)
  let H := g ∘ T
  have hH : DifferentiableOn ℂ H D := hg.comp hd hm
  have h₀ : H 0 = 0 := by simp [H,T,p039_l44,hz]
  have h' : DifferentiableOn ℂ (dslope H 0) D :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hH
  refine ⟨fun z => -dslope H 0 (T z),(h'.comp hd hm).neg,fun z h => ?_⟩
  have eq : T z * dslope H 0 (T z) = g z := by
    have r := sub_smul_dslope H 0 (T z)
    rw [h₀,sub_zero,sub_zero,smul_eq_mul] at r
    simpa [H,T,(e z h).2.2] using r
  refine ⟨?_,?_,?_⟩
  · rw [← eq]
    simp only [T,p039_l44]; ring
  · rw [← eq,norm_mul,norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (e z h).2.1.le
  · rw [norm_neg]
    have hb' : MapsTo H D (closedBall (H 0) 1) := by
      rw [h₀]
      exact fun _ hx => mem_closedBall_zero_iff.mpr (hb _ (hm hx))
    simpa using norm_dslope_le_div_of_mapsTo_ball hH hb' (hm h)

-- At a nonzero value f(c), dividing by any remaining zero costs at most
-- a common factor q < 1, since f⁻¹(0) is compact. No enumeration of
-- multiplicities or boundary regularity of f is necessary.
theorem exercise_1_4_6 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hp : properOn D D f) :
    ∃ (θ : ℝ) (A : List ℂ), A ≠ [] ∧ (∀ a ∈ A, a ∈ D) ∧
      ∀ z ∈ D, f z = exp ((θ:ℂ)*I) * (A.map fun a => (z-a)/(1-conj a*z)).prod := by
  have high (b : ℝ) (hb : b < 1) : ∃ x ∈ D, b < ‖f x‖ := by
    by_contra! h
    have hk := hp.2.2 _ (closedBall_subset_ball hb) (isCompact_closedBall 0 b)
    have eq : D ∩ f ⁻¹' closedBall 0 b = D :=
      inter_eq_self_of_subset_left fun _ hx => mem_closedBall_zero_iff.mpr (h _ hx)
    rw [eq] at hk
    have hh := hk.isClosed.closure_eq
    rw [closure_ball _ one_ne_zero] at hh
    have := hh ▸ (show (1:ℂ) ∈ closedBall 0 1 by simp [mem_closedBall])
    simp [mem_ball] at this
  obtain ⟨c,hc,hfc⟩ := high 0 one_pos
  let K := D ∩ f ⁻¹' {0}
  have hk : IsCompact K := hp.2.2 _ (singleton_subset_iff.mpr (mem_ball_self one_pos))
    isCompact_singleton
  obtain ⟨q,hq,hq',hbound⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ a ∈ K, ‖p039_l44 a c‖ ≤ q := by
    rcases K.eq_empty_or_nonempty with e|h
    · exact ⟨0,le_rfl,one_pos,by simp [e]⟩
    have ht : ContinuousOn (fun a => ‖p039_l44 a c‖) K := by
      apply ContinuousOn.norm
      exact ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun _ ha => (disc_shift (mem_ball_zero_iff.mp ha.1) (mem_ball_zero_iff.mp hc)).1)
    obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn h ht
    exact ⟨_,norm_nonneg _,(disc_shift (mem_ball_zero_iff.mp ha.1)
      (mem_ball_zero_iff.mp hc)).2.1,fun _ hx => hm hx⟩
  have factor (k : ℕ) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g D)
      (hb : ∀ z ∈ D, ‖f z‖ ≤ ‖g z‖ ∧ ‖g z‖ ≤ 1) (ht : q^k < ‖g c‖) :
      ∃ (θ : ℝ) (A : List ℂ), (∀ a ∈ A, a ∈ D) ∧
        ∀ z ∈ D, g z = exp ((θ:ℂ)*I) * (A.map fun a => (z-a)/(1-conj a*z)).prod := by
    induction k generalizing g with
    | zero => rw [pow_zero] at ht; exact False.elim (ht.not_ge (hb c hc).2)
    | succ k ih =>
      by_cases h : ∃ a ∈ D, g a = 0
      · obtain ⟨a,ha,hz⟩ := h
        have hK : a ∈ K := ⟨ha,norm_eq_zero.mp (by
          simpa [hz] using (hb a ha).1)⟩
        obtain ⟨G,hG,e⟩ := remove_zero ha hg (fun x hx => (hb x hx).2) hz
        have ht' : q^k < ‖G c‖ := by
          by_contra! hh
          apply ht.not_ge
          rw [(e c hc).1,norm_mul,pow_succ']
          exact mul_le_mul (by simpa [p039_l44,norm_div,norm_sub_rev a c] using hbound a hK)
            hh (norm_nonneg _) hq
        obtain ⟨θ,A,hA,hA'⟩ := ih G hG (fun z h => ⟨(hb z h).1.trans (e z h).2.1,
          (e z h).2.2⟩) ht'
        refine ⟨θ,a::A,by simpa using And.intro ha hA,fun z h => ?_⟩
        rw [(e z h).1,hA' z h,List.map_cons,List.prod_cons]; ring
      push Not at h
      have hc' : (0 : ℂ) ∈ D := mem_ball_self one_pos
      have const : ∀ z ∈ D, g z = g 0 := by
        obtain ⟨a,ha,hmin⟩ : ∃ a ∈ D, IsMinOn (norm ∘ g) D a := by
          by_cases b : ∀ z ∈ D, ‖g z‖ = 1
          · exact ⟨0,hc',fun z hz => (b _ hc').trans_le (b _ hz).symm.le⟩
          push Not at b
          obtain ⟨p,hp',hne⟩ := b
          let B := D ∩ f ⁻¹' closedBall 0 ‖g p‖
          have hB : IsCompact B := hp.2.2 _ (closedBall_subset_ball
            (lt_of_le_of_ne (hb _ hp').2 hne)) (isCompact_closedBall _ _)
          have hm : p ∈ B := ⟨hp',mem_closedBall_zero_iff.mpr (hb _ hp').1⟩
          obtain ⟨a,ha,hl⟩ := hB.exists_isMinOn ⟨p,hm⟩
            (hg.continuousOn.norm.mono inter_subset_left)
          refine ⟨a,ha.1,fun z hz => ?_⟩
          by_cases e : ‖f z‖ ≤ ‖g p‖
          · exact hl ⟨hz,mem_closedBall_zero_iff.mpr e⟩
          exact (hl hm).trans ((le_of_not_ge e).trans (hb z hz).1)
        have hm : IsMaxOn (norm ∘ g⁻¹) D a := by
          intro z hz; simp only [comp_apply,Pi.inv_apply,norm_inv]
          exact inv_anti₀ (norm_pos_iff.mpr (h a ha)) (hmin hz)
        have e := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball _ _).isPreconnected isOpen_ball (hg.inv h) ha hm
        intro z hz; simpa using (e hz).trans (e hc').symm
      have hc₁ : ‖g 0‖ = 1 := by
        refine (hb _ hc').2.eq_or_lt.resolve_right fun h' => ?_
        obtain ⟨z,hz,hh⟩ := high _ h'
        exact hh.not_ge ((hb z hz).1.trans_eq (congrArg norm (const z hz)))
      exact ⟨arg (g 0),[],by simp,fun z hz => by
        simpa [hc₁] using (const z hz).trans (norm_mul_exp_arg_mul_I (g 0)).symm⟩
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually
    (gt_mem_nhds hfc)).exists
  obtain ⟨θ,A,hA,e⟩ := factor k f hf
    (fun _ hx => ⟨le_rfl,(mem_ball_zero_iff.mp (hp.2.1 hx)).le⟩) hk
  refine ⟨θ,A,?_,hA,e⟩
  intro h; subst A
  have lt := mem_ball_zero_iff.mp (hp.2.1 hc)
  rw [e c hc] at lt; simp [norm_exp] at lt
abbrev FiniteBlaschkeProduct := @exercise_1_4_6

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
