import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Metric Complex
open scoped Topology
variable {n : ℕ} {a : Space n} {U K : Set (Space n)} {f : Space n → ℂ}
  {c : MultiIndex n → ℂ} {r : Radius n}

theorem p021_l68 {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {V : Set E} (ho : IsOpen V)
    {g : ℕ → E → H} {h : E → H} {d : ℕ → E → E →L[ℝ] H} {L : E → E →L[ℝ] H}
    (hd : ∀ k, ∀ x ∈ V, HasFDerivAt (g k) (d k x) x)
    (hg : TendstoUniformlyOn g h atTop V) (hL : TendstoUniformlyOn d L atTop V) :
    ∀ x ∈ V, HasFDerivAt h (L x) x :=
  fun _ hx => hasFDerivAt_of_tendstoUniformlyOn ho hL hd (fun _ hy => hg.tendsto_at hy) hx
abbrev UniformLimitOfDerivatives := @p021_l68

def p022_l06 (a : Space n) (U : Set (Space n)) :=
  ∃ D : Fin n → Set ℂ, U = univ.pi D ∧
    ∀ i, D i = univ ∨ ∃ r : ℝ, 0 < r ∧ D i = ball (a i) r
abbrev ExtendedPolydisc := @p022_l06

lemma ordinary (a : Space n) (r : Radius n) : p022_l06 a (definition_1_1_1 a r) := by
  refine ⟨fun i => ball (a i) (r.val i), ?_, fun i => Or.inr ⟨_,r.property i,rfl⟩⟩
  ext; simp [definition_1_1_1]

private lemma enclose (hU : p022_l06 a U) (hK : K ⊆ U) (hk : IsCompact K) :
    ∃ r : Radius n, K ⊆ definition_1_1_1 a r ∧ closure (definition_1_1_1 a r) ⊆ U := by
  obtain ⟨D,rfl,hD⟩ := hU
  have ha : a ∈ univ.pi D := by
    intro i _
    rcases hD i with e|⟨s,hs,e⟩
    · simp [e]
    · rw [e]; exact mem_ball_self hs
  have H (i : Fin n) : ∃ b : ℝ, 0 < b ∧ (∀ z ∈ K, dist (z i) (a i) < b) ∧
      closedBall (a i) b ⊆ D i := by
    obtain ⟨z,hz,hm⟩ := (hk.insert a).exists_isMaxOn (insert_nonempty a K)
      ((continuous_apply i).dist continuous_const).continuousOn
        (f := fun z : Space n => dist (z i) (a i))
    have he : z i ∈ D i := (insert_subset ha hK hz) i (mem_univ _)
    obtain ⟨b,hb,hs⟩ : ∃ b : ℝ, dist (z i) (a i) < b ∧ closedBall (a i) b ⊆ D i := by
      rcases hD i with e|⟨s,_,e⟩
      · exact ⟨_,lt_add_one _,by simp [e]⟩
      rw [e] at he ⊢
      obtain ⟨b,hb,hb'⟩ := exists_between (mem_ball.mp he)
      exact ⟨b,hb,closedBall_subset_ball hb'⟩
    exact ⟨b,dist_nonneg.trans_lt hb,fun _ h => (hm (mem_insert_of_mem a h)).trans_lt hb,hs⟩
  choose b hb h h' using H
  refine ⟨⟨b,hb⟩,fun z hz i => h i z hz,?_⟩
  rw [closed_box]
  exact fun _ hz i _ => h' i (hz i)

private lemma corner (a : Space n) (r : Radius n) :
    ∃ w ∈ closure (definition_1_1_1 a r), ∀ z ∈ closure (definition_1_1_1 a r),
      ∀ i, ‖(z-a) i‖ ≤ ‖(w-a) i‖ := by
  let w := fun i => a i + (r.val i : ℂ)
  have he (i) : ‖(w-a) i‖ = r.val i := by simp [w,abs_of_pos (r.property i)]
  rw [closed_box]
  exact ⟨w,fun i => mem_closedBall_iff_norm.mpr (he i).le,
    fun _ hz i => (mem_closedBall_iff_norm.mp (hz i)).trans_eq (he i).symm⟩

private lemma bound_term (c : MultiIndex n → ℂ) {z w : Space n}
    (h : ∀ i, ‖(z-a) i‖ ≤ ‖(w-a) i‖) (α : MultiIndex n) :
    ‖p019_l30 c a z α‖ ≤ ‖p019_l30 c a w α‖ := by
  rw [p019_l30,p019_l30,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (dominates _ _ h α) (norm_nonneg _)

theorem exercise_1_2_1 (h : ∀ K ⊆ definition_1_1_1 a r, IsCompact K →
    p020_l03 (fun α z => p019_l30 c a z α) K)
    (i : Fin n) (hK : K ⊆ definition_1_1_1 a r) (hk : IsCompact K) :
    p020_l03 (fun α => p015_l05 i (fun z => p019_l30 c a z α)) K := by
  obtain ⟨b,hb,hs⟩ := enclose (ordinary a r) hK hk
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open (box_open a b) hb
  obtain ⟨w,hw,hm⟩ := corner a b
  have hf := (h _ hs (compact_box a b)).summable hw
  apply HasSumUniformlyOn.summableUniformlyOn
  apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
  apply tendstoUniformlyOn_tsum (hf.div_const δ)
  intro α x hx
  let g := fun y => p019_l30 c a y α
  have hg : Differentiable ℂ g := by unfold g p019_l30 p018_l35; fun_prop
  have hd := of_joint isOpen_univ hg.differentiableOn
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change ‖p015_l05 i g x‖ ≤ ‖g w‖ / δ
  rw [(p015_l36 hd (mem_univ x) i).1]
  have hL : Differentiable ℂ (slice g x i) := hg.comp (update_diff x i)
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    ⟨hL.differentiableOn,hL.continuous.continuousOn⟩ fun t ht => ?_
  apply bound_term c (hm _ (subset_closure (hsub (closedBall_subset_cthickening hx δ ?_)))) α
  refine (dist_pi_le_iff hδ.le).mpr fun j => ?_
  by_cases e : j = i
  · subst j; simpa using mem_closedBall.mp (sphere_subset_closedBall ht)
  · simp [update_of_ne e,hδ.le]
abbrev TermwisePartialMajorant := @exercise_1_2_1

lemma uniform_series (hU : p022_l06 a U) (h : ∀ z ∈ U, p019_l57 c a z (f z))
    (hK : K ⊆ U) (hk : IsCompact K) :
    HasSumUniformlyOn (fun α z => p019_l30 c a z α) f K := by
  obtain ⟨r,hr,hs⟩ := enclose hU hK hk
  obtain ⟨w,hw,hm⟩ := corner a r
  have H : HasSumUniformlyOn (fun α z => p019_l30 c a z α) (fun z => ∑' α, p019_l30 c a z α) K :=
    hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
      (tendstoUniformlyOn_tsum (h w (hs hw)).summable.norm
        (fun α z hz => bound_term c (hm z (subset_closure (hr hz))) α))
  exact H.congr_right (fun z hz => (h z (hK hz)).tsum_eq)

-- The local limit lemma uses the Cauchy derivative integral on coordinate discs,
-- not an assertion about derivatives of one-variable power series.
theorem exercise_1_2_2 (h : ∀ z ∈ definition_1_1_1 a r, p019_l57 c a z (f z)) :
    definition_1_1_2 (definition_1_1_1 a r) f :=
  theorem_1_2_1_converse (c := c) (a := a) (box_open a r)
    fun _ => uniform_series (ordinary a r) h
abbrev ConverseByCauchyLimits := @exercise_1_2_2

theorem exercise_1_2_3 (hU : p022_l06 a U) (hf : definition_1_1_2 U f) :
    ∀ K ⊆ U, IsCompact K →
      HasSumUniformlyOn (fun α z => p019_l30 (p022_l31 f a) a z α) f K ∧
      p020_l03 (fun α z => p019_l30 (p022_l31 f a) a z α) K := by
  have ho : IsOpen U := by
    obtain ⟨D,rfl,hD⟩ := hU
    exact isOpen_set_pi finite_univ fun i _ => by
      rcases hD i with e|⟨s,_,e⟩
      · rw [e]; exact isOpen_univ
      · rw [e]; exact isOpen_ball
  have H (r : Radius n) (hs : closure (definition_1_1_1 a r) ⊆ U) :=
    theorem_1_2_1 ((p015_l90 ho hf).mono hs)
      (of_joint (box_open a r) ((joint ho hf).mono (subset_closure.trans hs)))
  intro K hK hk
  obtain ⟨r,hr,hs⟩ := enclose hU hK hk
  refine ⟨uniform_series hU ?_ hK hk,(H r hs).2 K hr hk⟩
  intro z hz
  obtain ⟨b,hb,hs'⟩ := enclose hU (singleton_subset_iff.mpr hz) isCompact_singleton
  exact (H b hs').1 z (hb (mem_singleton _))
abbrev ExpansionWithEntireFactors := @exercise_1_2_3

theorem p022_l45 (k : ℕ) (w z : ℂ) (h : w ≠ z) :
    HasDerivAt (fun t => ((w-t)^k)⁻¹) (k / (w-z)^(k+1)) z := by
  have hn := sub_ne_zero.mpr h
  convert! (((hasDerivAt_const z w).sub (hasDerivAt_id' z)).pow k).inv
    (pow_ne_zero _ hn) using 1
  all_goals simp only [Pi.pow_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_def, Pi.sub_def, Pi.inv_def] <;> first | rfl | skip
  cases k with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one,pow_succ]; field_simp; ring
abbrev DifferentiateKernelPower := p022_l45

theorem p023_l110 (z : Space n) :
    Summable (fun α => ‖p018_l35 z α‖) ↔ z ∈ UnitPolydisc n := by
  refine ⟨fun h => p013_l32.mpr fun i => ?_,fun hz => (p020_l05 hz).summable.norm⟩
  have he : Injective (fun k : ℕ => (Pi.single i k : MultiIndex n)) := by
    intro x y e; simpa using congrFun e i
  have eq (k : ℕ) : p018_l35 z (Pi.single i k) = z i ^ k := by
    rw [p018_l35,Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply,hj]
    · simp
  simpa [comp_def,eq,summable_norm_iff,summable_geometric_iff_norm_lt_one] using
    h.comp_injective he
abbrev ExactGeometricRegion := @p023_l110

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
