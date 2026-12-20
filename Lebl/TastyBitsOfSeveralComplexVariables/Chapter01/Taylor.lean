import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Complex Metric
open scoped Topology

variable {n m k : ℕ} {f : Space n → ℂ} {a x z : Space n} {r : Radius n}
  {v : Fin k → Fin n} {M : ℝ}

lemma box_open (a : Space n) (r : Radius n) : IsOpen (definition_1_1_1 a r) := by
  simp only [definition_1_1_1, setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ball.preimage (continuous_apply i)

lemma box_change (hx : x ∈ definition_1_1_1 a r) {i : Fin n} {t : ℂ}
    (ht : t ∈ ball (a i) (r.val i)) : update x i t ∈ definition_1_1_1 a r := by
  intro j; by_cases e : j = i
  · subst j; simpa
  · rw [update_of_ne e]; exact hx j

lemma box_slice (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (hx : x ∈ definition_1_1_1 a r) (i : Fin n) :
    DifferentiableOn ℂ (slice f x i) (ball (a i) (r.val i)) :=
  fun _ ht => (slice_at hf (box_change hx ht)).differentiableWithinAt

private def axes (v : Fin k → Fin n) (α : MultiIndex k) : List (Fin n) :=
  (List.finRange k).flatMap fun i => List.replicate (α i) (v i)

private def mixed (v : Fin k → Fin n) (α : MultiIndex k) (f : Space n → ℂ) :=
  (axes v α).foldr p015_l05 f

private lemma mixed_succ (v : Fin (k+1) → Fin n) (α : MultiIndex (k+1)) (f : Space n → ℂ) :
    mixed v α f = (p015_l05 (v 0))^[α 0] (mixed (v ∘ Fin.succ) (α ∘ Fin.succ) f) := by
  have e (m : ℕ) (g : Space n → ℂ) :
      (List.replicate m (v 0)).foldr p015_l05 g = (p015_l05 (v 0))^[m] g := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, List.foldr_cons, ih, iterate_succ_apply']
  simp [mixed, axes, List.finRange_succ, List.flatMap_map, e, comp_def]

private lemma mixed_holo (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (v : Fin k → Fin n) (α : MultiIndex k) :
    definition_1_1_2 (definition_1_1_1 a r) (mixed v α f) := by
  unfold mixed
  induction axes v α with
  | nil => exact hf
  | cons i l ih => exact partial_holo (box_open a r) ih i

private lemma slice_iterate (f : Space n → ℂ) (x : Space n) (i : Fin n) (d : ℕ) :
    slice ((p015_l05 i)^[d] f) x i = Chapter00.Dz^[d] (slice f x i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    funext t; simp [slice, p015_l05]

lemma one_axis (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (hx : x ∈ definition_1_1_1 a r) (i : Fin n) (d : ℕ) :
    (p015_l05 i)^[d] f x = iteratedDeriv d (slice f x i) (x i) := by
  rw [← Chapter00.p011_l142 isOpen_ball (box_slice hf hx i) d (hx i), ← slice_iterate]
  simp [slice]

private lemma open_cauchy {b : ℂ} {s : ℝ} {h : ℂ → ℂ} (hs : 0 < s)
    (hd : DifferentiableOn ℂ h (ball b s)) (hb : ∀ t ∈ ball b s, ‖h t‖ ≤ M) (d : ℕ) :
    ‖iteratedDeriv d h b‖ ≤ (d.factorial : ℝ) * M / s ^ d := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_tendsto ((tendsto_id'.mpr nhdsWithin_le_nhds :
    Tendsto (fun t : ℝ => t) (𝓝[<] s) (𝓝 s)).pow d |>.const_mul ‖iteratedDeriv d h b‖)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)]
    with t ht ht'
  have hsub : closedBall b t ⊆ ball b s := closedBall_subset_ball ht
  have ht₀ : 0 < t := ht'
  rw [id_eq, ← le_div_iff₀ (by positivity : 0 < t ^ d)]
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d ht₀
    (DiffContOnCl.mk_ball (hd.mono (ball_subset_closedBall.trans hsub)) (hd.continuousOn.mono hsub))
    fun _ hw => hb _ (hsub (sphere_subset_closedBall hw))

private lemma mixed_bound (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (hM : ∀ y ∈ definition_1_1_1 a r, ‖f y‖ ≤ M) (hv : Injective v)
    (hx : x ∈ definition_1_1_1 a r) (he : ∀ i, x (v i) = a (v i)) (α : MultiIndex k) :
    ‖mixed v α f x‖ ≤ (p018_l82 α : ℝ) * M / ∏ i, (r.val (v i)) ^ α i := by
  induction k generalizing x with
  | zero => simpa [mixed, axes, p018_l82] using hM x hx
  | succ k ih =>
    let u := v ∘ Fin.succ
    let β := α ∘ Fin.succ
    have hg := mixed_holo hf u β
    rw [mixed_succ, one_axis hg hx, he 0]
    have bound (t) (ht : t ∈ ball (a (v 0)) (r.val (v 0))) :
        ‖slice (mixed u β f) x (v 0) t‖ ≤
          (p018_l82 β : ℝ) * M / ∏ i, (r.val (u i)) ^ β i := by
      refine ih (hv.comp (Fin.succ_injective _)) (box_change hx ht) ?_ β
      intro i
      have h : u i ≠ v 0 := fun e => Fin.succ_ne_zero i (hv e)
      rw [update_of_ne h]; exact he i.succ
    refine (open_cauchy (r.property _) (box_slice hg hx _) bound (α 0)).trans_eq ?_
    simp only [p018_l82, Fin.prod_univ_succ, Nat.cast_mul, u, β, comp_apply, div_eq_mul_inv,
      mul_inv]
    ring

theorem proposition_1_2_2_estimate (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f) (α : MultiIndex n)
    (hM : ∀ w ∈ p017_l17 a r, ‖f w‖ ≤ M) :
    ‖p018_l62 α f a‖ ≤ (p018_l82 α : ℝ) * M / ∏ i, (r.val i) ^ α i := by
  obtain ⟨w, hw, hm⟩ := exercise_1_1_3 hc hf
  exact mixed_bound hf (fun _ hy => (hm (subset_closure hy)).trans (hM w hw))
    injective_id (fun i => mem_ball_self (r.property i)) (fun _ => rfl) α
abbrev PolydiscCauchyEstimate := @proposition_1_2_2_estimate

def p022_l31 (f : Space n → ℂ) (a : Space n) (α : MultiIndex n) :=
  (p018_l82 α : ℂ)⁻¹ * p018_l62 α f a
abbrev TaylorCoefficient := @p022_l31

private lemma majorant (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (hM : ∀ y ∈ definition_1_1_1 a r, ‖f y‖ ≤ M)
    {b : Space n} (hz : ∀ i, ‖z i - a i‖ / r.val i ≤ ‖b i‖) (α : MultiIndex n) :
    ‖p019_l30 (p022_l31 f a) a z α‖ ≤ M * ‖p018_l35 b α‖ := by
  have h0 : a ∈ definition_1_1_1 a r := fun i => mem_ball_self (r.property i)
  have hm := (norm_nonneg _).trans (hM a h0)
  have hb : ‖p018_l62 α f a‖ ≤ (p018_l82 α : ℝ) * M / ∏ i, r.val i ^ α i :=
    mixed_bound hf hM injective_id h0 (fun _ => rfl) α
  have hp : 0 < (p018_l82 α : ℝ) := by
    unfold p018_l82; exact_mod_cast Finset.prod_pos fun i _ => Nat.factorial_pos _
  rw [p019_l30, p022_l31, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    p018_l40, p018_l40]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity)) (by positivity)).trans ?_
  calc
    _ = M * ∏ i, (‖z i - a i‖ / r.val i) ^ α i := by
      simp only [Pi.sub_apply, div_pow, Finset.prod_div_distrib]
      simp only [div_eq_mul_inv]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun i _ => pow_nonneg (div_nonneg (norm_nonneg _) (r.property i).le) _)
      (fun i _ => pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (r.property i).le) (hz i) _)) hm

private def part (v : Fin k → Fin n) (a z x : Space n) (f : Space n → ℂ) (α : MultiIndex k) :=
  (p018_l82 α : ℂ)⁻¹ * mixed v α f x * ∏ j, (z (v j) - a (v j)) ^ α j

-- Sum the first axis last in the differentiation order. The absolute bound
-- justifies each regrouping, not merely rectangular partial sums.
private lemma expand (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (hz : z ∈ definition_1_1_1 a r) (hx : x ∈ definition_1_1_1 a r)
    (hv : Injective v) (ha : ∀ i, x (v i) = a (v i))
    (ho : ∀ j, j ∉ range v → x j = z j) (hs : Summable (part v a z x f)) :
    ∑' α, part v a z x f α = f z := by
  induction k generalizing x with
  | zero =>
    have e : x = z := funext fun j => ho j (by simp)
    simp [part, p018_l82, mixed, axes, e, tsum_fintype]
  | succ k ih =>
    let u := v ∘ Fin.succ
    let y := update x (v 0) (z (v 0))
    let e : MultiIndex k × ℕ ≃ MultiIndex (k+1) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (k+1) => ℕ))
    have hs' := e.summable_iff.mpr hs
    have hsum (β : MultiIndex k) :
        ∑' j, part v a z x f (e (β,j)) = part u a z y f β := by
      have hg := mixed_holo hf u β
      have ht := (Complex.hasSum_taylorSeries_on_ball (box_slice hg hx (v 0)) (hz (v 0))).mul_right
        ((p018_l82 β : ℂ)⁻¹ * ∏ i, (z (u i) - a (u i)) ^ β i)
      have hp : HasSum (fun j => part v a z x f (e (β,j))) (part u a z y f β) := by
        convert! ht using 1
        · funext j
          rw [part, mixed_succ]
          have he : e (β,j) ∘ Fin.succ = β := by funext i; simp [e]
          rw [he, one_axis hg hx, ha 0]
          simp [e, p018_l82, Fin.prod_univ_succ, u, smul_eq_mul, mul_inv, comp_def]
          <;> ring
        · unfold part y slice; ring
      exact hp.tsum_eq
    rw [← e.tsum_eq _]
    refine (hs'.tsum_prod.trans (tsum_congr hsum)).trans ?_
    refine ih (box_change hx (hz _)) (hv.comp (Fin.succ_injective _)) ?_ ?_ ?_
    · intro i
      unfold y; rw [update_of_ne (show u i ≠ v 0 from fun h => Fin.succ_ne_zero i (hv h))]; exact ha i.succ
    · intro j hj
      by_cases h : j = v 0
      · simp [h,y]
      unfold y; rw [update_of_ne h, ho]
      rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact h rfl
      | succ i => exact hj ⟨i, rfl⟩
    · simpa only [comp_apply, hsum] using hs'.prod

theorem theorem_1_2_1 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f) :
    (∀ z ∈ definition_1_1_1 a r, p019_l57 (p022_l31 f a) a z (f z)) ∧
    ∀ K ⊆ definition_1_1_1 a r, IsCompact K →
      p020_l03 (fun α z => p019_l30 (p022_l31 f a) a z α) K := by
  obtain ⟨M, hm⟩ := (compact_box a r).exists_bound_of_continuousOn hc
  have hM := fun y (hy : y ∈ definition_1_1_1 a r) => hm y (subset_closure hy)
  let q (y : Space n) : Space n := fun i => (y i - a i) / (r.val i : ℂ)
  have eq (y : Space n) (i) : ‖q y i‖ = ‖y i - a i‖ / r.val i := by
    simp [q, norm_div, abs_of_pos (r.property i)]
  have hq : MapsTo q (definition_1_1_1 a r) (UnitPolydisc n) := fun y hy =>
    p013_l32.mpr fun i => by
      rw [eq, div_lt_one (r.property i)]; exact mem_ball_iff_norm.mp (hy i)
  constructor
  · intro z hz
    have hs : Summable (p019_l30 (p022_l31 f a) a z) :=
      Summable.of_norm_bounded ((p020_l05 (hq hz)).summable.norm.mul_left M)
        (majorant hf hM (fun i => (eq z i).ge))
    exact hs.hasSum_iff.mpr (expand hf hz (fun i => mem_ball_self (r.property i))
      injective_id (fun _ => rfl) (by simp) hs)
  · intro K hK hk
    have hcont : Continuous q := by unfold q; fun_prop
    obtain ⟨b, hb, hb', hsub⟩ := p020_l47 (show q '' K ⊆ UnitPolydisc n from
      image_subset_iff.mpr fun z hz => hq (hK hz)) (hk.image hcont)
    let B : Space n := fun _ => b
    have hB : B ∈ UnitPolydisc n := p013_l32.mpr fun _ => by simpa [B, abs_of_nonneg hb]
    apply HasSumUniformlyOn.summableUniformlyOn
    apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
    apply tendstoUniformlyOn_tsum ((p020_l05 hB).summable.norm.mul_left M)
    intro α z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine majorant hf hM (fun i => ?_) α
    rw [← eq]
    simpa [B, abs_of_nonneg hb] using
      (dist_pi_le_iff hb).mp (hsub (mem_image_of_mem q hz)) i
abbrev TaylorOnPolydisc := @theorem_1_2_1

theorem exercise_1_5_2 {F : Space n → Space m}
    (hc : ContinuousOn F (closure (definition_1_1_1 a r)))
    (hf : definition_1_3_4 (definition_1_1_1 a r) F) (α : MultiIndex n)
    (hM : ∀ w ∈ p017_l17 a r, p013_l45 (F w) ≤ M) :
    p013_l45 (fun j => p018_l62 α (fun z => F z j) a) ≤
      (p018_l82 α : ℝ) * M / ∏ i, (r.val i) ^ α i := by
  let U := definition_1_1_1 a r
  let y : Space m := fun j => p018_l62 α (fun z => F z j) a
  have ho := box_open a r
  have ha : a ∈ U := fun i => mem_ball_self (r.property i)
  by_cases e : y = 0
  · obtain ⟨w, hw, _⟩ := exercise_1_1_3 (f := fun _ => 0) continuousOn_const
      (of_joint ho (differentiableOn_const _))
    have hm := (Real.sqrt_nonneg _).trans (hM w hw)
    change p013_l45 y ≤ _
    rw [e, ← norm_euclid, map_zero, norm_zero]
    exact div_nonneg (mul_nonneg (by positivity) hm) (Finset.prod_nonneg
      fun i _ => pow_nonneg (r.property i).le _)
  obtain ⟨L, hl, hL⟩ := exists_dual_vector ℂ (euclid m y)
    (norm_ne_zero_iff.mpr ((map_ne_zero_iff _ (euclid m).injective).mpr e))
  let P := L.comp (euclid m).toContinuousLinearMap
  have hd : definition_1_1_2 U (P ∘ F) :=
    of_joint ho (P.differentiable.comp_differentiableOn ((map_iff ho).mp hf))
  have bound (w) (hw : w ∈ p017_l17 a r) : ‖(P ∘ F) w‖ ≤ M := by
    exact (L.le_opNorm _).trans (by rw [hl, one_mul]; exact (norm_euclid (F w)).le.trans (hM w hw))
  have h := proposition_1_2_2_estimate (P.continuous.comp_continuousOn hc) hd α bound
  have commute (l : List (Fin n)) :
      let G : Space n → Space m := fun z j => l.foldr p015_l05 (fun w => F w j) z
      definition_1_3_4 U G ∧ definition_1_1_2 U (l.foldr p015_l05 (P ∘ F)) ∧
        EqOn (l.foldr p015_l05 (P ∘ F)) (P ∘ G) U := by
    induction l with
    | nil => exact ⟨hf, hd, fun _ _ => rfl⟩
    | cons i l ih =>
      let G : Space n → Space m := fun z j => l.foldr p015_l05 (fun w => F w j) z
      refine ⟨fun j => partial_holo ho (ih.1 j) i, partial_holo ho ih.2.1 i, ?_⟩
      intro x hx
      let g := fun t => G (update x i t)
      have dg : DifferentiableAt ℂ g (x i) :=
        differentiableAt_pi.mpr fun j => (ih.1 j).2 x hx i
      have he : slice (l.foldr p015_l05 (P ∘ F)) x i =ᶠ[𝓝 (x i)] P ∘ g :=
        ((update_diff x i _).continuousAt.eventually
          (ho.mem_nhds (show update x i (x i) ∈ U by simpa))).mono fun _ ht => ih.2.2 ht
      rw [List.foldr_cons, (p015_l36 ih.2.1 hx i).1, he.deriv_eq,
        (P.hasFDerivAt.comp_hasDerivAt _ dg.hasDerivAt).deriv]
      apply congrArg P
      funext j
      dsimp only
      rw [List.foldr_cons, (p015_l36 (ih.1 j) hx i).1]
      exact ((ContinuousLinearMap.proj j : Space m →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt _
        dg.hasDerivAt).deriv.symm
  have he : p018_l62 α (P ∘ F) a = L (euclid m y) := (commute (word α)).2.2 ha
  rw [he, hL, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    norm_euclid] at h
  exact h
abbrev VectorCauchyEstimate := @exercise_1_5_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
