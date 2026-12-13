import Bruckner.ElementaryRealAnalysis.Chapter10.Centered
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! §10.5, pp. 616–617. Morgenstern's phenomenon. We use the usual topology
of uniform convergence on compact sets of each derivative separately. The
countable conditions below each cover a whole interval of centers. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open scoped Topology ContDiff

/-- Model the space of smooth real functions as the compatible sequences of
continuous derivatives, with the subspace topology of the product. -/
def SmoothRealJets : Set (ℕ → C(ℝ, ℝ)) :=
  {F | ∀ k x, HasDerivAt (F k) (F (k + 1) x) x}

private theorem jetDerivative (F : SmoothRealJets) (k : ℕ) :
    iteratedDeriv k (F.val 0) = ⇑(F.val k) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (F.property k x).deriv

private theorem jetSmooth (F : SmoothRealJets) : ContDiff ℝ ∞ (F.val 0) := by
  apply contDiff_of_differentiable_iteratedDeriv (n := ⊤)
  intro k _
  rw [jetDerivative]
  exact fun x => (F.property k x).differentiableAt

theorem smoothRealJets_iff (f : ℝ → ℝ) :
    ContDiff ℝ ∞ f ↔ ∃! F : SmoothRealJets, ⇑(F.val 0) = f := by
  constructor
  · intro hf
    have hd (k : ℕ) : Differentiable ℝ (iteratedDeriv k f) :=
      ((contDiff_infty.mp hf) (k + 1)).differentiable_iteratedDeriv' k
    let J : ℕ → C(ℝ, ℝ) := fun k => ⟨iteratedDeriv k f, (hd k).continuous⟩
    have hJ : J ∈ SmoothRealJets := by
      intro k x
      change HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x
      rw [iteratedDeriv_succ]
      exact (hd k x).hasDerivAt
    refine ⟨⟨J, hJ⟩, iteratedDeriv_zero, ?_⟩
    intro G hG
    apply Subtype.ext
    funext k
    apply ContinuousMap.ext
    intro x
    change G.val k x = iteratedDeriv k f x
    rw [← hG, jetDerivative]
  · rintro ⟨F, rfl, _⟩
    exact jetSmooth F

abbrev SmoothFunctionsHaveUniqueCompatibleJets := smoothRealJets_iff

private theorem jetsClosed : IsClosed SmoothRealJets := by
  apply isClosed_of_closure_subset
  intro F hF k x
  haveI : NeBot (𝓝[SmoothRealJets] F) := mem_closure_iff_nhdsWithin_neBot.mp hF
  have ht (j : ℕ) :
      TendstoLocallyUniformlyOn (fun G : ℕ → C(ℝ, ℝ) => ⇑(G j)) (F j)
        (𝓝[SmoothRealJets] F) univ := by
    have h : Tendsto (fun G : ℕ → C(ℝ, ℝ) => G j) (𝓝[SmoothRealJets] F) (𝓝 (F j)) :=
      (continuous_apply j).continuousWithinAt
    exact (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp h).tendstoLocallyUniformlyOn
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun G : ℕ → C(ℝ, ℝ) => ⇑(G k))
    isOpen_univ (ht (k + 1)) ?_ (fun y hy => (ht k).tendsto_at hy) (mem_univ x)
  filter_upwards [self_mem_nhdsWithin] with G hG
  exact fun y _ => hG k y

private theorem jetsBaire : BaireSpace SmoothRealJets := by
  haveI := jetsClosed.isCompletelyPseudoMetrizableSpace
  infer_instance

private def threshold (n k : ℕ) : ℝ := (n : ℝ) * (n : ℝ) ^ k * (k.factorial : ℝ)

private def largeJets (n : ℕ) : Set SmoothRealJets :=
  {F | ∀ x ∈ Icc (-(n : ℝ)) (n : ℝ), ∃ k, threshold n k < |F.val k x|}

private theorem largeJets_open (n : ℕ) : IsOpen (largeJets n) := by
  let U : Set (SmoothRealJets × ℝ) :=
    ⋃ k : ℕ, {p | threshold n k < |p.1.val k p.2|}
  have ho : IsOpen U := by
    unfold U
    apply isOpen_iUnion
    intro k
    have hc : Continuous fun p : SmoothRealJets × ℝ => p.1.val k :=
      ((continuous_apply k).comp continuous_subtype_val).comp continuous_fst
    exact isOpen_lt continuous_const (hc.eval continuous_snd).abs
  apply isOpen_iff_forall_mem_open.mpr
  intro F hF
  have hi : ({F} : Set SmoothRealJets) ×ˢ Icc (-(n : ℝ)) (n : ℝ) ⊆ U := by
    rintro ⟨G, x⟩ ⟨hG, hx⟩
    change G = F at hG
    subst G
    exact mem_iUnion.mpr (hF x hx)
  obtain ⟨u, v, hu, _, hFu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hi
  refine ⟨u, ?_, hu, hFu (mem_singleton F)⟩
  intro G hG x hx
  exact mem_iUnion.mp (huv (show (G, x) ∈ u ×ˢ v from ⟨hG, hv hx⟩))

/-- The `k`-th derivative of the perturbation `sin (w*x) / w^m`. -/
private def waveJet (m : ℕ) (w : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (w ^ k / w ^ m) * Real.sin (w * x + (k : ℝ) * (Real.pi / 2))

private theorem waveJet_deriv (m : ℕ) (w : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (waveJet m w k) (waveJet m w (k + 1) x) x := by
  have hv : waveJet m w (k + 1) x =
      (w ^ k / w ^ m) * (Real.cos (w * x + (k : ℝ) * (Real.pi / 2)) * w) := by
    rw [waveJet, Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi_div_two,
      pow_succ]
    ring
  rw [hv]
  exact ((hasDerivAt_const_mul (x := x) w).add_const
    ((k : ℝ) * (Real.pi / 2))).sin.const_mul (w ^ k / w ^ m)

private def perturb (F : SmoothRealJets) (m : ℕ) (w : ℝ) : SmoothRealJets :=
  ⟨fun k => ⟨fun x => F.val k x + waveJet m w k x, (F.val k).continuous.add
    (continuous_iff_continuousAt.mpr fun x => (waveJet_deriv m w k x).continuousAt)⟩,
    fun k x => (F.property k x).add (waveJet_deriv m w k x)⟩

private theorem waveJet_small {m k : ℕ} {w : ℝ} (hk : k < m) (hw : (m : ℝ) + 1 ≤ w)
    (x : ℝ) : |waveJet m w k x| ≤ 1 / ((m : ℝ) + 1) := by
  have hw1 : 1 ≤ w := (le_add_of_nonneg_left (Nat.cast_nonneg m)).trans hw
  have hp : 0 < w := zero_lt_one.trans_le hw1
  have hr := div_pos (pow_pos hp k) (pow_pos hp m)
  rw [waveJet, abs_mul, abs_of_pos hr]
  refine (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)).trans ?_
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) hw)
  rw [div_le_div_iff₀ (pow_pos hp m) hp, one_mul, ← pow_succ]
  exact pow_le_pow_right₀ hw1 hk

private theorem perturb_tendsto (F : SmoothRealJets) (w : ℕ → ℝ)
    (hw : ∀ m : ℕ, (m : ℝ) + 1 ≤ w m) :
    Tendsto (fun m => perturb F m (w m)) atTop (𝓝 F) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro k
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop k,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
    with m hm hεm
  intro x _
  change dist (F.val k x) (F.val k x + waveJet m (w m) k x) < ε
  rw [Real.dist_eq, show F.val k x - (F.val k x + waveJet m (w m) k x) =
    -waveJet m (w m) k x by ring, abs_neg]
  exact (waveJet_small hm (hw m) x).trans_lt hεm

private theorem waveJet_large {m k : ℕ} {w x a b : ℝ} (hk : m < k) (hw : 1 ≤ w)
    (hs : 1 / 2 ≤ |Real.sin (w * x + (k : ℝ) * (Real.pi / 2))|)
    (hb : 2 * (b + |a|) < w) : b < |a + waveJet m w k x| := by
  have hp : 0 < w := zero_lt_one.trans_le hw
  have hr : w ≤ w ^ k / w ^ m := by
    rw [le_div_iff₀ (pow_pos hp m), mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ hw hk
  have hl : w * (1 / 2) ≤ |waveJet m w k x| := by
    rw [waveJet, abs_mul, abs_of_pos (hp.trans_le hr)]
    exact mul_le_mul hr hs (by positivity) (hp.trans_le hr).le
  have ht := abs_add_le (a + waveJet m w k x) (-a)
  rw [show a + waveJet m w k x + -a = waveJet m w k x by ring, abs_neg] at ht
  linarith

private theorem sinOrCosLarge (t : ℝ) :
    1 / 2 ≤ |Real.sin t| ∨ 1 / 2 ≤ |Real.cos t| := by
  apply or_iff_not_imp_left.mpr
  intro hs
  by_contra hc
  have hs' := abs_lt.mp (lt_of_not_ge hs)
  have hc' := abs_lt.mp (lt_of_not_ge hc)
  nlinarith [Real.sin_sq_add_cos_sq t, mul_pos (sub_pos.mpr hs'.2) (sub_pos.mpr hs'.1),
    mul_pos (sub_pos.mpr hc'.2) (sub_pos.mpr hc'.1)]

private theorem largeJets_dense (n : ℕ) : Dense (largeJets n) := by
  intro F
  have bound (k : ℕ) : ∃ A : ℝ, ∀ x ∈ Icc (-(n : ℝ)) (n : ℝ),
      2 * (threshold n k + |F.val k x|) ≤ A := by
    have hc : Continuous fun x => 2 * (threshold n k + |F.val k x|) :=
      continuous_const.mul (continuous_const.add (F.val k).continuous.abs)
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := (n : ℝ))).bddAbove_image
      hc.continuousOn
    exact ⟨A, fun x hx => hA ⟨x, hx, rfl⟩⟩
  -- Above order m the perturbation grows at least linearly in w. Choose
  -- one frequency that works at all centers, using two adjacent phases.
  have freq (m : ℕ) : ∃ w : ℝ, (m : ℝ) + 1 ≤ w ∧ perturb F m w ∈ largeJets n := by
    obtain ⟨A, hA⟩ := bound (m + 1)
    obtain ⟨B, hB⟩ := bound (m + 1 + 1)
    obtain ⟨w, hw⟩ := exists_gt (max ((m : ℝ) + 1) (max A B))
    obtain ⟨hm, hAB⟩ := max_lt_iff.mp hw
    obtain ⟨ha, hb⟩ := max_lt_iff.mp hAB
    have hw1 : 1 ≤ w := (le_add_of_nonneg_left (Nat.cast_nonneg m)).trans hm.le
    refine ⟨w, hm.le, ?_⟩
    intro x hx
    rcases sinOrCosLarge (w * x + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) with hs | hc
    · exact ⟨m + 1, waveJet_large (Nat.lt_succ_self m) hw1 hs ((hA x hx).trans_lt ha)⟩
    · refine ⟨m + 1 + 1, waveJet_large (x := x) (Nat.lt_succ_of_lt (Nat.lt_succ_self m))
        hw1 ?_ ((hB x hx).trans_lt hb)⟩
      rwa [Nat.cast_succ (m + 1), add_mul, one_mul, ← add_assoc, Real.sin_add_pi_div_two]
  let w : ℕ → ℝ := fun m => (freq m).choose
  exact mem_closure_of_tendsto (perturb_tendsto F w fun m => (freq m).choose_spec.1)
    (Eventually.of_forall fun m => (freq m).choose_spec.2)

private theorem radiusZero_of_largeJets (F : SmoothRealJets) (hF : F ∈ ⋂ n, largeJets n)
    (c : ℝ) : SeriesRadius (fun k => iteratedDeriv k (F.val 0) c / (k.factorial : ℝ)) = 0 := by
  let a := fun k : ℕ => iteratedDeriv k (F.val 0) c / (k.factorial : ℝ)
  change Chapter03.PowerRadius a = 0
  rw [(Chapter03.exercise_3_6_25_c a).2.1]
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨x, ⟨s, hs⟩, rfl⟩
  by_cases hx : x = 0
  · simp [hx]
  have hp := abs_pos.mpr hx
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq
    (f := fun k => a k * x ^ k) (Tendsto.cauchySeq hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (max |c| (max C (1 / |x|)))
  obtain ⟨hc, hrest⟩ := max_lt_iff.mp hn
  obtain ⟨hCn, hxn⟩ := max_lt_iff.mp hrest
  obtain ⟨k, hk⟩ := (mem_iInter.mp hF n) c (abs_le.mp hc.le)
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hak : (n : ℝ) * (n : ℝ) ^ k < |a k| := by
    rw [show a k = F.val k c / (k.factorial : ℝ) by simp only [a, jetDerivative],
      abs_div, abs_of_pos hf, lt_div_iff₀ hf]
    exact hk
  have hnx : 1 ≤ (n : ℝ) * |x| := ((div_lt_iff₀ hp).mp hxn).le
  have hbig : C < ‖a k * x ^ k‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      C < (n : ℝ) := hCn
      _ ≤ (n : ℝ) * ((n : ℝ) * |x|) ^ k :=
        le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_pow₀ hnx)
      _ = (n : ℝ) * (n : ℝ) ^ k * |x| ^ k := by rw [mul_pow, mul_assoc]
      _ < |a k| * |x| ^ k := mul_lt_mul_of_pos_right hak (pow_pos hp k)
  exact (hbig.not_ge (hC k)).elim

/-- PDF 639:32–33. “Most” means residual for compact convergence of all derivatives. -/
theorem p639_l32 :
    {F : SmoothRealJets | ∀ c : ℝ,
      SeriesRadius (fun k => iteratedDeriv k (F.val 0) c / (k.factorial : ℝ)) = 0}
      ∈ residual SmoothRealJets := by
  have h : (⋂ n, largeJets n) ∈ residual SmoothRealJets :=
    countable_iInter_mem.mpr fun n => residual_of_dense_open (largeJets_open n) (largeJets_dense n)
  exact Filter.mem_of_superset h fun F hF => radiusZero_of_largeJets F hF

abbrev GenericSmoothFunctionsHaveEveryTaylorRadiusZero := p639_l32

/-- PDF 638:31–639:5. A single smooth function works at every real center;
the Taylor series represents it precisely on subsets of that singleton. -/
theorem p638_l31 :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ c : ℝ,
      let a := fun k : ℕ => iteratedDeriv k f c / (k.factorial : ℝ)
      SeriesRadius a = 0 ∧ ConvergenceSet a c = {c} ∧
        ∀ D : Set ℝ, RepresentsOn a c f D ↔ D ⊆ {c} := by
  haveI : BaireSpace SmoothRealJets := jetsBaire
  haveI : Nonempty SmoothRealJets :=
    ⟨((smoothRealJets_iff (fun _ => 0)).mp contDiff_const).exists.choose⟩
  obtain ⟨F, hF⟩ := (dense_of_mem_residual p639_l32).nonempty
  refine ⟨F.val 0, jetSmooth F, ?_⟩
  intro c a
  have hr : SeriesRadius a = 0 := hF c
  have hs := (theorem_10_8 a c).1 hr
  refine ⟨hr, hs, ?_⟩
  intro D
  constructor
  · intro h x hx
    rw [← hs]
    exact ⟨F.val 0 x, h x hx⟩
  · intro h x hx
    have he : x = c := h hx
    subst x
    have ha : a 0 = F.val 0 c := by simp [a]
    have hc := (p616_l28 a c).1
    rw [ha] at hc
    exact hc

abbrev SmoothFunctionWithEveryTaylorRadiusZero := p638_l31

end Bruckner.ElementaryRealAnalysis.Chapter10
