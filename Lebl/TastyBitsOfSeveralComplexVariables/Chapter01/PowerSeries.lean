import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Cauchy
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Filter Function Complex Set Metric
open scoped Topology Real
variable {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ} {z a : Space n}

abbrev p018_l33 (n : ℕ) := Fin n → ℕ
abbrev MultiIndex := p018_l33

def p018_l35 (z : Space n) (α : MultiIndex n) := ∏ i, z i ^ α i
abbrev Monomial := @p018_l35

theorem p018_l40 (z : Space n) (α : MultiIndex n) :
    ‖p018_l35 z α‖ = ∏ i, ‖z i‖ ^ α i := by simp [p018_l35, norm_prod]
abbrev AbsoluteMonomial := @p018_l40

def p018_l42 (z : Space n) := (∏ i, z i)⁻¹
abbrev ScalarReciprocal := @p018_l42

abbrev p018_l49 (z w : Space n) := z / w
abbrev CoordinateQuotient := @p018_l49

def word (α : MultiIndex n) := (List.finRange n).flatMap fun i => List.replicate (α i) i
def p018_l62 (α : MultiIndex n) (f : Space n → ℂ) :=
  (word α).foldr (fun i g => p015_l05 i g) f
abbrev MixedPartial := @p018_l62

def p018_l79 (α : MultiIndex n) := ∑ i, α i
abbrev Degree := @p018_l79

def p018_l82 (α : MultiIndex n) := ∏ i, (α i).factorial
abbrev MultiFactorial := @p018_l82

def p019_l03 (z : Space n) (α : Fin n → ℤ) := ∏ i, z i ^ α i
abbrev LaurentMonomial := @p019_l03

theorem p019_l06 (z : Space n) (α : MultiIndex n) :
    (1 : Space n) - z = (fun i => 1 - z i) ∧
    p018_l35 z (α + 1) = ∏ i, z i ^ (α i + 1) := ⟨rfl, rfl⟩
abbrev AllOnesConvention := @p019_l06

def p019_l30 (c : MultiIndex n → ℂ) (a z : Space n) (α : MultiIndex n) :=
  c α * p018_l35 (z - a) α
abbrev SeriesTerm := @p019_l30

abbrev p019_l57 (c : MultiIndex n → ℂ) (a z : Space n) (w : ℂ) :=
  HasSum (p019_l30 c a z) w
abbrev PowerSum := @p019_l57

theorem p019_l63 {u : MultiIndex n → ℂ} {w : ℂ} (h : HasSum u w) (e : ℕ ≃ MultiIndex n) :
    Summable (fun α => ‖u α‖) ∧
    Tendsto (fun m => ∑ k ∈ Finset.range m, u (e k)) atTop (𝓝 w) :=
  ⟨h.summable.norm, (e.hasSum_iff.mpr h).tendsto_sum_nat⟩
abbrev AnyEnumeration := @p019_l63

theorem p019_l73 {u : MultiIndex n → ℂ} (h : Summable u)
    (e : ℕ × ℕ × ℕ ≃ MultiIndex n) :
    ∑' α, u α = ∑' k, ∑' l, ∑' m, u (e (k, l, m)) := by
  have he := e.summable_iff.mpr h
  rw [← e.tsum_eq u]
  refine he.tsum_prod.trans ?_
  exact tsum_congr fun k => (he.prod_factor k).tsum_prod
abbrev ThreeIndexFubini := @p019_l73

abbrev p020_l03 {ι X : Type*} (u : ι → X → ℂ) (K : Set X) :=
  SummableUniformlyOn (fun i x => ‖u i x‖) K
abbrev UniformAbsolute := @p020_l03

theorem p020_l05 (hz : z ∈ UnitPolydisc n) :
    HasSum (p018_l35 z) (p018_l42 (1 - z)) := by
  induction n with
  | zero =>
    unfold p018_l35; simpa [p018_l42] using (hasSum_fintype (fun _ : MultiIndex 0 => (1 : ℂ)))
  | succ n ih =>
    let tail : Space n := fun i => z i.succ
    have ht := ih (z := tail) (p013_l32.mpr fun i => p013_l32.mp hz i.succ)
    have hh := hasSum_geometric_of_norm_lt_one (p013_l32.mp hz 0)
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff.mp
    simpa [comp_def, Fin.consEquiv, p018_l35, p018_l42, Fin.prod_univ_succ, tail, mul_comm]
      using hh.mul ht (summable_mul_of_summable_norm hh.summable.norm ht.summable.norm)
abbrev GeometricPowerSeries := @p020_l05

lemma dominates (z w : Space n) (h : ∀ i, ‖z i‖ ≤ ‖w i‖) (α : MultiIndex n) :
    ‖p018_l35 z α‖ ≤ ‖p018_l35 w α‖ := by
  rw [p018_l40, p018_l40]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => pow_le_pow_left₀
    (norm_nonneg _) (h i) _)

theorem p020_l47 {K : Set (Space n)} (hs : K ⊆ UnitPolydisc n) (hk : IsCompact K) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ K ⊆ closedBall 0 b := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, le_rfl, one_pos, by simp [h]⟩
  obtain ⟨x, hx, hm⟩ := hk.exists_isMaxOn h continuous_norm.continuousOn
  exact ⟨‖x‖, norm_nonneg _, by simpa [UnitPolydisc, p013_l30, mem_ball] using hs hx,
    fun y hy => by simpa [mem_closedBall] using hm hy⟩
abbrev SmallerClosedPolydisc := @p020_l47

theorem p020_l46 {K : Set (Space n)} (hs : K ⊆ UnitPolydisc n) (hk : IsCompact K) :
    p020_l03 (fun α z => p018_l35 z α) K := by
  obtain ⟨b, hb, hb', hK⟩ := p020_l47 hs hk
  let w : Space n := fun _ => b
  have hw : w ∈ UnitPolydisc n := p013_l32.mpr fun i => by simpa [w, abs_of_nonneg hb]
  apply HasSumUniformlyOn.summableUniformlyOn
  apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
  apply tendstoUniformlyOn_tsum (p020_l05 hw).summable.norm
  intro α z hz
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact dominates z w (fun i => by simpa [w, abs_of_nonneg hb] using ((dist_pi_le_iff hb).mp (hK hz) i)) α
abbrev GeometricUniformAbsolute := @p020_l46

theorem p020_l64 {r : Radius n} (hz : z ∈ definition_1_1_1 a r)
    {w : Space n} (hw : w ∈ p017_l17 a r) :
    HasSum (fun α => p018_l42 (w - a) * p018_l35 ((z - a) / (w - a)) α)
      (p018_l42 (w - z)) := by
  have h (i) := Chapter00.p010_l41 (hz i) (hw i)
  have e : p018_l42 (w - a) * p018_l42 (1 - (z - a) / (w - a)) = p018_l42 (w - z) := by
    unfold p018_l42
    rw [← mul_inv, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hn : w i - a i ≠ 0 := norm_pos_iff.mp ((mem_sphere_iff_norm.mp (hw i)).symm ▸
      r.property i)
    simp only [Pi.sub_apply, Pi.one_apply, Pi.div_apply]
    field_simp
    <;> ring
  rw [← e]
  exact (p020_l05 (p013_l32.mpr fun i => (h i).2)).mul_left _
abbrev GeometricCauchyKernel := @p020_l64

theorem p020_l105 {r : Radius n} {K : Set (Space n)}
    (hK : K ⊆ definition_1_1_1 a r) (hk : IsCompact K) :
    p020_l03 (fun α (p : Space n × Space n) =>
      p018_l42 (p.2-a) * p018_l35 ((p.1-a)/(p.2-a)) α) (K ×ˢ p017_l17 a r) := by
  let q (x : Space n) : Space n := fun i => (x i-a i) / (r.val i : ℂ)
  have e (x i) : ‖q x i‖ = ‖x i - a i‖ / r.val i := by
    simp [q,norm_div,abs_of_pos (r.property i)]
  have hq : q '' K ⊆ UnitPolydisc n := by
    rintro _ ⟨x,hx,rfl⟩
    exact p013_l32.mpr fun i => by
      rw [e,div_lt_one₀ (r.property i)]
      exact mem_ball_iff_norm.mp (hK hx i)
  obtain ⟨b,hb,hb',hbK⟩ := p020_l47 hq (hk.image (by unfold q; fun_prop))
  let B : Space n := fun _ => b
  have hB : B ∈ UnitPolydisc n := p013_l32.mpr fun _ => by simpa [B,abs_of_nonneg hb]
  apply HasSumUniformlyOn.summableUniformlyOn
  apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
  apply tendstoUniformlyOn_tsum ((p020_l05 hB).summable.norm.mul_left (∏ i, r.val i)⁻¹)
  rintro α ⟨x,w⟩ ⟨hx,hw⟩
  have h (i) : ‖(w-a) i‖ = r.val i := mem_sphere_iff_norm.mp (hw i)
  rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul,p018_l42,norm_inv,norm_prod]
  simp only [h]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr
    (Finset.prod_nonneg (fun i _ => (r.property i).le)))
  refine dominates _ _ (fun i => ?_) α
  rw [Pi.div_apply,norm_div,h,Pi.sub_apply,← e]
  simpa [B,abs_of_nonneg hb] using (dist_pi_le_iff hb).mp (hbK (mem_image_of_mem q hx)) i
abbrev KernelUniformOnCompactTimesTorus := @p020_l105

section Limits
variable {ι : Type*} {p : Filter ι} [p.NeBot] {F : ι → Space n → ℂ}

lemma holo_limit (ho : IsOpen U) (h : TendstoLocallyUniformlyOn F f p U)
    (hh : ∀ k, definition_1_1_2 U (F k)) : definition_1_1_2 U f := by
  refine ⟨local_of_continuous ho (h.continuousOn (Eventually.of_forall
    (fun k => p015_l90 ho (hh k))).frequently), fun x hx i => ?_⟩
  let L := fun t : ℂ => update x i t
  have hc : Continuous L := (update_diff x i).continuous
  have ht := h.comp L (mapsTo_preimage _ _) hc.continuousOn
  have hd : ∀ᶠ k in p, DifferentiableOn ℂ (F k ∘ L) (L ⁻¹' U) :=
    Eventually.of_forall fun k t ht => (slice_at (hh k) ht).differentiableWithinAt
  exact (ht.differentiableOn hd (ho.preimage hc)).differentiableAt
    ((ho.preimage hc).mem_nhds (by simpa [L]))

lemma partial_limit (ho : IsOpen U) (h : TendstoLocallyUniformlyOn F f p U)
    (hh : ∀ k, definition_1_1_2 U (F k)) (i : Fin n) :
    TendstoLocallyUniformlyOn (fun k => p015_l05 i (F k)) (p015_l05 i f) p U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
  intro K hK hk
  obtain ⟨δ, hδ, he⟩ := hk.exists_cthickening_subset_open ho hK
  have hf := holo_limit ho h hh
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp h _ he hk.cthickening
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht (ε / 2 * δ) (by positivity)] with k hk'
  intro y hy
  let L := fun t : ℂ => update y i t
  have hL : MapsTo L (closedBall (y i) δ) (cthickening δ K) := by
    intro t ht
    apply closedBall_subset_cthickening hy δ
    refine (dist_pi_le_iff hδ.le).mpr fun j => ?_
    by_cases e : j = i
    · subst j; simpa [L] using ht
    · simpa [L, update_of_ne e] using hδ.le
  have d (g : Space n → ℂ) (hg : definition_1_1_2 U g) :
      DifferentiableOn ℂ (slice g y i) (closedBall (y i) δ) :=
    fun t ht => (slice_at hg (he (hL ht))).differentiableWithinAt
  have hd : DiffContOnCl ℂ (slice f y i - slice (F k) y i) (ball (y i) δ) :=
    ⟨((d f hf).sub (d _ (hh k))).mono ball_subset_closedBall,
      ((d f hf).sub (d _ (hh k))).continuousOn.mono closure_ball_subset_closedBall⟩
  rw [(p015_l36 hf (hK hy) i).1, (p015_l36 (hh k) (hK hy) i).1, dist_eq_norm_sub,
    ← deriv_sub (hf.2 _ (hK hy) i) ((hh k).2 _ (hK hy) i)]
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (C := ε / 2 * δ) hδ hd ?_).trans_lt
    (by rw [mul_div_cancel_right₀ _ hδ.ne']; exact half_lt_self hε)
  intro t ht
  have u := (hk' _ (hL (sphere_subset_closedBall ht))).le
  rw [dist_eq_norm_sub] at u; exact u

theorem proposition_1_2_3 (ho : IsOpen U) (h : TendstoLocallyUniformlyOn F f p U)
    (hh : ∀ k, definition_1_1_2 U (F k)) : definition_1_1_2 U f ∧
    ∀ α, TendstoLocallyUniformlyOn (fun k => p018_l62 α (F k)) (p018_l62 α f) p U := by
  refine ⟨holo_limit ho h hh, fun α => ?_⟩
  have hall (l : List (Fin n)) : (∀ k, definition_1_1_2 U (l.foldr p015_l05 (F k))) ∧
      TendstoLocallyUniformlyOn (fun k => l.foldr p015_l05 (F k)) (l.foldr p015_l05 f) p U := by
    induction l with
    | nil => exact ⟨hh, h⟩
    | cons i l ih => exact ⟨fun k => partial_holo ho (ih.1 k) i, partial_limit ho ih.2 ih.1 i⟩
  exact (hall (word α)).2
abbrev HolomorphicCompactLimits := @proposition_1_2_3

theorem exercise_1_2_5 {G : ℕ → Space n → ℂ} (ho : IsOpen U)
    (h : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn G f atTop K)
    (hh : ∀ k, definition_1_1_2 U (G k)) : definition_1_1_2 U f ∧
    ∀ α K, K ⊆ U → IsCompact K → TendstoUniformlyOn
      (fun k => p018_l62 α (G k)) (p018_l62 α f) atTop K := by
  obtain ⟨hd, h'⟩ := proposition_1_2_3 ho
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr h) hh
  exact ⟨hd, fun α => (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp (h' α)⟩
abbrev UniformLimitsOfMixedPartials := @exercise_1_2_5
end Limits

theorem theorem_1_2_1_converse {c : MultiIndex n → ℂ} (ho : IsOpen U)
    (h : ∀ K ⊆ U, IsCompact K → HasSumUniformlyOn (fun α z => p019_l30 c a z α) f K) :
    definition_1_1_2 U f := by
  let F (s : Finset (MultiIndex n)) (z : Space n) := ∑ α ∈ s, p019_l30 c a z α
  have ht : TendstoLocallyUniformlyOn F f atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr fun K hK hk =>
      hasSumUniformlyOn_iff_tendstoUniformlyOn.mp (h K hK hk)
  apply holo_limit ho ht
  intro s
  apply of_joint ho
  unfold F p019_l30 p018_l35
  intro x hx; apply DifferentiableAt.differentiableWithinAt; fun_prop
abbrev PowerSeriesHolomorphic := @theorem_1_2_1_converse

def p023_l105 (c : MultiIndex n → ℂ) : Set (Space n) :=
  interior {z | Summable fun α => ‖c α * p018_l35 z α‖}
abbrev ConvergenceDomain := @p023_l105

theorem example_1_2_4 (z w : ℂ) :
    (Summable fun k : ℕ => ‖z * w ^ k‖) ↔ ‖w‖ < 1 ∨ z = 0 := by
  by_cases h : z = 0
  · simp [h]
  · rw [summable_norm_iff, summable_mul_left_iff h, summable_geometric_iff_norm_lt_one]
    simp [h]
abbrev ExceptionalAxis := example_1_2_4

theorem example_1_2_5 (z w : ℂ) :
    (Summable fun k : ℕ => ‖z ^ k * w ^ k‖) ↔ ‖z‖ * ‖w‖ < 1 := by
  simp_rw [← mul_pow, summable_norm_iff, summable_geometric_iff_norm_lt_one, norm_mul]
abbrev HyperbolicRegion := example_1_2_5

def p025_l03 (U : Set (Space n)) := Chapter00.p006_l08 U ∧ p014_l26 U
abbrev ReinhardtDomain := @p025_l03

def p025_l06 (U : Set (Space n)) := Chapter00.p006_l08 U ∧
  ∀ z ∈ U, ∀ w : Space n, (∀ i, ‖w i‖ ≤ ‖z i‖) → w ∈ U
abbrev CompleteReinhardt := @p025_l06

theorem exercise_1_2_9 (c : MultiIndex n → ℂ) (hz : z ∈ p023_l105 c)
    (w : Space n) (hw : ∀ i, ‖w i‖ ≤ ‖z i‖) : w ∈ p023_l105 c := by
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let v : Space n := fun i => if z i = 0 then (δ / 2 : ℝ) else
    z i + (δ / 2 / ‖z i‖ : ℝ) • z i
  have hv (i) : dist (v i) (z i) = δ / 2 ∧ ‖v i‖ = ‖z i‖ + δ / 2 := by
    by_cases e : z i = 0
    · simp [v, e, abs_of_pos (half_pos hδ),hδ.le]
    have hp := norm_pos_iff.mpr e
    have eq : z i + (δ / 2 / ‖z i‖ : ℝ) • z i = (1 + δ / 2 / ‖z i‖ : ℝ) • z i := by
      rw [add_smul, one_smul]
    constructor
    · simp [v, e, dist_eq_norm_sub, norm_smul, abs_of_pos (div_pos (half_pos hδ) hp),
        mul_div_cancel₀, div_mul_cancel₀ _ hp.ne',hδ.le]
    · simp only [v, if_neg e, eq, norm_smul, Real.norm_eq_abs, abs_of_pos
        (show 0 < 1 + δ / 2 / ‖z i‖ by positivity)]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have hv' : Summable (fun α => ‖c α * p018_l35 v α‖) :=
    hs ((dist_pi_lt_iff hδ).mpr fun i => (hv i).1.trans_lt (half_lt_self hδ))
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds w (half_pos hδ)) fun y hy => ?_
  have hy' (i) : ‖y i‖ ≤ ‖v i‖ := by
    rw [(hv i).2]
    linarith [norm_sub_norm_le (y i) (w i), hw i,
      mem_ball_iff_norm.mp (show y i ∈ ball (w i) (δ / 2) from
        (dist_pi_lt_iff (half_pos hδ)).mp hy i)]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => by
    rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (dominates y v hy' α)
      (norm_nonneg _)) hv'
abbrev InteriorClosedUnderContraction := @exercise_1_2_9

theorem proposition_1_2_6 (c : MultiIndex n → ℂ) (h : (p023_l105 c).Nonempty) :
    p025_l06 (p023_l105 c) := by
  obtain ⟨x, hx⟩ := h
  have h0 := exercise_1_2_9 c hx 0 (by simp)
  have hs : StarConvex ℝ 0 (p023_l105 c) := by
    intro y hy a b ha hb hab
    apply exercise_1_2_9 c hy
    intro i
    simp only [smul_zero, zero_add, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  exact ⟨⟨isOpen_interior, (hs.isPathConnected h0).isConnected⟩, fun _ => exercise_1_2_9 c⟩
abbrev CompleteConvergenceDomain := @proposition_1_2_6

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
