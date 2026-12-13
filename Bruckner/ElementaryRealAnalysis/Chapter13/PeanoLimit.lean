import Bruckner.ElementaryRealAnalysis.Chapter13.PeanoCompact
import Bruckner.ElementaryRealAnalysis.Chapter08.CauchyPropertiesFTC
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral

/-! §13.12.6, passage from (35) and (36) to (33). Selecting the slope
representatives at the vertices permits the ordinary uniform-limit theorem
for tagged integrals, without requiring convergence of derivatives there. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter08 Filter Set Topology

variable {f : ℝ × ℝ → ℝ} {c y r M : ℝ} {K : ℕ → ℝ → ℝ} {k : ℝ → ℝ} {e : ℕ → ℝ}

theorem p927_l29 (h : Peano.Box f c y r M)
    (ha : ∀ n, Peano.Approx f c y r M (e n) (K n))
    (hu : TendstoUniformlyOn K k atTop (Icc c (c + r))) :
    (∀ t ∈ Icc c (c + r), (t, k t) ∈ PeanoWedge c y r M) ∧
    TendstoUniformlyOn (fun n t => f (t, K n t)) (fun t => f (t, k t)) atTop (Icc c (c + r)) := by
  have hw (t : ℝ) (ht : t ∈ Icc c (c + r)) : (t, k t) ∈ PeanoWedge c y r M :=
    (p925_l21 h).1.isClosed.mem_of_tendsto
      ((tendsto_const_nhds (x := t)).prodMk_nhds (hu.tendsto_at ht))
      (Eventually.of_forall fun n => (ha n).graph t ht)
  refine ⟨hw, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hf⟩ := p925_l22 h hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ.1] with n hn
  intro t ht
  rw [Real.dist_eq]
  exact hf _ (hw t ht) _ ((ha n).graph t ht)
    (by simpa only [sub_self, abs_zero] using hδ.1) (by simpa only [Real.dist_eq] using hn t ht)

abbrev PeanoLimitInWedgeAndUniformFieldLimit := @p927_l29

theorem p927_l31 (h : Peano.Box f c y r M)
    (ha : ∀ n, Peano.Approx f c y r M (e n) (K n))
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hu : TendstoUniformlyOn K k atTop (Icc c (c + r))) :
    ∀ x ∈ Icc c (c + r), k x = y + (∫ t in c..x, f (t, k t)) ∧
      OrientedRiemannIntegral (fun t => f (t, k t)) c x (k x - y) := by
  have hf := (p927_l29 h ha hu).2
  let g := fun n => Peano.slope f c r (e n) (K n)
  have hg : TendstoUniformlyOn g (fun t => f (t, k t)) atTop (Icc c (c + r)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf _ (half_pos hε),
      he.eventually (gt_mem_nhds (half_pos hε))] with n hn hne
    intro t ht
    have hs : dist (f (t, K n t)) (g n t) < e n := by
      rw [dist_comm, Real.dist_eq]
      exact Peano.slope_error (hp n) f (K n) ht
    exact (dist_triangle _ (f (t, K n t)) _).trans_lt <|
      (add_lt_add (hn t ht) (hs.trans hne)).trans_eq (add_halves ε)
  intro x hx
  unfold OrientedRiemannIntegral Chapter08.p492_l15
  rcases hx.1.eq_or_lt with heq | hcx
  · subst x
    have h0 : k c = y := tendsto_nhds_unique (hu.tendsto_at hx)
      ((tendsto_const_nhds (x := y)).congr fun n => (ha n).initial.symm)
    simp [h0]
  have hi (n : ℕ) : HasRiemannIntegral (g n) c x (K n x - y) :=
    (ha n).tagged h ⟨hcx, hx.2⟩
  have hR (n : ℕ) : RiemannIntegrable (g n) c x := ⟨_, hi n⟩
  obtain ⟨hr, hl⟩ := Chapter09.theorem_9_29 hcx hR (hg.mono (Icc_subset_Icc le_rfl hx.2))
  have hval : k x - y = (∫ t in c..x, f (t, k t)) :=
    tendsto_nhds_unique (((hu.tendsto_at hx).sub (tendsto_const_nhds (x := y))).congr'
      (Eventually.of_forall fun n => (theorem_8_17_value (hi n)).2)) hl
  rw [if_pos hcx]
  exact ⟨by linarith, (riemannIntegral_iff hr).mpr hval⟩

abbrev PeanoUniformLimitIntegralEquation := @p927_l31

theorem p927_l36 (h : Peano.Box f c y r M) :
    ∃ k : ℝ → ℝ, k c = y ∧ (∀ t ∈ Icc c (c + r), (t, k t) ∈ PeanoWedge c y r M) ∧
      ∀ t ∈ Icc c (c + r), HasDerivWithinAt k (f (t, k t)) (Icc c (c + r)) t := by
  obtain ⟨A, hA⟩ := p927_l10 h
  obtain ⟨g, _, φ, hφ, hc, hu⟩ := p927_l28 h hA
  let k := IccExtend h.right.le g
  let e := fun n => Peano.tolerance (φ n)
  have ha (n : ℕ) := hA (e n)
  have he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hw := (p927_l29 h ha hu).1
  have hi := p927_l31 h ha (fun n => (e n).property) he hu
  have hf : ContinuousOn (fun t => f (t, k t)) (Icc c (c + r)) :=
    h.cont.comp (continuousOn_id.prodMk hc.continuousOn) (fun t ht => (hw t ht).1)
  refine ⟨k, ?_, hw, fun t ht => ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero] using
      (hi c (left_mem_Icc.mpr h.right.le)).1
  · exact ((theorem_8_8 h.right hf t ht).const_add y).congr_of_mem
      (fun s hs => (hi s hs).1) ht

abbrev PeanoRightHalfSolution := @p927_l36

end Bruckner.ElementaryRealAnalysis.Chapter13
