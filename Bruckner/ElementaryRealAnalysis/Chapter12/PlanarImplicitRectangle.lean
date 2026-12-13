import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter12.SmoothPartials
import Bruckner.ElementaryRealAnalysis.Chapter12.ChainExamples
import Bruckner.ElementaryRealAnalysis.Chapter12.CrossPartialsLimits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! §12.6.1, the rectangle in Theorem 12.40. A constant multiplier `s`
orients the vertical fibers increasingly, including when the second partial
at the center is negative. The multiplier does not change the zero set. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

abbrev p770_l39 (F : Rn 2 → ℝ) (φ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  EqOn (fun x => F !₂[x, φ x]) 0 I

abbrev SolvesPlanarEquationOn := p770_l39

variable {F : Rn 2 → ℝ} {D : Set (Rn 2)} {φ : ℝ → ℝ}
  {a b c d x y s : ℝ}

theorem p771_l04 :
    (∃ I ∈ 𝓝 a, SolvesPlanarEquationOn F φ I) ↔ ∀ᶠ t in 𝓝 a, F !₂[t, φ t] = 0 := by
  constructor
  · rintro ⟨I, hI, h⟩
    exact mem_of_superset hI fun _ ht => h ht
  · intro h
    exact ⟨{t | F !₂[t, φ t] = 0}, h, fun _ ht => ht⟩

abbrev NeighborhoodSolutionIffEventuallyOnTheZeroSet := @p771_l04

namespace PlanarImplicit

theorem pairAt {u v : ℝ → ℝ} (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t => (!₂[u t, v t] : Rn 2)) x :=
  (CrossProof.pairContinuous.tendsto (u x, v x)).comp (hu.tendsto.prodMk_nhds hv.tendsto)

abbrev ContinuousPairAtAPoint := @pairAt

theorem centered {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 x, p t) :
    ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r), p t := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hp
  rw [Real.ball_eq_Ioo] at h
  exact ⟨r, hr, fun _ ht => h ht⟩

abbrev CenteredIntervalOfEventualValidity := @centered

end PlanarImplicit

open PlanarImplicit

theorem p773_l05 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D) (hab : !₂[a, b] ∈ D)
    (hs : 0 < s * Partial F 1 !₂[a, b]) :
    ∃ r > 0, ∀ x ∈ Ioo (a - r) (a + r), ∀ y ∈ Icc (b - r) (b + r),
      !₂[x, y] ∈ D ∧ 0 < s * Partial F 1 !₂[x, y] := by
  have hc : ContinuousAt (fun z => s * Partial F 1 z) !₂[a, b] :=
    continuousAt_const.mul
      ((((continuousPartials_iff hD).mpr hF).2 1).continuousAt (hD.mem_nhds hab))
  have hd : ∀ᶠ z in 𝓝 (!₂[a, b] : Rn 2), z ∈ D := hD.mem_nhds hab
  have hn := hd.and (hc.tendsto.eventually_const_lt hs)
  have hrect := (CrossProof.pairContinuous.tendsto (a, b)).eventually hn
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hrect
  refine ⟨r / 2, half_pos hr, fun x hx y hy => h (show (x, y) ∈ Metric.ball (a, b) r from ?_)⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |x - a| |y - b| < r
  exact max_lt (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)

abbrev CenteredRectangleWithFixedVerticalSign := @p773_l05

theorem p773_l08 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hbox : ∀ t ∈ Icc c d, !₂[x, t] ∈ D ∧ 0 < s * Partial F 1 !₂[x, t]) :
    ContinuousOn (fun t => s * F !₂[x, t]) (Icc c d) ∧
      StrictMonoOn (fun t => s * F !₂[x, t]) (Icc c d) := by
  have hd (t : ℝ) (ht : t ∈ Icc c d) :
      HasDerivAt (fun u => s * F !₂[x, u]) (s * Partial F 1 !₂[x, t]) t := by
    obtain ⟨v, hv⟩ := ((continuousPartials_iff hD).mpr hF).1 _ (hbox t ht).1 1
    rw [p713_l18 hv]
    exact (ChainExamples.sliceY.mp hv).const_mul s
  have hc : ContinuousOn (fun t => s * F !₂[x, t]) (Icc c d) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Icc c d) hc fun t ht => ?_⟩
  rw [(hd t (interior_subset ht)).deriv]
  exact (hbox t (interior_subset ht)).2

abbrev OrientedVerticalSlicesIncreaseStrictly := @p773_l08

theorem p773_l10 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hbox : ∀ t ∈ Icc c d, !₂[x, t] ∈ D)
    (hm : StrictMonoOn (fun t => s * F !₂[x, t]) (Icc c d))
    (hy : y ∈ Ioo c d) (hz : F !₂[x, y] = 0) :
    ∀ᶠ u in 𝓝 x, s * F !₂[u, c] < 0 ∧ 0 < s * F !₂[u, d] := by
  have hc (t : ℝ) (ht : t ∈ Icc c d) : ContinuousAt (fun u => s * F !₂[u, t]) x :=
    continuousAt_const.mul
      ((hF.continuousOn.continuousAt (hD.mem_nhds (hbox t ht))).comp'
        (f := fun u => (!₂[u, t] : Rn 2)) (pairAt (continuousAt_id' x) continuousAt_const))
  have hl := left_mem_Icc.mpr (hy.1.trans hy.2).le
  have hr := right_mem_Icc.mpr (hy.1.trans hy.2).le
  have hy' := Ioo_subset_Icc_self hy
  have h₁ : s * F !₂[x, c] < 0 := by simpa [hz] using hm hl hy' hy.1
  have h₂ : 0 < s * F !₂[x, d] := by simpa [hz] using hm hy' hr hy.2
  exact ((hc c hl).tendsto.eventually_lt_const h₁).and
    ((hc d hr).tendsto.eventually_const_lt h₂)

abbrev OppositeSignsPersistOnHorizontalEdges := @p773_l10

theorem p773_l15 (hs : s ≠ 0) (hcd : c < d)
    (hc : ContinuousOn (fun t => s * F !₂[x, t]) (Icc c d))
    (hm : StrictMonoOn (fun t => s * F !₂[x, t]) (Icc c d))
    (he : s * F !₂[x, c] < 0 ∧ 0 < s * F !₂[x, d]) :
    ∃ t ∈ Ioo c d, F !₂[x, t] = 0 ∧ ∀ u ∈ Icc c d, F !₂[x, u] = 0 → u = t := by
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo hcd.le hc
    (show (0 : ℝ) ∈ Ioo (s * F !₂[x, c]) (s * F !₂[x, d]) from he)
  have hz : F !₂[x, t] = 0 := (mul_eq_zero.mp h).resolve_left hs
  refine ⟨t, ht, hz, fun u hu hu₀ => hm.injOn hu (Ioo_subset_Icc_self ht) ?_⟩
  simp [hu₀, hz]

abbrev UniqueVerticalRootByIntermediateValues := @p773_l15

theorem p773_l26 {u v : ℝ} (hu : u ∈ Ioo c d) (hv : v ∈ Ioo c d) :
    |u - v| < d - c :=
  abs_lt.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

abbrev OpenStripBoundsVerticalOscillation := @p773_l26

theorem p773_l25 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    {I : Set ℝ} (hI : IsOpen I)
    (hbox : ∀ t ∈ I, ∀ u ∈ Icc c d, !₂[t, u] ∈ D ∧ 0 < s * Partial F 1 !₂[t, u])
    (hφ : ∀ t ∈ I, φ t ∈ Ioo c d ∧ F !₂[t, φ t] = 0) :
    ContinuousOn φ I := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  obtain ⟨⟨hl, hr⟩, hz⟩ := hφ t ht
  obtain ⟨l, hl', hlt⟩ := exists_between
    (max_lt hl (sub_lt_self (φ t) (half_pos hε)))
  obtain ⟨r, htr, hr'⟩ := exists_between
    (lt_min hr (lt_add_of_pos_right (φ t) (half_pos hε)))
  have hsub : Icc l r ⊆ Icc c d :=
    Icc_subset_Icc ((le_max_left _ _).trans hl'.le) (hr'.le.trans (min_le_left _ _))
  have hwidth : r - l < ε := by
    linarith [(max_lt_iff.mp hl').2, (lt_min_iff.mp hr').2]
  have hm' : StrictMonoOn (fun u => s * F !₂[t, u]) (Icc l r) :=
    fun _ hu _ hv huv => (p773_l08 hD hF (hbox t ht)).2 (hsub hu) (hsub hv) huv
  have hedge := p773_l10 hD hF (fun u hu => (hbox t ht u (hsub hu)).1) hm' ⟨hlt, htr⟩ hz
  filter_upwards [hI.mem_nhds ht, hedge] with u hu he
  have hm := (p773_l08 hD hF (hbox u hu)).2
  have hv := Ioo_subset_Icc_self (hφ u hu).1
  have heq : s * F !₂[u, φ u] = 0 := by rw [(hφ u hu).2, mul_zero]
  have hlr := (hlt.trans htr).le
  have hlo : l < φ u := by
    refine lt_of_not_ge fun h => ?_
    exact (he.1.not_ge (heq.symm.le.trans
      (hm.monotoneOn hv (hsub (left_mem_Icc.mpr hlr)) h)))
  have hhi : φ u < r := by
    refine lt_of_not_ge fun h => ?_
    exact he.2.not_ge ((hm.monotoneOn (hsub (right_mem_Icc.mpr hlr)) hv h).trans heq.le)
  rw [Real.dist_eq]
  exact (p773_l26 ⟨hlo, hhi⟩ ⟨hlt, htr⟩).trans hwidth

abbrev ContinuityByNarrowerVerticalBrackets := @p773_l25

theorem p773_l17 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hab : !₂[a, b] ∈ D) (hz : F !₂[a, b] = 0) (hn : Partial F 1 !₂[a, b] ≠ 0) :
    ∃ r > 0, ∃ q > 0, ∃ φ : ℝ → ℝ,
      let I := Ioo (a - r) (a + r)
      let J := Icc (b - q) (b + q)
      a ∈ I ∧ φ a = b ∧ ContinuousOn φ I ∧
      (∀ x ∈ I, ∀ y ∈ J, !₂[x, y] ∈ D ∧ Partial F 1 !₂[x, y] ≠ 0) ∧
      (∀ x ∈ I, φ x ∈ Ioo (b - q) (b + q) ∧ F !₂[x, φ x] = 0 ∧
        ∀ y ∈ J, F !₂[x, y] = 0 → y = φ x) := by
  let s := Partial F 1 !₂[a, b]
  have hs : 0 < s * Partial F 1 !₂[a, b] := mul_self_pos.mpr hn
  obtain ⟨q, hq, hbox⟩ := p773_l05 hD hF hab hs
  have ha : a ∈ Ioo (a - q) (a + q) := ⟨sub_lt_self _ hq, lt_add_of_pos_right _ hq⟩
  have hb : b ∈ Ioo (b - q) (b + q) := ⟨sub_lt_self _ hq, lt_add_of_pos_right _ hq⟩
  have hedge := p773_l10 hD hF (fun t ht => (hbox a ha t ht).1)
    (p773_l08 hD hF (hbox a ha)).2 hb hz
  have he : ∀ᶠ t in 𝓝 a, t ∈ Ioo (a - q) (a + q) := isOpen_Ioo.mem_nhds ha
  obtain ⟨r, hr, hr'⟩ := centered (he.and hedge)
  let I := Ioo (a - r) (a + r)
  have ha' : a ∈ I := ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
  have hroot (t : ℝ) (ht : t ∈ I) := p773_l15 hn (hb.1.trans hb.2)
    (p773_l08 hD hF (hbox t (hr' t ht).1)).1
    (p773_l08 hD hF (hbox t (hr' t ht).1)).2 (hr' t ht).2
  choose! φ hφ hφ' hu using hroot
  refine ⟨r, hr, q, hq, φ, ha', (hu a ha' b (Ioo_subset_Icc_self hb) hz).symm,
    p773_l25 hD hF isOpen_Ioo (fun t ht => hbox t (hr' t ht).1)
      (fun t ht => ⟨hφ t ht, hφ' t ht⟩), ?_, fun t ht => ⟨hφ t ht, hφ' t ht, hu t ht⟩⟩
  intro x hx y hy
  obtain ⟨hmem, hpos⟩ := hbox x (hr' x hx).1 y hy
  exact ⟨hmem, right_ne_zero_of_mul hpos.ne'⟩

abbrev ContinuousImplicitBranchInACenteredRectangle := @p773_l17

end Bruckner.ElementaryRealAnalysis.Chapter12
