import Bruckner.ElementaryRealAnalysis.Chapter12.PlanarImplicitRectangle
import Bruckner.ElementaryRealAnalysis.Chapter12.ChainRules
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.Convex

/-! Theorem 12.40. First construct the graph, then use the *same*
intermediate point in both partials of the segment mean value formula.
No differentiability of the graph is assumed in this argument. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set PlanarImplicit
open scoped Topology ContDiff

variable {F : Rn 2 → ℝ} {D : Set (Rn 2)} {φ : ℝ → ℝ}
  {a b c d x y u v : ℝ}

theorem p771_l29 (hF : DifferentiableAt ℝ F !₂[x, φ x]) (hφ : HasDerivAt φ v x)
    (hz : ∀ᶠ t in 𝓝 x, F !₂[t, φ t] = 0) :
    Partial F 0 !₂[x, φ x] + Partial F 1 !₂[x, φ x] * v = 0 := by
  have h := theorem_12_34 (hasDerivAt_id' x) hφ hF
  have h₀ : HasDerivAt (fun t => F !₂[t, φ t]) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hz
  simpa only [mul_one] using h.unique h₀

abbrev DifferentiateAnAlreadyDifferentiableImplicitBranch := @p771_l29

theorem p773_l33 (hx : x ∈ Ioo a b) (hu : u ∈ Ioo a b)
    (hy : y ∈ Icc c d) (hv : v ∈ Icc c d) :
    segment ℝ (!₂[x, y] : Rn 2) !₂[u, v] ⊆
      {z : Rn 2 | z 0 ∈ Ioo a b ∧ z 1 ∈ Icc c d} := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  exact ⟨(convex_Ioo a b) hx hu hs ht hst, (convex_Icc c d) hy hv hs ht hst⟩

abbrev ChordStaysInTheImplicitRectangle := @p773_l33

theorem p774_l15 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hbox : ∀ t ∈ Ioo a b, ∀ w ∈ Icc c d, !₂[t, w] ∈ D ∧ Partial F 1 !₂[t, w] ≠ 0)
    (hx : x ∈ Ioo a b) (hu : u ∈ Ioo a b) (hy : y ∈ Icc c d) (hv : v ∈ Icc c d) :
    ∃ z ∈ segment ℝ (!₂[x, y] : Rn 2) !₂[u, v], z ∈ D ∧ Partial F 1 z ≠ 0 ∧
      F !₂[u, v] - F !₂[x, y] = Partial F 0 z * (u - x) + Partial F 1 z * (v - y) := by
  let p : Rn 2 := !₂[x, y]
  let q : Rn 2 := !₂[u, v]
  have hseg (z : Rn 2) (hz : z ∈ segment ℝ p q) : z ∈ D ∧ Partial F 1 z ≠ 0 := by
    obtain ⟨hz₁, hz₂⟩ := p773_l33 hx hu hy hv hz
    have he : (!₂[z 0, z 1] : Rn 2) = z := by
      ext i
      fin_cases i <;> rfl
    simpa only [he] using hbox _ hz₁ _ hz₂
  have he : p + (q - p) = q := by rw [add_comm, sub_add_cancel]
  have hsub : segment ℝ p (p + (q - p)) ⊆ D := by
    rw [he]
    exact fun z hz => (hseg z hz).1
  have hm := theorem_12_35 (F := F) hD hsub
    (fun z hz => hF.differentiableOn one_ne_zero z (hsub hz))
  rw [he] at hm
  obtain ⟨z, hz, _, hdiff⟩ := hm
  have hz' : z ∈ segment ℝ p q := by
    obtain ⟨s, t, hs, ht, hst, h⟩ := hz
    exact ⟨s, t, hs.le, ht.le, hst, h⟩
  exact ⟨z, hz', (hseg z hz').1, (hseg z hz').2, hdiff⟩

abbrev OneMeanValuePointForBothPartialDerivatives := @p774_l15

theorem p774_l21 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hbox : ∀ t ∈ Ioo a b, ∀ w ∈ Icc c d, !₂[t, w] ∈ D ∧ Partial F 1 !₂[t, w] ≠ 0)
    (hφ : ∀ t ∈ Ioo a b, φ t ∈ Icc c d ∧ F !₂[t, φ t] = 0)
    (hx : x ∈ Ioo a b) (hu : u ∈ Ioo a b) (hne : u ≠ x) :
    ∃ z ∈ segment ℝ (!₂[x, φ x] : Rn 2) !₂[u, φ u],
      Partial F 1 z ≠ 0 ∧
      Partial F 0 z * (u - x) + Partial F 1 z * (φ u - φ x) = 0 ∧
      (φ u - φ x) / (u - x) = -Partial F 0 z / Partial F 1 z := by
  obtain ⟨z, hz, _, hn, he⟩ := p774_l15 hD hF hbox hx hu (hφ x hx).1 (hφ u hu).1
  rw [(hφ u hu).2, (hφ x hx).2, sub_zero] at he
  refine ⟨z, hz, hn, he.symm, (div_eq_div_iff (sub_ne_zero.mpr hne) hn).mpr ?_⟩
  linarith only [he]

abbrev ImplicitSecantIsNegativeRatioAtAChordPoint := @p774_l21

theorem p774_l28 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hbox : ∀ t ∈ Ioo a b, ∀ w ∈ Icc c d, !₂[t, w] ∈ D ∧ Partial F 1 !₂[t, w] ≠ 0)
    (hφ : ∀ t ∈ Ioo a b, φ t ∈ Icc c d ∧ F !₂[t, φ t] = 0)
    (hc : ContinuousOn φ (Ioo a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt φ (-Partial F 0 !₂[x, φ x] / Partial F 1 !₂[x, φ x]) x := by
  let p : Rn 2 := !₂[x, φ x]
  let R := fun z => -Partial F 0 z / Partial F 1 z
  obtain ⟨hmem, hn⟩ := hbox x hx _ (hφ x hx).1
  have hp (i : Fin 2) : ContinuousAt (Partial F i) p :=
    (((continuousPartials_iff hD).mpr hF).2 i).continuousAt (hD.mem_nhds hmem)
  have hR : ContinuousAt R p := (hp 0).neg.div (hp 1) hn
  have hgraph : ContinuousAt (fun t => (!₂[t, φ t] : Rn 2)) x :=
    pairAt (continuousAt_id' x) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  refine hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hR ε hε
  have hball : ∀ᶠ t in 𝓝 x, (!₂[t, φ t] : Rn 2) ∈ Metric.ball p δ :=
    hgraph.tendsto.eventually_mem (Metric.ball_mem_nhds _ hδ)
  have hI : ∀ᶠ t in 𝓝 x, t ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
  have hne : ∀ᶠ t in 𝓝[≠] x, t ≠ x := self_mem_nhdsWithin
  filter_upwards [hne, (hI.and hball).filter_mono nhdsWithin_le_nhds] with t ht ht'
  obtain ⟨z, hz, _, _, he⟩ := p774_l21 hD hF hbox hφ hx ht'.1 ht
  have hz' := (convex_ball p δ).segment_subset (Metric.mem_ball_self hδ) ht'.2 hz
  rw [slope_def_field, he]
  exact hnear (Metric.mem_ball.mp hz')

abbrev ChordPointsConvergeAndGiveTheImplicitDerivative := @p774_l28

theorem p775_l04 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hbox : ∀ t ∈ Ioo a b, ∀ w ∈ Icc c d, !₂[t, w] ∈ D ∧ Partial F 1 !₂[t, w] ≠ 0)
    (hφ : ∀ t ∈ Ioo a b, φ t ∈ Icc c d ∧ F !₂[t, φ t] = 0)
    (hc : ContinuousOn φ (Ioo a b)) :
    ContDiffOn ℝ 1 φ (Ioo a b) := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) := p774_l28 hD hF hbox hφ hc ht
  have hiff : ContDiffOn ℝ 1 φ (Ioo a b) ↔
      DifferentiableOn ℝ φ (Ioo a b) ∧ ContinuousOn (deriv φ) (Ioo a b) := by
    simpa [contDiffOn_zero] using
      (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (f := φ) (n := 0)
        (isOpen_Ioo : IsOpen (Ioo a b)))
  refine hiff.mpr ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  have hg : ContinuousOn (fun t => (!₂[t, φ t] : Rn 2)) (Ioo a b) :=
    fun t ht => (pairAt (continuousAt_id' t) (hc.continuousAt
      (isOpen_Ioo.mem_nhds ht))).continuousWithinAt
  have hp (i : Fin 2) : ContinuousOn (fun t => Partial F i !₂[t, φ t]) (Ioo a b) :=
    (((continuousPartials_iff hD).mpr hF).2 i).comp hg
      (fun t ht => (hbox t ht _ (hφ t ht).1).1)
  exact ((hp 0).neg.div (hp 1) (fun t ht => (hbox t ht _ (hφ t ht).1).2)).congr
    (fun t ht => (hd t ht).deriv)

abbrev ContinuousPartialRatioGivesAContinuouslyDifferentiableBranch := @p775_l04

theorem theorem_12_40 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hab : !₂[a, b] ∈ D) (hz : F !₂[a, b] = 0) (hn : Partial F 1 !₂[a, b] ≠ 0) :
    ∃ r > 0, ∃ q > 0, ∃ φ : ℝ → ℝ,
      let I := Ioo (a - r) (a + r)
      let J := Icc (b - q) (b + q)
      a ∈ I ∧ φ a = b ∧ ContDiffOn ℝ 1 φ I ∧ SolvesPlanarEquationOn F φ I ∧
      (∀ x ∈ I, ∀ y ∈ J, !₂[x, y] ∈ D ∧ Partial F 1 !₂[x, y] ≠ 0) ∧
      ∀ x ∈ I, !₂[x, φ x] ∈ D ∧ φ x ∈ Ioo (b - q) (b + q) ∧
        HasDerivAt φ (-Partial F 0 !₂[x, φ x] / Partial F 1 !₂[x, φ x]) x ∧
        ∀ y ∈ J, F !₂[x, y] = 0 ↔ y = φ x := by
  obtain ⟨r, hr, q, hq, φ, ha, hφa, hc, hbox, hu⟩ := p773_l17 hD hF hab hz hn
  have hφ (t : ℝ) (ht : t ∈ Ioo (a - r) (a + r)) :=
    And.intro (Ioo_subset_Icc_self (hu t ht).1) (hu t ht).2.1
  refine ⟨r, hr, q, hq, φ, ha, hφa, p775_l04 hD hF hbox hφ hc,
    fun _ ht => (hu _ ht).2.1, hbox, fun t ht => ?_⟩
  refine ⟨(hbox t ht _ (hφ t ht).1).1, (hu t ht).1, p774_l28 hD hF hbox hφ hc ht,
    fun y hy => ⟨(hu t ht).2.2 y hy, ?_⟩⟩
  rintro rfl
  exact (hφ t ht).2

abbrev PlanarImplicitFunctionTheorem := @theorem_12_40

theorem p772_l12 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hab : !₂[a, b] ∈ D) (hz : F !₂[a, b] = 0) (hn : Partial F 1 !₂[a, b] ≠ 0) :
    ∃ φ : ℝ → ℝ, φ a = b ∧ ContDiffAt ℝ 1 φ a ∧ (∀ᶠ t in 𝓝 a, F !₂[t, φ t] = 0) ∧
      ∀ ψ : ℝ → ℝ, ContinuousAt ψ a → ψ a = b →
        (∀ᶠ t in 𝓝 a, F !₂[t, ψ t] = 0) → ψ =ᶠ[𝓝 a] φ := by
  obtain ⟨r, _, q, hq, φ, ha, hφa, hc, hφ, _, hu⟩ := theorem_12_40 hD hF hab hz hn
  have hI : Ioo (a - r) (a + r) ∈ 𝓝 a := isOpen_Ioo.mem_nhds ha
  refine ⟨φ, hφa, hc.contDiffAt hI, p771_l04.mp ⟨_, hI, hφ⟩, ?_⟩
  intro ψ hψ hψa he
  have hJ : Icc (b - q) (b + q) ∈ 𝓝 (ψ a) := by
    rw [hψa]
    exact Icc_mem_nhds (sub_lt_self _ hq) (lt_add_of_pos_right _ hq)
  filter_upwards [hI, hψ.tendsto.eventually_mem hJ, he] with t ht ht' he'
  exact ((hu t ht).2.2.2 (ψ t) ht').mp he'

abbrev ContinuousBranchesThroughTheSamePointAgreeLocally := @p772_l12

end Bruckner.ElementaryRealAnalysis.Chapter12
