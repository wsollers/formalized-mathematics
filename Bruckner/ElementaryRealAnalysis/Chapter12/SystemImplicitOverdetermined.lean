import Bruckner.ElementaryRealAnalysis.Chapter12.SystemImplicitExamples

/-! Exercise 12.6.9. The four free coordinates are `w,x,y,z`; the two
dependent coordinates are `s,t`. Four rows give a rectangular derivative,
not the square Jacobian of Theorem 12.48. After choosing any two independent
rows as `F,G`, the other two must vanish along the graph they determine.
We prove necessity and sufficiency of exactly this local compatibility. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

abbrev sysFour (F G H K : Rn 4 × Rn 2 → ℝ) (p : Rn 4 × Rn 2) : Prop :=
  F p = 0 ∧ G p = 0 ∧ H p = 0 ∧ K p = 0

abbrev CommonZeroOfFourRows := sysFour

theorem exercise_12_6_9_counterexample :
    ∃ F G H K : Rn 4 × Rn 2 → ℝ,
      ContDiff ℝ 1 F ∧ ContDiff ℝ 1 G ∧ ContDiff ℝ 1 H ∧ ContDiff ℝ 1 K ∧
      sysFour F G H K (0, 0) ∧ (∀ p, sysJ F G p = 1) ∧
      ¬ (∀ᶠ x in 𝓝 (0 : Rn 4), ∃ y, sysFour F G H K (x, y)) := by
  let F (p : Rn 4 × Rn 2) := p.2 0
  let G (p : Rn 4 × Rn 2) := p.2 1
  let H (p : Rn 4 × Rn 2) := p.1 0
  let K (p : Rn 4 × Rn 2) := p.1 1
  refine ⟨F, G, H, K, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · exact (EuclideanSpace.proj 0 : Rn 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  · exact (EuclideanSpace.proj 1 : Rn 2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  · exact (EuclideanSpace.proj 0 : Rn 4 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact (EuclideanSpace.proj 1 : Rn 4 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · intro p
    have h := p782_l53 (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 1) (fun _ => 0) p
    have hF : AffineSystemRow (fun _ => 1) (fun _ => 0) (fun _ => 0) = F := by
      funext q
      simp [AffineSystemRow, p782_l06, F]
    have hG : AffineSystemRow (fun _ => 0) (fun _ => 1) (fun _ => 0) = G := by
      funext q
      simp [AffineSystemRow, p782_l06, G]
    simpa [hF, hG] using h
  · intro h
    let l : Rn 4 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hz : (fun x : Rn 4 => l x) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [h] with x hx
      obtain ⟨y, hy⟩ := hx
      exact hy.2.2.1
    have he := l.hasFDerivAt.unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Rn 4)).congr_of_eventuallyEq hz)
    have he' : (Axis (0 : Fin 4)) 0 = 0 := DFunLike.congr_fun he (Axis 0)
    simp [Axis, p713_l04, EuclideanSpace.single_apply] at he'

abbrev FullColumnRankDoesNotSolveFourEquations := exercise_12_6_9_counterexample

variable {D : Set (Rn 4 × Rn 2)} {F G H K : Rn 4 × Rn 2 → ℝ}
  {a : Rn 4} {b : Rn 2}

abbrev sysCompatible (F G H K : Rn 4 × Rn 2 → ℝ) (a : Rn 4) (b : Rn 2) : Prop :=
  ∀ᶠ p in 𝓝 (a, b), F p = 0 → G p = 0 → H p = 0 ∧ K p = 0

abbrev RemainingRowsFollowLocallyFromTheFirstTwo := sysCompatible

theorem exercise_12_6_9_necessary (hD : IsOpen D) (hp : (a, b) ∈ D)
    (hF : ContDiffOn ℝ 1 F D) (hG : ContDiffOn ℝ 1 G D)
    (hj : sysJ F G (a, b) ≠ 0) {k : Rn 4 → Rn 2}
    (hk : k a = b) (hc : ContinuousAt k a)
    (he : ∀ᶠ x in 𝓝 a, sysFour F G H K (x, k x)) : sysCompatible F G H K a b := by
  have h₀ : sysFour F G H K (a, b) := hk ▸ he.self_of_nhds
  obtain ⟨I, J, g, hI, ha, hJ, hb, _, _, _, _, hu, _, _⟩ :=
    theorem_12_48 hD hp hF hG h₀.1 h₀.2.1 hj
  have hkj : k ⁻¹' J ∈ 𝓝 a := hc.preimage_mem_nhds (hJ.mem_nhds (by rwa [hk]))
  have hrect := prod_mem_nhds (inter_mem (hI.mem_nhds ha) hkj) (hJ.mem_nhds hb)
  have he' : ∀ᶠ p in 𝓝 (a, b), sysFour F G H K (p.1, k p.1) :=
    (continuousAt_fst (p := (a,b))).eventually (p := fun x => sysFour F G H K (x, k x)) he
  unfold sysCompatible
  filter_upwards [hrect, he'] with p h₁ h₂
  intro hf hg
  have eq₁ := (hu p.1 h₁.1.1 p.2 h₁.2).mp ⟨hf, hg⟩
  have eq₂ := (hu p.1 h₁.1.1 (k p.1) h₁.1.2).mp ⟨h₂.1, h₂.2.1⟩
  rw [eq₂.symm.trans eq₁] at h₂
  exact h₂.2.2

abbrev EveryContinuousFourRowBranchForcesCompatibility := @exercise_12_6_9_necessary

private theorem extraRowChain {g : Rn 4 → Rn 2} {x : Rn 4}
    (hH : DifferentiableAt ℝ H (x, g x)) (hg : DifferentiableAt ℝ g x)
    (hz : ∀ᶠ t in 𝓝 x, H (t, g t) = 0) (i : Fin 4) :
    fderiv ℝ H (x, g x) (Axis i, fderiv ℝ g x (Axis i)) = 0 := by
  have h := hH.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hg.hasFDerivAt)
  have he := h.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hz)
  exact DFunLike.congr_fun he (Axis i)

theorem exercise_12_6_9_corrected (hD : IsOpen D) (hp : (a, b) ∈ D)
    (hF : ContDiffOn ℝ 1 F D) (hG : ContDiffOn ℝ 1 G D)
    (hH : ContDiffOn ℝ 1 H D) (hK : ContDiffOn ℝ 1 K D)
    (hz : sysFour F G H K (a, b)) (hj : sysJ F G (a, b) ≠ 0)
    (hc : sysCompatible F G H K a b) :
    ∃ (I : Set (Rn 4)) (J : Set (Rn 2)) (g : Rn 4 → Rn 2),
      IsOpen I ∧ a ∈ I ∧ IsOpen J ∧ b ∈ J ∧ I ×ˢ J ⊆ D ∧
      g a = b ∧ MapsTo g I J ∧ ContDiffOn ℝ 1 g I ∧
      (∀ x ∈ I, ∀ y ∈ J, sysFour F G H K (x, y) ↔ g x = y) ∧
      (∀ i j, ContinuousOn (Partial (fun t => g t j) i) I) ∧
      ∀ x ∈ I, sysJ F G (x, g x) ≠ 0 ∧ ∀ i,
        sysPairPartials F G g x i ∧
        fderiv ℝ H (x, g x) (Axis i, fderiv ℝ g x (Axis i)) = 0 ∧
        fderiv ℝ K (x, g x) (Axis i, fderiv ℝ g x (Axis i)) = 0 := by
  have hw : D ∩ {p | F p = 0 → G p = 0 → H p = 0 ∧ K p = 0} ∈ 𝓝 (a, b) :=
    inter_mem (hD.mem_nhds hp) hc
  obtain ⟨W, hsub, hW, hpW⟩ := mem_nhds_iff.mp hw
  have hwD : W ⊆ D := hsub.trans inter_subset_left
  obtain ⟨I, J, g, hI, ha, hJ, hb, hs, hga, hgj, hgc, hu, hcont, hd⟩ :=
    theorem_12_48 hW hpW (hF.mono hwD) (hG.mono hwD) hz.1 hz.2.1 hj
  have he (x) (hx : x ∈ I) (y) (hy : y ∈ J) : sysFour F G H K (x, y) ↔ g x = y := by
    rw [← hu x hx y hy]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    exact (hsub (hs (show (x, y) ∈ I ×ˢ J from ⟨hx, hy⟩))).2 h.1 h.2
  refine ⟨I, J, g, hI, ha, hJ, hb, hs.trans hwD, hga, hgj, hgc, he, hcont, ?_⟩
  intro x hx
  have hpx := hwD (hs (show (x, g x) ∈ I ×ˢ J from ⟨hx, hgj hx⟩))
  have dg := (hgc.contDiffAt (hI.mem_nhds hx)).differentiableAt_one
  have he' : ∀ᶠ t in 𝓝 x, sysFour F G H K (t, g t) := by
    filter_upwards [hI.mem_nhds hx] with t ht
    exact (he t ht (g t) (hgj ht)).mpr rfl
  exact ⟨(hd x hx).1, fun i => ⟨(hd x hx).2 i,
    extraRowChain (hH.contDiffAt (hD.mem_nhds hpx)).differentiableAt_one dg
      (he'.mono fun _ h => h.2.2.1) i,
    extraRowChain (hK.contDiffAt (hD.mem_nhds hpx)).differentiableAt_one dg
      (he'.mono fun _ h => h.2.2.2) i⟩⟩

abbrev FourCompatibleRowsGiveTwoFunctionsAndEightPartials := @exercise_12_6_9_corrected

theorem exercise_12_6_9_criterion (hD : IsOpen D) (hp : (a, b) ∈ D)
    (hF : ContDiffOn ℝ 1 F D) (hG : ContDiffOn ℝ 1 G D)
    (hH : ContDiffOn ℝ 1 H D) (hK : ContDiffOn ℝ 1 K D)
    (hz : sysFour F G H K (a, b)) (hj : sysJ F G (a, b) ≠ 0) :
    sysCompatible F G H K a b ↔
    ∃ g : Rn 4 → Rn 2, g a = b ∧ ContinuousAt g a ∧
      ∀ᶠ x in 𝓝 a, sysFour F G H K (x, g x) := by
  constructor
  · intro h
    obtain ⟨I, J, g, hI, ha, _, _, _, hga, hm, hc, he, _, _⟩ :=
      exercise_12_6_9_corrected hD hp hF hG hH hK hz hj h
    refine ⟨g, hga, (hc.contDiffAt (hI.mem_nhds ha)).continuousAt, ?_⟩
    filter_upwards [hI.mem_nhds ha] with x hx
    exact (he x hx (g x) (hm hx)).mpr rfl
  · rintro ⟨g, hga, hc, he⟩
    exact exercise_12_6_9_necessary hD hp hF hG hj hga hc he

abbrev FourRowSolvabilityExactlyWhenTheRemainingRowsAgree := @exercise_12_6_9_criterion

end Bruckner.ElementaryRealAnalysis.Chapter12
