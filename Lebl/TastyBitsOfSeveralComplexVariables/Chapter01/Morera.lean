import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Forms
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Regularity
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Complex Metric Filter MeasureTheory
open scoped Topology

private def form (g : ℂ → ℂ) (t : ℂ) := ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1 (g t)

private def edge (g : ℂ → ℂ) (a b : ℂ) :=
  ∫ᶜ t in .segment a b, form g t

-- Pull back f dzᵢ by the affine chart t ↦ t v + x. The coordinate
-- differential becomes vᵢ dt. The third edge has the opposite orientation.
def p018_l19 {n : ℕ} (f : Space n → ℂ) (v x : Space n) (a b c : ℂ) (i : Fin n) :=
  let g := fun t : ℂ => f (t • v + x)
  v i * (edge g a b + edge g b c - edge g a c)
abbrev CoordinateTriangleIntegral := @p018_l19

private lemma plane_triangle {g : ℂ → ℂ} {S : Set ℂ} (hd : DifferentiableOn ℂ g S)
    (hs : Convex ℝ S) {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    edge g a b + edge g b c = edge g a c := by
  let L := ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1
  refine hs.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    (ω := form g) (dω := fun z => (L.comp (fderivWithin ℂ g S z)).restrictScalars ℝ) ?_ ?_ ha hb hc
  · intro z hz
    exact (L.hasFDerivAt.comp_hasFDerivWithinAt z (hd z hz).hasFDerivWithinAt).restrictScalars ℝ
  · intro z _ u _ v _
    simp [L,ContinuousLinearMap.smulRightL,← derivWithin_fderivWithin,smul_eq_mul]; ring

private lemma primitive {g : ℂ → ℂ} {d : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (ball d r))
    (h : ∀ b ∈ ball d r, ∀ c ∈ ball d r, edge g d b + edge g b c = edge g d c) :
    DifferentiableAt ℂ g d := by
  have hp : IsExactOn g (ball d r) := by
    refine ⟨edge g d,fun b hb => ?_⟩
    have hc : ∀ᶠ z in 𝓝 b, ContinuousAt (form g) z := by
      filter_upwards [isOpen_ball.mem_nhds hb] with z hz
      exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1).continuous.continuousAt.comp
        (hg.continuousAt (isOpen_ball.mem_nhds hz))
    have he : HasFDerivAt (edge g b) (form g b) b :=
      HasFDerivAt.curveIntegral_segment_source' hc
    change HasFDerivAt (edge g d) (form g b) b
    refine (he.const_add (edge g d b)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hb] with c hc using (h b hb c hc).symm
  exact (hp.differentiableOn isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr))

theorem exercise_1_1_7 {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ}
    (ho : IsOpen U) (hc : ContinuousOn f U) :
    definition_1_1_2 U f ↔ ∀ (v x : Space n) (a b c : ℂ),
      MapsTo (fun t : ℂ => t • v + x) (convexHull ℝ {a,b,c}) U →
      ∀ i, p018_l19 f v x a b c i = 0 := by
  rw [exercise_1_1_6 ho]
  constructor
  · rintro ⟨_,h⟩ v x a b c hs i
    have hd := (h v x).mono (show convexHull ℝ {a,b,c} ⊆ {t : ℂ | t • v + x ∈ U} from hs)
    have e := plane_triangle hd (convex_convexHull _ _)
      (subset_convexHull ℝ _ (by simp : a ∈ ({a,b,c} : Set ℂ)))
      (subset_convexHull ℝ _ (by simp : b ∈ ({a,b,c} : Set ℂ)))
      (subset_convexHull ℝ _ (by simp : c ∈ ({a,b,c} : Set ℂ)))
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr e)
  · intro h
    refine ⟨local_of_continuous ho hc,fun v x => ?_⟩
    by_cases hv : v = 0
    · simp only [hv,smul_zero,zero_add]; exact differentiableOn_const _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    let L := fun t : ℂ => t • v + x
    have hL : Continuous L := by unfold L; fun_prop
    intro a ha
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hL).mem_nhds ha)
    apply DifferentiableAt.differentiableWithinAt
    apply primitive hr (hc.comp hL.continuousOn (show MapsTo L (ball a r) U from hs))
    intro b hb c hc'
    have sub : convexHull ℝ ({a,b,c} : Set ℂ) ⊆ ball a r :=
      convexHull_min (by simp [insert_subset_iff,hb,hc',mem_ball_self hr]) (convex_ball _ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h v x a b c (sub.trans hs) i)).resolve_left hi)
abbrev MoreraOnComplexLines := @exercise_1_1_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
