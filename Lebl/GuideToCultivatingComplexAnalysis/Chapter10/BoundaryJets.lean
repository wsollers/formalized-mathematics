import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Flat
import Mathlib.Analysis.Calculus.FDeriv.Extend

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Filter Set Metric
open scoped Topology ContDiff
variable {U : Set ℂ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def LocalJetBounds (U : Set ℂ) (f : ℂ → E) :=
  ∀ p ∈ frontier U, ∀ n : ℕ, ∃ r > 0, ∃ M : ℝ,
    ∀ z ∈ U ∩ ball p r, ‖iteratedFDeriv ℝ n f z‖ ≤ M

lemma extendValues (o : IsOpen U) (c : Convex ℝ U) {f : ℂ → E}
    (d : ContDiffOn ℝ ∞ f U) (h : LocalJetBounds U f) :
    ∃ F, EqOn F f U ∧ ContinuousOn F (closure U) := by
  classical
  have D (x) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    (d.differentiableOn (by simp) _ hx).differentiableAt (o.mem_nhds hx)
  have lim (p) (hp : p ∈ closure U) : ∃ v, Tendsto f (𝓝[U] p) (𝓝 v) := by
    by_cases m : p ∈ U
    · exact ⟨_,d.continuousOn _ m⟩
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hp
    obtain ⟨r,a,M,k⟩ := h p ⟨hp,fun j => m (interior_subset j)⟩ 1
    have L : UniformContinuousOn f (U ∩ ball p r) := by
      apply LipschitzOnWith.uniformContinuousOn (K := ⟨|M|,abs_nonneg _⟩)
      apply (c.inter (convex_ball p r)).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun z hz => D z hz.1)
      intro z hz
      change ‖fderiv ℝ f z‖ ≤ |M|
      rw [← norm_iteratedFDeriv_one f]
      exact (k _ hz).trans (le_abs_self M)
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε e
    obtain ⟨δ,b,j⟩ := Metric.uniformContinuousOn_iff.mp L ε e
    let S := U ∩ ball p (min r (δ/2))
    refine ⟨f '' S,image_mem_map (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min a (half_pos b))))),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨i,u⟩ := lt_min_iff.mp (mem_ball.mp hx.2)
    obtain ⟨l,v⟩ := lt_min_iff.mp (mem_ball.mp hy.2)
    exact j _ ⟨hx.1,i⟩ _ ⟨hy.1,l⟩ (by linarith [dist_triangle_right x y p])
  choose! F t using lim
  refine ⟨F,fun x hx => ?_,fun x hx => ?_⟩
  · haveI := nhdsWithin_neBot_of_mem hx
    exact tendsto_nhds_unique (t x (subset_closure hx)) (d.continuousOn _ hx)
  apply Metric.continuousWithinAt_iff.mpr
  intro ε e
  obtain ⟨δ,b,j⟩ := Metric.tendsto_nhdsWithin_nhds.mp (t x hx) (ε/2) (half_pos e)
  refine ⟨δ,b,fun y hy l => ?_⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hy
  obtain ⟨z,hz,a,i⟩ := (eventually_mem_nhdsWithin.and
    (((isOpen_ball.eventually_mem (show y ∈ ball x δ from l)).filter_mono nhdsWithin_le_nhds).and
      ((t y hy).eventually (ball_mem_nhds _ (half_pos e))))).exists
  linarith [dist_triangle_right (F y) (F x) (f z),j hz a,mem_ball.mp i,
    dist_comm (F y) (f z),dist_comm (F x) (f z)]

theorem p223_l26 (o : IsOpen U) (c : Convex ℝ U) (u : U.Nonempty) {f : ℂ → E}
    (d : ContDiffOn ℝ ∞ f U) (h : LocalJetBounds U f) :
    ∃ F, EqOn F f U ∧ ContDiffOn ℝ ∞ F (closure U) := by
  obtain ⟨F,e,k⟩ := extendValues o c d h
  have v : UniqueDiffOn ℝ (closure U) := uniqueDiffOn_convex c.closure
    (u.mono (interior_maximal subset_closure o))
  have smooth (m : ℕ) : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {g G : ℂ → Y}, ContDiffOn ℝ ∞ g U → LocalJetBounds U g → EqOn G g U →
      ContinuousOn G (closure U) → ContDiffOn ℝ m G (closure U) := by
    induction m with
    | zero =>
      intro Y _ _ _ g G _ _ _ b
      exact contDiffOn_zero.mpr b
    | succ m ih =>
      intro Y _ _ _ g G a l j b
      have D : ContDiffOn ℝ ∞ (fderiv ℝ g) U := a.fderiv_of_isOpen o (by simp)
      have H : LocalJetBounds U (fderiv ℝ g) := by
        intro p hp n
        obtain ⟨r,t,M,q⟩ := l p hp (n+1)
        exact ⟨r,t,M,fun z hz => by rw [norm_iteratedFDeriv_fderiv]; exact q z hz⟩
      obtain ⟨A,i,B⟩ := extendValues o c D H
      have y (x) (hx : x ∈ U) := j.eventuallyEq_of_mem (o.mem_nhds hx)
      have w (x) (hx : x ∈ closure U) : HasFDerivWithinAt G (A x) (closure U) x := by
        apply hasFDerivWithinAt_closure_of_tendsto_fderiv
          ((a.differentiableOn (by simp)).congr (fun _ hz => j hz)) c o
          (fun z hz => (b _ hz).mono subset_closure)
        apply ((B _ hx).mono subset_closure).tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (i hz).trans (y z hz).fderiv_eq.symm
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin v]
      exact ⟨fun z hz => (w z hz).differentiableWithinAt,by simp,
        (ih D H i B).congr (fun z hz => (w z hz).fderivWithin (v _ hz))⟩
  exact ⟨F,e,contDiffOn_infty.mpr fun m => smooth m d h e k⟩
abbrev BoundedJetsExtendOnConvexClosure := @p223_l26

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
