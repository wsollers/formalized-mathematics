import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Radii
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Entire
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Complex Set Metric Filter Chapter02 Chapter03
open scoped Topology ComplexConjugate Polynomial

abbrev p208_l06 := exists_polynomial_near_of_continuousOn
abbrev RealIntervalApproximation := p208_l06

theorem p208_l11 {U : Set ℂ} (o : IsOpen U) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (d : ∀ n, DifferentiableOn ℂ (F n) U) (t : TendstoUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U :=
  t.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall d) o
abbrev UniformHolomorphicLimit := @p208_l11

-- Polynomials in the two coordinates, restricted to a compact set.
inductive XY (K : Set ℂ) : C(K,ℂ) → Prop
  | const (c : ℂ) : XY K (.const K c)
  | x : XY K ⟨fun z => (z.val.re : ℂ), by fun_prop⟩
  | y : XY K ⟨fun z => (z.val.im : ℂ), by fun_prop⟩
  | add {f g} : XY K f → XY K g → XY K (f+g)
  | mul {f g} : XY K f → XY K g → XY K (f*g)

theorem p208_l17 (K : Set ℂ) : XY K (star (ContinuousMap.restrict K (.id ℂ))) := by
  convert XY.add (XY.x (K := K)) ((XY.const (-I)).mul XY.y) using 1
  ext z; apply Complex.ext <;> simp [Complex.star_def]
abbrev ConjugationInCoordinates := p208_l17

theorem example_9_1_1 {K : Set ℂ} (k : IsCompact K) (f : C(K,ℂ)) :
    ∃ Q : ℕ → C(K,ℂ), (∀ n, XY K (Q n)) ∧
      TendstoUniformly (fun n z => Q n z) f atTop := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp k
  have h : f ∈ closure (↑(polynomialFunctions K).starClosure : Set C(K,ℂ)) := by
    change f ∈ (polynomialFunctions K).starClosure.topologicalClosure
    rw [polynomialFunctions.starClosure_topologicalClosure]; trivial
  obtain ⟨Q,q,t⟩ := mem_closure_iff_seq_limit.mp h
  refine ⟨Q,fun n => ?_,Metric.tendstoUniformly_iff.mpr fun ε e => ?_⟩
  · have m := q n
    rw [polynomialFunctions.starClosure_eq_adjoin_X] at m
    have j : XY K (ContinuousMap.restrict K (.id ℂ)) := by
      convert XY.add (XY.x (K := K)) ((XY.const I).mul XY.y) using 1
      ext z; apply Complex.ext <;> simp
    generalize Q n = g at m ⊢
    open Polynomial in
      induction m using Algebra.adjoin_induction with
      | mem g hg =>
        push _ ∈ _ at hg
        rw [star_eq_iff_star_eq,eq_comm (b := g)] at hg
        obtain (rfl|rfl) := hg <;>
          simp only [toContinuousMapOnAlgHom_apply,toContinuousMapOn_X_eq_restrict_id]
        all_goals first | exact j | exact p208_l17 K
      | algebraMap c => exact XY.const c
      | add _ _ _ _ a b => exact a.add b
      | mul _ _ _ _ a b => exact a.mul b
  filter_upwards [Metric.tendsto_nhds.mp t ε e] with n hn
  intro z
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at hn
  exact lt_of_le_of_lt ((Q n - f).norm_coe_le_norm z) hn
abbrev CoordinatePolynomialDensity := @example_9_1_1

theorem p208_l15 {P : ℕ → ℂ[X]} {f : ℂ → ℂ}
    (h : TendstoUniformlyOn (fun n z => (P n).eval z) f atTop (closedBall 0 1)) :
    DifferentiableOn ℂ f (ball 0 1) ∧ f ≠ conj := by
  have d := p208_l11 isOpen_ball (fun n => (P n).differentiableOn)
    (h.mono ball_subset_closedBall)
  refine ⟨d,?_⟩
  rintro rfl
  exact exercise_2_1_2 0 (d.differentiableAt (ball_mem_nhds _ one_pos))
abbrev NoConjugationLimitOnDisc := @p208_l15

abbrev p208_l23 := @Chapter03.theorem_3_3_1
abbrev TaylorLimitOnDisc := @p208_l23

theorem exercise_9_1_2 (P : ℂ[X]) :
    ∃ z ∈ sphere (0:ℂ) 1, 1 ≤ ‖P.eval z - 1/z‖ := by
  let g := fun z => z * P.eval z - 1
  have d : Differentiable ℂ g := (differentiable_id.mul P.differentiable).sub_const _
  obtain ⟨z,hz,m⟩ := corollary_3_3_7 (U := ball (0:ℂ) 1) Metric.isBounded_ball
    ⟨0,mem_ball_self one_pos⟩ ⟨d.differentiableOn,d.continuous.continuousOn⟩
  rw [frontier_ball _ one_ne_zero] at hz
  have a := mem_sphere_zero_iff_norm.mp hz
  have b : z ≠ 0 := norm_ne_zero_iff.mp (a.trans_ne one_ne_zero)
  refine ⟨z,hz,?_⟩
  have e : g z = z * (P.eval z - 1/z) := by unfold g; field_simp
  have w := m 0 (subset_closure (mem_ball_self one_pos))
  rw [e,norm_mul,a,one_mul] at w
  simpa [g] using w
abbrev CircleReciprocalError := exercise_9_1_2

theorem p209_l08 : ¬∃ P : ℕ → ℂ[X],
    TendstoUniformlyOn (fun n z => (P n).eval z) (fun z => 1/z) atTop (sphere 0 1) := by
  rintro ⟨P,h⟩
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h 1 one_pos).exists
  obtain ⟨z,hz,b⟩ := exercise_9_1_2 (P n)
  exact b.not_gt (by simpa [dist_eq_norm,norm_sub_rev] using hn z hz)
abbrev CircleReciprocalNotPolynomialLimit := p209_l08

theorem exercise_9_1_3 (P : ℕ → ℂ[X]) {f : ℂ → ℂ}
    (h : TendstoUniformlyOn (fun n z => (P n).eval z) f atTop (sphere 0 1)) :
    ∃ g, TendstoUniformlyOn (fun n z => (P n).eval z) g atTop (closedBall 0 1) := by
  rw [← frontier_ball (0:ℂ) one_ne_zero] at h
  obtain ⟨g,t,_⟩ := exercise_3_4_6 isOpen_ball Metric.isBounded_ball
    (fun n => ⟨(P n).differentiableOn,(P n).continuous.continuousOn⟩) h
  exact ⟨g,by rwa [closure_ball _ one_ne_zero] at t⟩
abbrev CircleToClosedDisc := @exercise_9_1_3

theorem exercise_9_1_4 (P : ℕ → ℂ[X]) {f : ℂ → ℂ}
    (h : TendstoUniformly (fun n z => (P n).eval z) f atTop) :
    ∃ N, (∀ n ≥ N, ∀ m ≥ N, ∃ c, P n - P m = Polynomial.C c) ∧
      ∃ c, ∀ z, f z = (P N).eval z + c := by
  obtain ⟨N,t⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp h 1 one_pos)
  have a (n) (hn : N ≤ n) (m) (hm : N ≤ m) : ∃ c, P n - P m = Polynomial.C c := by
    obtain ⟨c,hc⟩ := boundedConstant (M := 2) (P n - P m).differentiable (fun z => by
      rw [Polynomial.eval_sub,← dist_eq_norm]
      linarith [dist_triangle ((P n).eval z) (f z) ((P m).eval z),
        dist_comm ((P n).eval z) (f z),t n hn z,t m hm z])
    exact ⟨c,Polynomial.funext fun z => by rw [hc,Polynomial.eval_C]⟩
  refine ⟨N,a,f 0 - (P N).eval 0,fun z => ?_⟩
  apply sub_eq_iff_eq_add'.mp
  apply tendsto_nhds_unique ((h.tendsto_at z).sub_const _)
  apply ((h.tendsto_at 0).sub_const _).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨c,e⟩ := a n hn N le_rfl
  rw [← Polynomial.eval_sub,← Polynomial.eval_sub,e,Polynomial.eval_C,Polynomial.eval_C]
abbrev EntireUniformPolynomialRigidity := @exercise_9_1_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
