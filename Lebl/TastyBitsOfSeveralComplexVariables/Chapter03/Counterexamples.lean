import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Graphs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.AnalyticLevels
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Set Metric Filter Chapter01 Chapter02
open scoped ContDiff Topology

-- Real analyticity on a prescribed large open set is different from
-- analyticity of a germ. Missing limit points can force unique continuation.
theorem exercise_3_2_2_counterexample :
    ∃ M : Set ℝ, M.Nonempty ∧ AnalyticRegularLevel M ∧ RegularOnSubset ω M 0 ∧
      ∀ G : ℝ → ℂ, AnalyticOnNhd ℝ G univ → EqOn G 0 M → EqOn G 0 univ := by
  let r (x : ℝ) := Real.sin x⁻¹
  let M := {x : ℝ | x ≠ 0 ∧ r x = 0}
  let a (j : ℕ) := (((j:ℝ)+1)*Real.pi)⁻¹
  have m (j) : a j ∈ M := by
    refine ⟨by unfold a; positivity,?_⟩
    simpa [r,a] using Real.sin_nat_mul_pi (j+1)
  refine ⟨M,⟨_,m 0⟩,fun p hp => ?_,fun x _ =>
    ⟨0,⟨univ,univ_mem,isOpen_univ,contDiffOn_const⟩,Eventually.of_forall fun _ _ => rfl⟩,?_⟩
  · have nz : fderiv ℝ r p ≠ 0 := by
      intro z
      have t := ((hasDerivAt_inv hp.1).sin).deriv
      change deriv r p = _ at t
      rw [deriv,z] at t
      have c : Real.cos p⁻¹ ≠ 0 := by
        intro e
        have q := Real.sin_sq_add_cos_sq p⁻¹
        rw [e,show Real.sin p⁻¹ = 0 from hp.2] at q
        norm_num at q
      exact (mul_ne_zero c (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hp.1)))) t.symm
    have an : AnalyticAt ℝ r p := Real.analyticAt_sin.comp (analyticAt_id.inv hp.1)
    obtain ⟨V,s,o,v⟩ := _root_.mem_nhds_iff.mp (inter_mem
      (isOpen_compl_singleton.mem_nhds hp.1) (inter_mem an.eventually_analyticAt
        (((an.contDiffAt (n := 1)).continuousAt_fderiv one_ne_zero).eventually_ne nz)))
    exact ⟨r,hp,V,o.mem_nhds v,o,fun _ h => (s h).2.1.contDiffAt.contDiffWithinAt,
      fun _ h => ⟨(s h).2.2,fun k => k.2,fun k => ⟨(s h).1,k⟩⟩⟩
  · intro G h e
    have t : Tendsto a atTop (𝓝 0) := by
      simpa [a,mul_inv_rev,one_div,mul_comm] using
        tendsto_one_div_add_atTop_nhds_zero_nat.mul_const Real.pi⁻¹
    apply h.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ 0)
    exact mem_closure_of_tendsto t (Eventually.of_forall fun j => ⟨e (m j),(m j).1⟩)
abbrev AnalyticTraceWithUniqueGlobalExtension := exercise_3_2_2_counterexample

theorem exercise_3_2_2_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M U : Set E} {p : E} (h : Hypersurface ∞ M)
    (o : IsOpen U) (m : p ∈ M) (hp : p ∈ U) {F : E → ℂ} (d : ContDiffOn ℝ ∞ F U) :
    ∃ G, ContDiffOn ℝ ∞ G U ∧ EqOn G F (M ∩ U) ∧ ¬ EqOn F G U := by
  obtain ⟨r,hr⟩ := h p m
  obtain ⟨_,ne,_,e⟩ := local_data hr
  have ex : ∃ x ∈ U, x ∉ closure M := by
    by_contra! t
    obtain ⟨V,s,a,q⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds hp) e)
    obtain ⟨_,W,w,b,f,_⟩ := hr
    have z : r =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [a.mem_nhds q,w] with y hy wy
      by_contra ny
      obtain ⟨x,⟨vx,nx⟩,mx⟩ := mem_closure_iff_nhds.mp (t y (s hy).1) _
        (inter_mem (a.mem_nhds hy) ((f.continuousOn.continuousAt (b.mem_nhds wy)).eventually_ne ny))
      exact nx ((s vx).2.mp mx)
    exact ne (by rw [z.fderiv_eq]; simp)
  obtain ⟨x,hx,nx⟩ := ex
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds nx)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun y => F y + ofRealCLM (b y),d.add (ofRealCLM.contDiff.comp b.contDiff).contDiffOn,
    fun y hy => ?_,fun eq => ?_⟩
  · have z : r ≤ dist y x := le_of_not_gt fun t => s (mem_ball.mpr t) (subset_closure hy.1)
    simp [b.zero_of_le_dist z]
  · simpa [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)] using eq hx
abbrev SmoothFixedNeighborhoodNonuniqueness := @exercise_3_2_2_smooth

section AnalyticRepresentatives

variable {n : ℕ} {M : Set (RealSpace (n+1))} {f : RealSpace (n+1) → ℂ}
  {p : RealSpace (n+1)}

/-- A second representative on a prescribed open set exists precisely
when the trace set lies in a nontrivial analytic zero set there. -/
private lemma fixedNeighborhoodCriterion {U : Set (RealSpace (n+1))}
    {F : RealSpace (n+1) → ℂ} (analytic : ContDiffOn ℝ ω F U) (agrees : EqOn F f (M ∩ U)) :
    (∃ G, ContDiffOn ℝ ω G U ∧ EqOn G f (M ∩ U) ∧ ¬ EqOn F G U) ↔
      ∃ r : RealSpace (n+1) → ℝ, ContDiffOn ℝ ω r U ∧ EqOn r 0 (M ∩ U) ∧
        ∃ q ∈ U, r q ≠ 0 := by
  constructor
  · rintro ⟨G,analyticG,agreesG,distinct⟩
    have different : ∃ q ∈ U, F q ≠ G q := by
      by_contra! all
      exact distinct (fun q hq => all q hq)
    obtain ⟨q,hq,ne⟩ := different
    have trace (x) (hx : x ∈ M ∩ U) : (F-G) x = 0 := by
      rw [Pi.sub_apply,agrees hx,agreesG hx,sub_self]
    have difference := analytic.sub analyticG
    by_cases real : ((F-G) q).re = 0
    · refine ⟨imCLM ∘ (F-G),imCLM.contDiff.contDiffOn.comp difference (mapsTo_univ _ _),
        fun x hx => by simp [trace x hx],q,hq,?_⟩
      intro imag
      apply ne
      apply sub_eq_zero.mp
      exact Complex.ext real imag
    · exact ⟨reCLM ∘ (F-G),reCLM.contDiff.contDiffOn.comp difference (mapsTo_univ _ _),
        fun x hx => by simp [trace x hx],q,hq,real⟩
  · rintro ⟨r,analyticR,zero,q,hq,ne⟩
    refine ⟨fun x => F x + ofRealCLM (r x),
      analytic.add (ofRealCLM.contDiff.contDiffOn.comp analyticR (mapsTo_univ _ _)),
      fun x hx => by simp [agrees hx,zero hx],?_⟩
    intro same
    exact ne (by simpa using same hq)

/-- Each analytic trace has a complex family of representatives on one
fixed chart. In the transverse direction normalized by the graph equation
we can prescribe the derivative arbitrarily. Distinct prescriptions give
distinct germs at the original point. -/
lemma analyticRepresentativeFamily (graph : AnalyticGraphHypersurface M)
    (trace : RegularOnSubset ω M f) (onSurface : p ∈ M) :
    ∃ (V : Set (RealSpace (n+1))) (v : RealSpace (n+1)) (F : ℂ → RealSpace (n+1) → ℂ),
      IsOpen V ∧ p ∈ V ∧
      (∀ c : ℂ, ContDiffOn ℝ ω (F c) V ∧ EqOn (F c) f (M ∩ V) ∧
        fderiv ℝ (F c) p v = c) ∧
      (∀ c d : ℂ, c ≠ d → ¬ (F c =ᶠ[𝓝 p] F d)) ∧
      ∀ U, IsOpen U → p ∈ U → U ⊆ V → ∀ c d : ℂ, c ≠ d → ¬ EqOn (F c) (F d) U := by
  obtain ⟨G,⟨W,hW,_,analyticG⟩,same⟩ := trace p onSurface
  obtain ⟨r,_,R,hR,_,analyticR,regular⟩ := (exercise_3_1_8 M).mp graph p onSurface
  obtain ⟨V,inside,openV,center⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hW (inter_mem hR same))
  have subW : V ⊆ W := fun _ hx => (inside hx).1
  have subR : V ⊆ R := fun _ hx => (inside hx).2.1
  have normal : (fderiv ℝ r p).toLinearMap ≠ 0 := by
    intro zero
    exact (regular p (subR center)).1 (ContinuousLinearMap.ext fun y => DFunLike.congr_fun zero y)
  obtain ⟨v,unitSlope⟩ := LinearMap.surjective normal 1
  change fderiv ℝ r p v = 1 at unitSlope
  -- Subtract the old slope before adding the desired one.
  let a := fderiv ℝ G p v
  let F (c : ℂ) (x : RealSpace (n+1)) := G x + (c-a) * ofRealCLM (r x)
  have slope (c : ℂ) : fderiv ℝ (F c) p v = c := by
    have derG := ((analyticG.contDiffAt hW).differentiableAt (by simp)).hasFDerivAt
    have derR := ((analyticR.contDiffAt hR).differentiableAt (by simp)).hasFDerivAt
    have formula := derG.add (((ofRealCLM.hasFDerivAt).comp p derR).const_mul (c-a))
    change fderiv ℝ (G + (fun x => (c-a) * (ofRealCLM ∘ r) x)) p v = c
    rw [formula.fderiv]
    simp [unitSlope,a]
  have different (c d : ℂ) (ne : c ≠ d) : ¬ (F c =ᶠ[𝓝 p] F d) := by
    intro equal
    apply ne
    rw [← slope c,equal.fderiv_eq,slope d]
  refine ⟨V,v,F,openV,center,fun c => ⟨?_,?_,slope c⟩,different,?_⟩
  · exact (analyticG.mono subW).add (contDiffOn_const.mul
      (ofRealCLM.contDiff.contDiffOn.comp (analyticR.mono subR) (mapsTo_univ _ _)))
  · intro x hx
    have zero := (regular x (subR hx.2)).2.mp hx.1
    simp [F,zero,(inside hx.2).2.2 hx.1]
  · intro U openU atPoint _ c d ne equal
    apply different c d ne
    filter_upwards [openU.mem_nhds atPoint] with x hx using equal hx

/-- Exercise 3.2.2, p. 111, analytic case. Every sufficiently small fixed
neighborhood admits another representative with a distinct germ. On an
arbitrary fixed neighborhood, a nontrivial analytic equation for the
trace set is necessary and sufficient for nonuniqueness. -/
theorem exercise_3_2_2_corrected (graph : AnalyticGraphHypersurface M)
    (trace : RegularOnSubset ω M f) (onSurface : p ∈ M) :
    (∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ U, IsOpen U → p ∈ U → U ⊆ V →
      ∀ F : RealSpace (n+1) → ℂ, ContDiffOn ℝ ω F U → EqOn F f (M ∩ U) →
        ∃ G, ContDiffOn ℝ ω G U ∧ EqOn G f (M ∩ U) ∧
          ¬ (F =ᶠ[𝓝 p] G) ∧ ¬ EqOn F G U) ∧
    (∀ U, IsOpen U → p ∈ U →
      ∀ F : RealSpace (n+1) → ℂ, ContDiffOn ℝ ω F U → EqOn F f (M ∩ U) →
        ((∃ G, ContDiffOn ℝ ω G U ∧ EqOn G f (M ∩ U) ∧ ¬ EqOn F G U) ↔
          ∃ r : RealSpace (n+1) → ℝ, ContDiffOn ℝ ω r U ∧ EqOn r 0 (M ∩ U) ∧
            ∃ q ∈ U, r q ≠ 0)) := by
  refine ⟨?_,fun _ _ _ _ h e => fixedNeighborhoodCriterion h e⟩
  obtain ⟨V,v,H,openV,center,family,_,_⟩ := analyticRepresentativeFamily graph trace onSurface
  refine ⟨V,openV.mem_nhds center,openV,?_⟩
  intro U openU atPoint sub F _ _
  let c := fderiv ℝ F p v + 1
  obtain ⟨analyticH,agrees,slope⟩ := family c
  have distinct : ¬ (F =ᶠ[𝓝 p] H c) := by
    intro same
    have impossible := congrArg (fun L : RealSpace (n+1) →L[ℝ] ℂ => L v)
      (same.fderiv_eq (𝕜 := ℝ))
    change fderiv ℝ F p v = fderiv ℝ (H c) p v at impossible
    rw [slope] at impossible
    simp [c] at impossible
  refine ⟨H c,analyticH.mono sub,
    fun x hx => agrees (show x ∈ M ∩ V from ⟨hx.1,sub hx.2⟩),distinct,?_⟩
  intro equal
  apply distinct
  filter_upwards [openU.mem_nhds atPoint] with x hx using equal hx

abbrev AnalyticFixedNeighborhoodCriterion := @exercise_3_2_2_corrected

end AnalyticRepresentatives

private def patch (z : ℂ) : ℂ := if z.re < 2 then 0 else 1

private lemma patch_local {z : ℂ} (h : z.re ≠ 2) :
    patch =ᶠ[𝓝 z] fun _ => patch z := by
  rcases lt_or_gt_of_ne h with a|a
  · filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (gt_mem_nhds a)] with y hy
    simp [patch,a,show y.re < 2 from hy]
  · filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds a)] with y hy
    simp [patch,not_lt.mpr a.le,not_lt.mpr (show 2 < y.re from hy).le]

private lemma patch_diff {U : Set ℂ} (h : ∀ z ∈ U, z.re ≠ 2) :
    DifferentiableOn ℂ patch U := fun z hz =>
  ((differentiableAt_const _).congr_of_eventuallyEq (patch_local (h z hz))).differentiableWithinAt

theorem exercise_3_2_4_counterexample :
    ∃ (M U : Set ℂ) (F G : ℂ → ℂ), M.Nonempty ∧ IsOpen U ∧ M ⊆ U ∧
      SmoothCR M F ∧ DifferentiableOn ℂ F U ∧ DifferentiableOn ℂ G U ∧
      EqOn F G M ∧ ¬ EqOn F G U := by
  let M := sphere (0:ℂ) 1
  have bound (z) (hz : z ∈ M) : z.re < 2 :=
    (re_le_norm z).trans_lt (by rw [show ‖z‖ = 1 by simpa [M,mem_sphere] using hz]; norm_num)
  have s : Hypersurface ∞ M := by
    unfold M; rw [← frontier_ball _ one_ne_zero]
    exact fun x h => ⟨_,(p055_l11 x h).1⟩
  refine ⟨M,{z | z.re ≠ 2},0,patch,⟨1,by simp [M,mem_sphere]⟩,
    isOpen_compl_singleton.preimage continuous_re,fun z h => (bound z h).ne,
    holomorphic_trace s isOpen_univ (subset_univ _) (differentiableOn_const 0) contDiffOn_const,
    differentiableOn_const _,patch_diff (fun _ h => h),fun z h => by simp [patch,bound z h],?_⟩
  intro eq
  have q := eq (show (4:ℂ).re ≠ 2 by norm_num)
  norm_num [patch] at q
abbrev UnusedComponentCounterexample := exercise_3_2_4_counterexample

private lemma union_boundary {A B : Set ℂ} (a : SmoothBoundary A) (b : SmoothBoundary B)
    (s : Disjoint (closure A) (closure B)) : SmoothBoundary (A ∪ B) := by
  have left {P Q : Set ℂ} (u : SmoothBoundary P) (v : IsOpen Q)
      (sep : Disjoint (closure P) (closure Q)) (x) (h : x ∈ frontier P) :
      ∃ r, oriented ∞ (P ∪ Q) x r := by
    obtain ⟨r,⟨_,V,w,o,d,e⟩,sg⟩ := u.2 x h
    have t : (closure Q)ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds (Set.disjoint_left.mp sep (frontier_subset_closure h))
    have agree (y) (hy : y ∉ closure Q) : y ∈ frontier (P ∪ Q) ↔ y ∈ frontier P := by
      simp [frontier,closure_union,(u.1.union v).interior_eq,u.1.interior_eq,hy,
        show y ∉ Q from fun k => hy (subset_closure k)]
    refine ⟨r,⟨(agree x (mem_of_mem_nhds t)).mpr h,V ∩ (closure Q)ᶜ,inter_mem w t,
      o.inter isClosed_closure.isOpen_compl,d.mono inter_subset_left,fun y hy =>
      ⟨(e y hy.1).1,(agree y hy.2).trans (e y hy.1).2⟩⟩,?_⟩
    filter_upwards [sg,t] with y ey hy
    have ny : y ∉ closure Q := hy
    simpa [closure_union,ny,show y ∉ Q from fun k => ny (subset_closure k)] using ey
  refine ⟨a.1.union b.1,fun x hx => ?_⟩
  rcases frontier_union_subset A B hx with h|h
  · exact left a b.1 s x h.1
  rw [union_comm]
  exact left b a.1 s.symm x h.2

theorem exercise_3_2_11_a_counterexample :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), SmoothBoundary U ∧ Bornology.IsBounded U ∧
      DiffContOnCl ℂ f U ∧ (∀ z ∈ frontier U, (f z).im = 0) ∧ ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y := by
  let A := ball (0:ℂ) 1
  let B := ball (4:ℂ) 1
  have sa : SmoothBoundary A := (example_2_2_8 ℂ).2.1
  have sb : SmoothBoundary B := by
    let L := ContinuousLinearEquiv.refl ℝ ℂ
    have t : (fun z => L z + (-4:ℂ)) ⁻¹' A = B := by
      ext z; simp [A,B,L,mem_ball,dist_eq_norm_sub,sub_eq_add_neg]
    have h := (exercise_2_2_8 L (-4) 5 A true).mpr ((example_2_2_8 ℂ).2.2.2 _
      (by rw [frontier_ball _ one_ne_zero]; norm_num [mem_sphere,L]))
    rw [t] at h
    exact h.1
  have lo (z) (hz : z ∈ closure A) : z.re < 2 := by
    have q : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using closure_ball_subset_closedBall hz
    linarith [re_le_norm z]
  have hi (z) (hz : z ∈ closure B) : 2 < z.re := by
    have q : ‖z-4‖ ≤ 1 := by
      simpa [mem_closedBall,dist_eq_norm_sub] using closure_ball_subset_closedBall hz
    have e := (abs_le.mp (abs_re_le_norm (z-4))).1
    norm_num at e; linarith
  have n (z) (hz : z ∈ closure (A ∪ B)) : z.re ≠ 2 := by
    rw [closure_union] at hz
    exact hz.elim (fun h => (lo z h).ne) (fun h => (hi z h).ne')
  have d := patch_diff n
  refine ⟨A ∪ B,patch,union_boundary sa sb (Set.disjoint_left.mpr fun z x y =>
    (lo z x).not_ge (hi z y).le),isBounded_ball.union isBounded_ball,
    ⟨d.mono subset_closure,d.continuousOn⟩,fun z _ => ?_,0,Or.inl (mem_ball_self one_pos),
    4,Or.inr (mem_ball_self one_pos),by norm_num [patch]⟩
  unfold patch; split <;> simp
abbrev TwoDiscBoundaryCounterexample := exercise_3_2_11_a_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
