import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

section Normal
open InnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

def positiveNormal (r : G → ℝ) (x : G) := ‖gradient r x‖⁻¹ • gradient r x

-- With the normal pointing to increasing r, use dN rather than -dN.
-- Its normalization contributes a multiple of the gradient, perpendicular
-- to the second tangent vector.
theorem p059_l03 {r : G → ℝ} {p : G} (d : ContDiffAt ℝ 2 r p)
    (ne : fderiv ℝ r p ≠ 0) :
    ‖positiveNormal r p‖ = 1 ∧ DifferentiableAt ℝ (positiveNormal r) p ∧
    ∀ v w : G, w ∈ definition_2_2_3 r p →
      ⟪fderiv ℝ (positiveNormal r) p v,w⟫ = p058_l58 r p v w / ‖gradient r p‖ := by
  have nz : gradient r p ≠ 0 := fun e => ne (by rw [← toDual_gradient,e,map_zero])
  have hn := norm_pos_iff.mpr nz
  let L : (G →L[ℝ] ℝ) →L[ℝ] G :=
    (toDual ℝ G).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have c : ContDiffAt ℝ 1 (fderiv ℝ r) p := d.fderiv_right (by norm_num)
  have g : HasFDerivAt (gradient r) (L.comp (p058_l58 r p)) p :=
    L.hasFDerivAt.comp p (c.differentiableAt (by simp)).hasFDerivAt
  have h := ((g.differentiableAt.norm ℝ nz).inv hn.ne').hasFDerivAt.smul g
  refine ⟨by simp [positiveNormal,norm_smul,hn.ne'],h.differentiableAt,?_⟩
  intro v w hw
  change fderiv ℝ r p w = 0 at hw
  have eq : fderiv ℝ (positiveNormal r) p = _ := h.fderiv
  have E (a : G →L[ℝ] ℝ) : ⟪L a,w⟫ = a w := toDual_symm_apply
  rw [eq]
  simp [ContinuousLinearMap.smulRight_apply,inner_add_left,real_inner_smul_left,
    inner_gradient_left,hw,E,div_eq_mul_inv,mul_comm]
abbrev TangentialSecondForm := @p059_l03

end Normal
section Regular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : E → ℝ} {p : E}

def negativeRegion (r : E → ℝ) := {p | r p < 0}

private theorem regular [CompleteSpace E] (d : ContDiff ℝ ∞ r) (ne : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    p054_l25 (negativeRegion r) ∧ ∀ p, (p ∈ frontier (negativeRegion r) ↔ r p = 0) ∧
      (r p = 0 → oriented ∞ (negativeRegion r) p r) := by
  let V := {x | fderiv ℝ r x ≠ 0}
  have o : IsOpen V := isOpen_ne_fun (d.continuous_fderiv (by simp)) continuous_const
  have s : IsOpen (negativeRegion r) := isOpen_lt d.continuous continuous_const
  have cl (x) : x ∈ closure (negativeRegion r) ↔ r x ≤ 0 := by
    refine ⟨fun h => closure_minimal (fun y hy => le_of_lt hy)
      (isClosed_le d.continuous continuous_const) h,fun h => ?_⟩
    rcases h.eq_or_lt with e|e
    · have reg : p054_l20 ∞ {x | r x = 0} x r :=
        ⟨e,V,o.mem_nhds (ne x e),o,d.contDiffOn,fun _ h => ⟨h,Iff.rfl⟩⟩
      obtain ⟨v,hv⟩ := (p054_l42 reg).1
      have t : Tendsto (fun t : ℝ => x + t • (-v)) (𝓝[>] 0) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x+t • (-v)) by fun_prop).continuousWithinAt
          (x := 0) (s := Ioi 0) |>.tendsto
      exact mem_closure_of_tendsto t (hv.mono fun _ a => a.1)
    exact subset_closure e
  have B (x) : x ∈ frontier (negativeRegion r) ↔ r x = 0 := by
    rw [frontier,s.interior_eq,Set.mem_sdiff,cl]
    exact ⟨fun h => le_antisymm h.1 (not_lt.mp h.2),fun h => ⟨h.le,h.ge.not_gt⟩⟩
  have O (x) (e : r x = 0) : oriented ∞ (negativeRegion r) x r :=
    ⟨⟨(B x).mpr e,V,o.mem_nhds (ne x e),o,d.contDiffOn,fun y h => ⟨h,B y⟩⟩,
      Eventually.of_forall fun y => ⟨Iff.rfl,by rw [cl,not_le]⟩⟩
  exact ⟨⟨s,fun x h => ⟨r,O x ((B x).mp h)⟩⟩,fun x => ⟨B x,O x⟩⟩

private theorem test_iff [CompleteSpace E] (d : ContDiff ℝ ∞ r)
    (ne : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (h : r p = 0) (b : Bool) :
    definition_2_2_7 b (negativeRegion r) p ↔ curvature b r p := by
  obtain ⟨sm,B⟩ := regular d ne
  have H := (B p).2 h
  exact ⟨fun ⟨_,_,K,C⟩ => (exercise_2_2_4 K H b).mp C,fun C => ⟨sm,r,H,C⟩⟩

-- Differentiate along a line twice, retaining the ambient Hessian.
private theorem lineJets (d : ContDiff ℝ ∞ r) (p v : E) (q : ℝ → ℝ) {b : ℝ}
    (h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => r (p + t • v)) (q t) t)
    (k : HasDerivAt q b 0) :
    fderiv ℝ r p v = q 0 ∧ p058_l58 r p v v = b := by
  have L (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add p
  have e (t : ℝ) : fderiv ℝ r (p + t • v) v = q t :=
    ((d.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (L t)).unique (h t)
  refine ⟨by simpa using e 0,?_⟩
  have a : HasFDerivAt (fun x => fderiv ℝ r x v) ((p058_l58 r p).flip v) p := by
    have c : ContDiff ℝ 1 (fderiv ℝ r) := d.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    simpa [p058_l58] using
      (c.differentiable (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have A : HasFDerivAt (fun x => fderiv ℝ r x v) ((p058_l58 r p).flip v) (p+(0:ℝ) • v) :=
    by simpa using a
  have J := A.comp_hasDerivAt 0 (L 0)
  exact J.unique (k.congr_of_eventuallyEq (Eventually.of_forall e))
end Regular

section Cubic

def cubicGraph (p : ℝ × ℝ) := p.1^3 - p.2
private theorem cubicSmooth : ContDiff ℝ ∞ cubicGraph := by unfold cubicGraph; fun_prop

private theorem cubicJet (p v : ℝ × ℝ) :
    fderiv ℝ cubicGraph p v = 3*p.1^2*v.1-v.2 ∧
    p058_l58 cubicGraph p v v = 6*p.1*v.1^2 := by
  have x (t : ℝ) : HasDerivAt (fun u => p.1+u*v.1) v.1 t := by
    simpa using ((hasDerivAt_id' t).mul_const v.1).const_add p.1
  have y (t : ℝ) : HasDerivAt (fun u => p.2+u*v.2) v.2 t := by
    simpa using ((hasDerivAt_id' t).mul_const v.2).const_add p.2
  let q := fun t : ℝ => 3*(p.1+t*v.1)^2*v.1-v.2
  have d (t) : HasDerivAt (fun t : ℝ => cubicGraph (p+t • v)) (q t) t := by
    simpa [q,cubicGraph] using! ((x t).pow 3).sub (y t)
  have k : HasDerivAt q (6*p.1*v.1^2) 0 := by
    convert! ((((x 0).pow 2).const_mul 3).mul_const v.1).sub_const v.2 using 1
    norm_num; ring
  simpa [q] using lineJets cubicSmooth p v q d k

private theorem cubicRegular (p : ℝ × ℝ) (_ : cubicGraph p = 0) :
    fderiv ℝ cubicGraph p ≠ 0 := by
  intro e
  have h := (cubicJet p (0,1)).1
  simp [e] at h

-- Strict positivity is open by exercise_2_2_5_openness. On the cubic
-- every tangent direction has zero curvature at the inflection point.
theorem exercise_2_2_5 :
    let U := negativeRegion cubicGraph
    p054_l25 U ∧ definition_2_2_7 false U 0 ∧
    ∃ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ frontier U ∧ ¬ definition_2_2_7 false U p := by
  obtain ⟨sm,B⟩ := regular cubicSmooth cubicRegular
  refine ⟨sm,(test_iff cubicSmooth cubicRegular (by simp [cubicGraph]) false).mpr ?_,?_⟩
  · intro v _ _
    simp [test,(cubicJet _ _).2]
  let g (t : ℝ) := (t,t^3)
  have l : Tendsto g (𝓝[<] 0) (𝓝 0) := by
    simpa [g] using! (show Continuous g by unfold g; fun_prop).continuousWithinAt
      (x := 0) (s := Iio 0) |>.tendsto
  intro bad
  obtain ⟨t,ht,H⟩ := (eventually_mem_nhdsWithin.and (l.eventually bad)).exists
  have z : cubicGraph (g t) = 0 := sub_self _
  refine H ⟨(B _).1.mpr z,fun C => ?_⟩
  have cur := (test_iff cubicSmooth cubicRegular z false).mp C
  have h := cur (1,3*t^2) (by
    change fderiv ℝ cubicGraph (g t) _ = 0
    simp [(cubicJet _ _).1,g]) (by simp)
  simp [test,(cubicJet _ _).2,g] at h
  exact (show t < 0 from ht).not_ge (by linarith)
abbrev WeakCurvatureNotOpen := exercise_2_2_5

end Cubic

section Quartic

def planarQuartic (p : ℝ × ℝ) := p.1^4+p.2^4-1
private theorem planarSmooth : ContDiff ℝ ∞ planarQuartic := by unfold planarQuartic; fun_prop

theorem planarJet (p v : ℝ × ℝ) :
    fderiv ℝ planarQuartic p v = 4*p.1^3*v.1+4*p.2^3*v.2 ∧
    p058_l58 planarQuartic p v v = 12*p.1^2*v.1^2+12*p.2^2*v.2^2 := by
  have x (t : ℝ) : HasDerivAt (fun u => p.1+u*v.1) v.1 t := by
    simpa using ((hasDerivAt_id' t).mul_const v.1).const_add p.1
  have y (t : ℝ) : HasDerivAt (fun u => p.2+u*v.2) v.2 t := by
    simpa using ((hasDerivAt_id' t).mul_const v.2).const_add p.2
  let q := fun t : ℝ => 4*(p.1+t*v.1)^3*v.1+4*(p.2+t*v.2)^3*v.2
  have d (t) : HasDerivAt (fun t : ℝ => planarQuartic (p+t • v)) (q t) t := by
    simpa [q,planarQuartic] using! (((x t).pow 4).add ((y t).pow 4)).sub_const 1
  have k : HasDerivAt q (12*p.1^2*v.1^2+12*p.2^2*v.2^2) 0 := by
    convert! ((((x 0).pow 3).const_mul 4).mul_const v.1).add
      ((((y 0).pow 3).const_mul 4).mul_const v.2) using 1
    norm_num; ring
  simpa [q] using lineJets planarSmooth p v q d k

private theorem planarRegular (p) (e : planarQuartic p = 0) : fderiv ℝ planarQuartic p ≠ 0 := by
  intro z
  have h := (planarJet p p).1
  rw [z] at h
  change 0 = _ at h
  unfold planarQuartic at e
  linarith

private theorem planarConvex : Convex ℝ (negativeRegion planarQuartic) := by
  intro x hx y hy a b ha hb hab
  have H := (Even.strictConvexOn_pow (by decide : Even 4) (by decide)).convexOn
  have k (u v : ℝ) : (a*u+b*v)^4 ≤ a*u^4+b*v^4 :=
    H.2 (mem_univ u) (mem_univ v) ha hb hab
  change x.1^4+x.2^4-1 < 0 at hx
  change y.1^4+y.2^4-1 < 0 at hy
  change (a*x.1+b*y.1)^4+(a*x.2+b*y.2)^4-1 < 0
  rcases ha.eq_or_lt with e|e
  · subst a
    simp only [zero_add] at hab
    subst b; simpa using hy
  linarith [k x.1 y.1,k x.2 y.2,mul_neg_of_pos_of_neg e hx,mul_nonpos_of_nonneg_of_nonpos hb hy.le]

-- 60:7-8 The two coordinate axes meet the frontier at the four points
-- with one coordinate zero and the other equal to ±1.
theorem exercise_2_2_6 :
    let U := negativeRegion planarQuartic
    Convex ℝ U ∧ p058_l55 false U ∧ ¬ p058_l55 true U ∧
    ∀ p ∈ frontier U, p.1^4 + p.2^4 = 1 ∧
      (definition_2_2_7 true U p ↔ p.1 ≠ 0 ∧ p.2 ≠ 0) := by
  obtain ⟨sm,B⟩ := regular planarSmooth planarRegular
  have strict (p) (h : planarQuartic p = 0) :
      definition_2_2_7 true (negativeRegion planarQuartic) p ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rw [test_iff planarSmooth planarRegular h]
    constructor
    · intro s
      constructor
      · intro e
        have bad := s (1,0) (by
          change fderiv ℝ planarQuartic p _ = 0
          simp [(planarJet _ _).1,e]) (by simp)
        simp [test,(planarJet _ _).2,e] at bad
      intro e
      have bad := s (0,1) (by
        change fderiv ℝ planarQuartic p _ = 0
        simp [(planarJet _ _).1,e]) (by simp)
      simp [test,(planarJet _ _).2,e] at bad
    rintro ⟨hx,hy⟩ v _ hv
    change 0 < p058_l58 planarQuartic p v v
    rw [(planarJet _ _).2]
    by_cases h : v.1 = 0
    · have k : v.2 ≠ 0 := fun z => hv (Prod.ext h z)
      positivity
    positivity
  refine ⟨planarConvex,⟨⟨sm.1,planarConvex.isConnected ⟨0,by
    simp [negativeRegion,planarQuartic]⟩⟩,sm,by simp,fun p hp => ?_⟩,fun s => ?_,fun p hp => ?_⟩
  · apply (test_iff planarSmooth planarRegular ((B p).1.mp hp) false).mpr
    intro v _ _
    change 0 ≤ p058_l58 planarQuartic p v v
    rw [(planarJet _ _).2]
    positivity
  · have h : planarQuartic (1,0) = 0 := by norm_num [planarQuartic]
    exact ((strict _ h).mp (s.2.2.2 _ ((B _).1.mpr h))).2 rfl
  have h := (B p).1.mp hp
  exact ⟨sub_eq_zero.mp h,strict p h⟩
abbrev QuarticBallCurvature := exercise_2_2_6

end Quartic

section Epigraph

abbrev RealTriple := (ℝ × ℝ) × ℝ
def radialQuartic (p : RealTriple) := (p.1.1^2+p.1.2^2)^2 - p.2
private theorem radialSmooth : ContDiff ℝ ∞ radialQuartic := by unfold radialQuartic; fun_prop

theorem radialJet (p v : RealTriple) :
    fderiv ℝ radialQuartic p v =
      4*(p.1.1^2+p.1.2^2)*(p.1.1*v.1.1+p.1.2*v.1.2)-v.2 ∧
    p058_l58 radialQuartic p v v =
      8*(p.1.1*v.1.1+p.1.2*v.1.2)^2+4*(p.1.1^2+p.1.2^2)*(v.1.1^2+v.1.2^2) := by
  let X (t : ℝ) := p.1.1+t*v.1.1
  let Y (t : ℝ) := p.1.2+t*v.1.2
  have x (t) : HasDerivAt X v.1.1 t := by
    simpa [X] using ((hasDerivAt_id' t).mul_const v.1.1).const_add p.1.1
  have y (t) : HasDerivAt Y v.1.2 t := by
    simpa [Y] using ((hasDerivAt_id' t).mul_const v.1.2).const_add p.1.2
  have z (t : ℝ) : HasDerivAt (fun u => p.2+u*v.2) v.2 t := by
    simpa using ((hasDerivAt_id' t).mul_const v.2).const_add p.2
  let S (t : ℝ) := X t^2+Y t^2
  let D (t : ℝ) := X t*v.1.1+Y t*v.1.2
  have s (t) : HasDerivAt S (2*D t) t := by
    convert! ((x t).pow 2).add ((y t).pow 2) using 1
    unfold D; norm_num; ring
  have b : HasDerivAt D (v.1.1^2+v.1.2^2) 0 := by
    simpa [sq] using! ((x 0).mul_const v.1.1).add ((y 0).mul_const v.1.2)
  let q (t : ℝ) := 4*S t*D t-v.2
  have d (t) : HasDerivAt (fun t : ℝ => radialQuartic (p+t • v)) (q t) t := by
    convert! ((s t).pow 2).sub (z t) using 1
    unfold q; norm_num; ring
  have k := (((s 0).const_mul 4).mul b).sub_const v.2
  have a := lineJets radialSmooth p v q d k
  simp only [q,S,D,X,Y,zero_mul,add_zero] at a
  exact ⟨a.1,by rw [a.2]; ring⟩

private theorem radialRegular (p) (_ : radialQuartic p = 0) : fderiv ℝ radialQuartic p ≠ 0 := by
  intro e
  have h := (radialJet p (0,1)).1
  simp [e] at h

private theorem positiveSq (v : ℝ × ℝ) (h : v ≠ 0) : 0 < v.1^2+v.2^2 := by
  by_cases a : v.1 = 0
  · have b : v.2 ≠ 0 := fun e => h (Prod.ext a e)
    positivity
  positivity

-- 60:9-13 On the graph a tangent with zero horizontal part is zero.
theorem exercise_2_2_7 :
    let U := negativeRegion radialQuartic
    p054_l25 U ∧ (0 : RealTriple) ∈ frontier U ∧
    ∀ p ∈ frontier U, definition_2_2_7 false U p ∧
      (definition_2_2_7 true U p ↔ p ≠ 0) := by
  obtain ⟨sm,B⟩ := regular radialSmooth radialRegular
  refine ⟨sm,(B _).1.mpr (by simp [radialQuartic]),fun p hp => ?_⟩
  have h := (B p).1.mp hp
  rw [test_iff radialSmooth radialRegular h,test_iff radialSmooth radialRegular h]
  refine ⟨fun v _ _ => ?_,fun H e => ?_,fun ne v hv nv => ?_⟩
  · change 0 ≤ p058_l58 radialQuartic p v v
    rw [(radialJet _ _).2]
    positivity
  · subst p
    have bad := H ((1,0),0) (by
      change fderiv ℝ radialQuartic 0 _ = 0
      simp [(radialJet _ _).1]) (by simp)
    simp [test,(radialJet _ _).2] at bad
  have P := positiveSq p.1 (fun e => ne (Prod.ext e (by
    simpa [radialQuartic,e] using h)))
  change fderiv ℝ radialQuartic p v = 0 at hv
  have V := positiveSq v.1 (fun e => nv (Prod.ext e (by
    simpa [(radialJet _ _).1,e] using hv)))
  change 0 < p058_l58 radialQuartic p v v
  rw [(radialJet _ _).2]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (mul_pos (by norm_num) P) V)
abbrev RadialEpigraphCurvature := exercise_2_2_7

end Epigraph

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
