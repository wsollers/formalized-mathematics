import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Triangles

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Metric MeasureTheory Chapter02
open scoped Real
open scoped ComplexConjugate Topology
variable {U V : Set ℂ} {x y z p : ℂ} {f : ℂ → ℂ}

theorem splitSide (c : ContinuousOn f (segment ℝ x z)) (h : y ∈ segment ℝ x z) :
    side x y f + side y z f = side x z f := by
  obtain ⟨a,b,ha,hb,e,rfl⟩ := h
  have eq : a • x + b • z = Edge x z b := by
    rw [show a = 1-b by linarith]; simp [Edge,definition_3_1_12,real_smul]
  rw [eq]
  let F := fun t => f (Edge x z t) * (z-x)
  have i : IntervalIntegrable F volume 0 1 :=
    ((c.comp (show ContinuousOn (Edge x z) (Icc 0 1) by unfold Edge definition_3_1_12; fun_prop)
      (fun _ h => edgeMem h)).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have A : ∀ s t : ℝ, side (Edge x z s) (Edge x z t) f = ∫ u in s..t, F u := by
    intro s t
    have q := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) F (t-s) s
    rw [mul_zero,zero_add,mul_one,sub_add_cancel] at q
    rw [← q,← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [(edgeD _ _ u).deriv]
    have E : Edge (Edge x z s) (Edge x z t) u = Edge x z ((t-s)*u+s) := by
      unfold Edge definition_3_1_12; push_cast; ring
    dsimp [F]
    rw [E]; unfold Edge definition_3_1_12; push_cast; ring
  have e₀ : Edge x z 0 = x := by simp [Edge,definition_3_1_12]
  have e₁ : Edge x z 1 = z := by simp [Edge,definition_3_1_12]
  have q := A 0 b
  have r := A b 1
  have s := A 0 1
  rw [e₀] at q s; rw [e₁] at r s
  have k : b ∈ Icc (0:ℝ) 1 := ⟨hb,by linarith⟩
  rw [q,r,s]
  exact intervalIntegral.integral_add_adjacent_intervals
    (i.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (by simp) k))
    (i.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc k (by simp)))

-- Degenerate triples are excluded from the hypothesis, not required as extra tests.
def triangleTests (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ x y z, Triangle x y z ⊆ U → x ∉ segment ℝ y z → y ∉ segment ℝ z x →
    z ∉ segment ℝ x y → Around x y z f = 0

theorem p067_l31 (k : ContinuousOn f U) (t : triangleTests f U)
    (s : Triangle x y z ⊆ U) : side x y f + side y z f = side x z f := by
  have m : ∀ a ∈ ({x,y,z} : Set ℂ), ∀ b ∈ ({x,y,z} : Set ℂ), ContinuousOn f (segment ℝ a b) :=
    fun _ ha _ hb => k.mono ((segment_subset_convexHull ha hb).trans s)
  by_cases X : x ∈ segment ℝ y z
  · have e := splitSide (m y (by simp) z (by simp)) X
    rw [← e,p060_l04 x y]; abel
  by_cases Y : y ∈ segment ℝ z x
  · rw [segment_symm] at Y
    exact splitSide (m x (by simp) z (by simp)) Y
  by_cases Z : z ∈ segment ℝ x y
  · have e := splitSide (m x (by simp) y (by simp)) Z
    rw [← e,p060_l04 y z]; abel
  have e := t x y z s X Y Z
  unfold Around p063_l15 at e
  rw [p060_l04 z x] at e
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
abbrev RadialIncrement := @p067_l31

lemma nearTriangle (hu : IsOpen U) (h : StarConvex ℝ p U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, Triangle p x y ⊆ U := by
  obtain ⟨r,hr,m⟩ := Metric.isOpen_iff.mp hu x hx
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact exercise_3_2_14 h (((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans m)

theorem proposition_3_2_11 (hu : IsOpen U) (s : StarLike U)
    (k : ContinuousOn f U) (t : triangleTests f U) : IsExactOn f U := by
  obtain ⟨p,hp,h⟩ := s
  refine ⟨fun z => side p z f,fun z hz => ?_⟩
  let ω := fun w => ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f w)
  have cw : ∀ᶠ w in 𝓝 z, ContinuousAt ω w := by
    filter_upwards [hu.mem_nhds hz] with w hw
    exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1).continuous.continuousAt.comp
      (k.continuousAt (hu.mem_nhds hw))
  have D := HasFDerivAt.curveIntegral_segment_source' cw
  suffices H : HasFDerivAt (fun w => side p w f) (ω z) z by simpa [ω] using H.hasDerivAt
  apply (D.const_add (side p z f)).congr_of_eventuallyEq
  filter_upwards [nearTriangle hu h hz] with w hw
  rw [curveIntegral_segment,← p067_l31 k t hw]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [(edgeD _ _ u).deriv]
  simp [ω,AffineMap.lineMap_apply,Edge,definition_3_1_12,real_smul,mul_comm]
  left; congr 1; ring
abbrev StarPrimitiveCriterion := @proposition_3_2_11

theorem corollary_3_2_12 (hu : IsOpen U) (s : StarLike U) (d : DifferentiableOn ℂ f U) :
    IsExactOn f U :=
  proposition_3_2_11 hu s d.continuousOn fun _ _ _ m _ _ _ =>
    theorem_3_2_9 hu ((p027_l15 hu).mpr d) m
abbrev StarPrimitive := @corollary_3_2_12

theorem theorem_3_2_13 (hu : IsOpen U) (s : StarLike U) (d : DifferentiableOn ℂ f U)
    {A : List (ℤ × Track U)} (h : Cycle A) : Along A f = 0 :=
  exactCycle h hu (corollary_3_2_12 hu s d)
abbrev StarCauchy := @theorem_3_2_13

theorem exercise_3_2_17 {a b : ℝ} {γ : ℝ → ℂ} (h : ClosedPath γ a b)
    (s : ∀ t ∈ Icc a b, (γ t).re < ‖γ t‖) (d : DifferentiableOn ℂ f {0}ᶜ) :
    Line γ a b f = 0 := by
  let V := {z : ℂ | -z ∈ slitPlane}
  have o : IsOpen V := isOpen_slitPlane.preimage continuous_neg
  have m : MapsTo γ (Icc a b) V := by
    intro t ht
    change -γ t ∈ slitPlane
    simp only [mem_slitPlane_iff,neg_re,neg_im,neg_ne_zero]
    by_cases e : (γ t).im = 0
    · left
      have q := s t ht
      rw [← abs_re_eq_norm.mpr e] at q
      simpa using (show (γ t).re < 0 from by by_contra! a; rw [abs_of_nonneg a] at q; exact lt_irrefl _ q)
    exact .inr e
  have st : StarLike V := by
    refine ⟨-1,by simp [V],?_⟩
    intro y hy u v hu hv e
    change -(u • (-1:ℂ) + v • y) ∈ slitPlane
    simpa [neg_add,neg_smul,smul_neg,add_comm] using starConvex_one_slitPlane
      (show -y ∈ slitPlane from hy) hu hv e
  have k := d.mono (show V ⊆ {0}ᶜ from fun z hz => neg_ne_zero.mp (slitPlane_ne_zero hz))
  obtain ⟨F,D⟩ := corollary_3_2_12 o st k
  rw [theorem_3_2_3 h.1 m k.continuousOn D,h.2,sub_self]
abbrev AvoidPositiveRay := @exercise_3_2_17

theorem exercise_3_2_18 (d : Differentiable ℂ f) (i : (∫ t : ℝ in 0..1, f ((t:ℂ)^2)) = π) :
    Line (circleMap 0 1) 0 π (fun z => f (z^2)) = -2*π := by
  have k : Differentiable ℂ (fun z : ℂ => f (z^2)) := by fun_prop
  obtain ⟨F,D⟩ := k.isExactOn_univ
  obtain ⟨⟨⟨p,_⟩,_⟩,_,_⟩ := p056_l47 0 (r := 1) one_pos
  rw [theorem_3_2_3 (Pieces.sub p le_rfl Real.pi_pos (by linarith [Real.pi_pos]))
    (mapsTo_univ _ _) k.continuous.continuousOn D]
  have j (a : ℂ) : (∫ t : ℝ in 0..1, f (((t:ℂ)*a)^2)*a) = F a - F 0 := by
    have e := sidePrimitive (x := 0) (y := a) (subset_univ _)
      k.continuous.continuousOn (fun z hz => (D z hz).hasDerivWithinAt)
    simpa [side,Line,definition_3_1_3,(edgeD _ _ _).deriv,Edge,definition_3_1_12] using e
  have l := j (-1)
  have r := j 1
  simp [i] at l r
  simp [circleMap_zero]
  linear_combination r - l
abbrev UpperSemicircleEvenIntegral := @exercise_3_2_18

theorem exercise_3_2_19 (u : IsOpen U) (v : IsOpen V) (s : StarLike U) (t : StarLike V)
    (e : IsConnected (U ∩ V)) (d : DifferentiableOn ℂ f (U ∪ V))
    {A : List (ℤ × Track (U ∪ V))} (a : Cycle A) : Along A f = 0 := by
  obtain ⟨F,h⟩ := corollary_3_2_12 u s (d.mono subset_union_left)
  obtain ⟨G,k⟩ := corollary_3_2_12 v t (d.mono subset_union_right)
  obtain ⟨C,w⟩ := proposition_3_2_2 ⟨u.inter v,e⟩ (f := f)
    (F := F) (g := G) (fun z hz => h z hz.1) (fun z hz => k z hz.2)
  classical
  refine exactCycle a (u.union v) ⟨fun z => if z ∈ U then F z else G z + C, ?_⟩
  rintro z (hz|hz)
  · exact (h z hz).congr_of_eventuallyEq ((Filter.eventually_mem_set.mpr (u.mem_nhds hz)).mono fun _ hx => if_pos hx)
  · apply ((k z hz).add_const C).congr_of_eventuallyEq
    filter_upwards [v.mem_nhds hz] with x hx
    split
    · next hy => exact w x ⟨hy,hx⟩
    · rfl
abbrev GlueStars := @exercise_3_2_19

def barAlong (A : List (ℤ × Track U)) (f : ℂ → ℂ) := conj (Along A (fun z => conj (f z)))

theorem exercise_3_2_20 (hu : IsOpen U) (s : StarLike U)
    (d : DifferentiableOn ℂ (fun z => conj (f z)) U)
    {A : List (ℤ × Track U)} (a : Cycle A) : barAlong A f = 0 := by
  rw [barAlong,theorem_3_2_13 hu s d a,map_zero]
abbrev ConjugateCycle := @exercise_3_2_20

theorem remark_3_2_14 (hu : IsOpen U) (s : StarLike U) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ω : ℂ → ℂ →L[ℝ] E} (k : DifferentiableOn ℝ ω U)
    (symm : ∀ a ∈ U, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ F : ℂ → E, ∀ a ∈ U, HasFDerivAt F (ω a) a := by
  obtain ⟨p,hp,h⟩ := s
  refine ⟨fun z => curveIntegral ω (.segment p z),fun z hz => ?_⟩
  have D := HasFDerivAt.curveIntegral_segment_source' (ω := ω)
    (a := z) ((Filter.eventually_mem_set.mpr (hu.mem_nhds hz)).mono fun w hw => (k.differentiableAt (hu.mem_nhds hw)).continuousAt)
  apply (D.const_add (curveIntegral ω (.segment p z))).congr_of_eventuallyEq
  filter_upwards [nearTriangle hu h hz] with w hw
  exact ((p063_l07 p z w).1.1.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    (dω := fderiv ℝ ω) (fun a ha =>
      (k.differentiableAt (hu.mem_nhds (hw ha))).hasFDerivAt.hasFDerivWithinAt)
    (fun a ha x _ y _ => symm a (hw ha) x y)
    (p063_l07 p z w).1.2.1 (p063_l07 p z w).1.2.2.1 (p063_l07 p z w).1.2.2.2).symm
abbrev ClosedFormOnStar := @remark_3_2_14

theorem exercise_3_2_21 (hu : IsOpen U) (s : StarLike U) (d : Holomorphic f U) :
    IsExactOn f U := by
  let L := ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1
  let ω := fun z => (L (f z)).restrictScalars ℝ
  let T := ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ
  have D (a : ℂ) (ha : a ∈ U) := T.hasFDerivAt.comp a
    ((L.hasFDerivAt.comp a (d a ha).hasFDerivAt).restrictScalars ℝ)
  obtain ⟨F,k⟩ := remark_3_2_14 hu s (ω := ω)
    (fun z hz => (D z hz).differentiableAt.differentiableWithinAt) (by
      intro a ha x y
      change fderiv ℝ (T ∘ L ∘ f) a x y = fderiv ℝ (T ∘ L ∘ f) a y x
      rw [(D a ha).fderiv]
      simp [T,L,← toSpanSingleton_deriv,smul_eq_mul]; ring)
  refine ⟨F,fun z hz => ?_⟩
  have e : HasFDerivAt F (L (f z)) z := by
    rw [hasFDerivAt_iff_isLittleO]
    have W := k z hz
    rw [hasFDerivAt_iff_isLittleO] at W
    exact W
  simpa [L] using e.hasDerivAt
abbrev PotentialProofOfPrimitive := @exercise_3_2_21

theorem theorem_3_3_5 (hu : IsOpen U) (k : ContinuousOn f U) (t : triangleTests f U) :
    Holomorphic f U := by
  intro z hz
  obtain ⟨r,hr,m⟩ := Metric.isOpen_iff.mp hu z hz
  have D := proposition_3_2_11 isOpen_ball
    ⟨z,mem_ball_self hr,(convex_ball z r).starConvex (mem_ball_self hr)⟩
    (k.mono m) (fun x y w s => t x y w (s.trans m))
  exact (D.differentiableOn isOpen_ball).differentiableAt (ball_mem_nhds _ hr)
abbrev MoreraTriangles := @theorem_3_3_5

lemma allRectangles (hu : IsOpen U) (k : ContinuousOn f U)
    (h : ∀ x y, Rectangle x y ⊆ U → wedgeIntegral x y f + wedgeIntegral y x f = 0) :
    DifferentiableOn ℂ f U :=
  (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hu).mp
    ⟨fun x y hx => eq_neg_iff_add_eq_zero.mpr (h x y hx),k⟩

theorem exercise_3_3_16 (hu : IsOpen U) (k : ContinuousOn f U)
    (h : ∀ x y : ℂ, x.re < y.re → x.im < y.im → Rectangle x y ⊆ U →
      wedgeIntegral x y f + wedgeIntegral y x f = 0) :
    DifferentiableOn ℂ f U := by
  have left (x y : ℂ) (l : x.re ≤ y.re) (s : Rectangle x y ⊆ U) :
      wedgeIntegral x y f + wedgeIntegral y x f = 0 := by
    rcases l.eq_or_lt with e|e
    · simp [wedgeIntegral_add_wedgeIntegral_eq,e]
    rcases lt_trichotomy x.im y.im with j|j|j
    · exact h x y e j s
    · simp [wedgeIntegral_add_wedgeIntegral_eq,j]
    have t := h ⟨x.re,y.im⟩ ⟨y.re,x.im⟩ e j (by
      simpa only [Rectangle,uIcc_comm y.im x.im] using s)
    rw [wedgeIntegral_add_wedgeIntegral_eq] at t ⊢
    dsimp only at t
    simp only [intervalIntegral.integral_symm x.im y.im,smul_neg] at t
    linear_combination -t
  apply allRectangles hu k
  intro x y s
  rcases le_total x.re y.re with l|l
  · exact left x y l s
  rw [add_comm]
  exact left y x l (by simpa only [Rectangle,uIcc_comm y.re x.re,uIcc_comm y.im x.im] using s)
abbrev MoreraRectangles := @exercise_3_3_16

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
