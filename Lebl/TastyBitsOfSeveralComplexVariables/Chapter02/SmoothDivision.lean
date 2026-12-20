import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Tangent
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : E}

section Integral

private def firstD (F : E × ℝ → G) (z : E × ℝ) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem smoothFirst {F : E × ℝ → G} {z : E × ℝ} (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (firstD F) z := by
  have h' : ContDiffAt ℝ ∞ (fderiv ℝ F) z := h.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  exact h'.clm_comp contDiffAt_const

private theorem intStep (F : E × ℝ → G)
    (d : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F (p,t)) :
    ∀ᶠ x in 𝓝 p, HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F (y,t))
      (∫ t in (0:ℝ)..1, firstD F (x,t)) x := by
  have slice : ContinuousOn (fun t => firstD F (p,t)) (Icc 0 1) :=
    fun t ht => ((smoothFirst (d t ht)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨M,b⟩ := isCompact_Icc.exists_bound_of_continuousOn slice
  have U : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1,
      DifferentiableAt ℝ F (x,t) ∧ ContinuousAt (firstD F) (x,t) ∧
      ‖firstD F (x,t)‖ < M+1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have g := smoothFirst (d t ht)
    have l : ‖firstD F (p,t)‖ < M+1 := (b t ht).trans_lt (by linarith)
    filter_upwards [((d t ht).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp),
      (g.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp),
      g.continuousAt.norm.eventually (gt_mem_nhds l)] with z h k w
    exact ⟨h.differentiableAt one_ne_zero,k.continuousAt,w⟩
  let S := {x | ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ F (x,t) ∧
    ContinuousAt (firstD F) (x,t) ∧ ‖firstD F (x,t)‖ < M+1}
  have I (x) (hx : x ∈ S) : IntervalIntegrable (fun t => F (x,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((hx t ht).1.continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  filter_upwards [eventually_eventually_nhds.mpr U] with x hx
  have H : x ∈ S := hx.self_of_nhds
  have J : IntervalIntegrable (fun t => firstD F (x,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((H t ht).2.1.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y,t)) (F' := fun y t => firstD F (y,t))
    (bound := fun _ => M+1) (show S ∈ 𝓝 x from hx) ?_ (I x H) ?_ ?_
    intervalIntegrable_const ?_
  · rw [uIoc_of_le zero_le_one]
    exact hx.mono fun y hy => (I y hy).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact J.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t ht y hy => (hy t (Ioc_subset_Icc_self ht)).2.2.le
  rw [uIoc_of_le zero_le_one]
  refine Eventually.of_forall fun t ht y hy => ?_
  exact (hy t (Ioc_subset_Icc_self ht)).1.hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y))

-- Compactness gives a uniform derivative bound separately at each order.
theorem smoothAverage (F : E × ℝ → G)
    (d : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F (p,t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F (y,t)) p := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    obtain ⟨s,h,e⟩ := eventually_iff_exists_mem.mp (intStep F d)
    exact ⟨s,h,fun x hx => (e x hx).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_,eventually_iff_exists_mem.mp (intStep F d),
      ih (firstD F) (fun t ht => smoothFirst (d t ht))⟩

end Integral

-- Integrate along a segment whose initial point and scalar displacement
-- depend on the parameter. At p the whole segment collapses to p.
private theorem divideAlong (F : E → ℝ) (Z : E → E) (r : E → ℝ) (u : E)
    (d : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y)
    (c : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Z x)
    (b : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ r x)
    (h : Z p = p) (z : r p = 0) :
    let q (x : E) := ∫ t in (0:ℝ)..1, fderiv ℝ F (Z x + (t*r x) • u) u
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x ∧ F (Z x + r x • u) - F (Z x) = r x * q x := by
  let P (s : E × ℝ) := Z s.1 + (s.2*r s.1) • u
  let D (s : E × ℝ) := fderiv ℝ F (P s) u
  have near : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F (P (x,t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have T : ContinuousAt P (p,t) :=
      (c.self_of_nhds.continuousAt.comp continuousAt_fst).add
        ((continuousAt_snd.mul (b.self_of_nhds.continuousAt.comp continuousAt_fst)).smul
          continuousAt_const)
    exact T.eventually (by simpa [P,h,z] using d)
  intro q
  filter_upwards [near,c,b] with x hx cx bx
  have J (t) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ D (x,t) := by
    have j : ContDiffAt ℝ ∞ P (x,t) :=
      (cx.comp (x,t) contDiffAt_fst).add
        ((contDiffAt_snd.mul (bx.comp (x,t) contDiffAt_fst)).smul contDiffAt_const)
    have a : ContDiffAt ℝ ∞ (fderiv ℝ F) (P (x,t)) :=
      (hx t ht).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    exact (a.comp (x,t) j).clm_apply contDiffAt_const
  refine ⟨smoothAverage D J,?_⟩
  have I : IntervalIntegrable (fun t => r x * D (x,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (continuousAt_const.mul ((J t ht).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id))).continuousWithinAt
  have H (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => F (P (x,t))) (r x * D (x,t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have l : HasDerivAt (fun t => P (x,t)) (r x • u) t := by
      simpa [P] using! (((hasDerivAt_id' t).mul_const (r x)).smul_const u).const_add (Z x)
    simpa only [D,map_smul,smul_eq_mul] using!
      ((hx t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t l
  have m := intervalIntegral.integral_eq_sub_of_hasDerivAt H I
  rw [intervalIntegral.integral_const_mul] at m
  simpa [q,D,P] using m.symm

-- 56:13-19 The integral gives a smooth value even at x = 0.
theorem p056_l15 {f : ℝ → ℝ} (d : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y) (z : f 0 = 0) :
    let q (x : ℝ) := ∫ t in (0:ℝ)..1, deriv f (t*x)
    q 0 = deriv f 0 ∧ ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x ∧ f x = x*q x := by
  refine ⟨by simp,?_⟩
  simpa [smul_eq_mul,fderiv_apply_one_eq_deriv,z] using
    divideAlong f (fun _ => 0) id 1 d (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ => contDiffAt_id) rfl rfl
abbrev SmoothQuotientAtZero := @p056_l15

section Division
variable [CompleteSpace E] {M : Set E} {r f : E → ℝ}

omit [CompleteSpace E] in
private theorem smoothNear (h : p054_l20 ∞ M p r) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ r x := by
  obtain ⟨_,V,hV,o,d,_⟩ := h
  exact Eventually.mono hV fun x hx => d.contDiffAt (o.mem_nhds hx)

-- A smooth chart has a smooth inverse on a neighborhood, with the same
-- neighborhood working for all orders of differentiation.
private theorem inverseNear (T : OpenPartialHomeomorph E E) (m : p ∈ T.source)
    (s : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ T x)
    (d : HasFDerivAt T ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) p) :
    ∀ᶠ y in 𝓝 (T p), ContDiffAt ℝ ∞ T.symm y := by
  have u : Tendsto T.symm (𝓝 (T p)) (𝓝 p) := by
    simpa [T.left_inv m] using (T.symm.continuousAt (T.map_source m)).tendsto
  have a : ∀ᶠ x in 𝓝 p, fderiv ℝ T x ∈
      Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
    (s.self_of_nhds.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearEquiv.isOpen.eventually_mem ⟨_,d.fderiv.symm⟩)
  filter_upwards [T.open_target.mem_nhds (T.map_source m),u.eventually s,
    u.eventually a] with y hy h ⟨L,e⟩
  apply T.contDiffAt_symm hy (f₀' := L) _ h
  rw [e]
  exact (h.differentiableAt (by simp)).hasFDerivAt

-- The corrected chart has identity derivative at p. Its inverse B
-- maps the projected hyperplane into M, moving only in direction u.
theorem implicitLevelChart (h : p054_l20 ∞ M p r) (u : E) (hu : fderiv ℝ r p u = 1) :
    let Z (x : E) := x - fderiv ℝ r p (x-p) • u
    ∃ B : E → E, B p = p ∧ (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ B y) ∧
      ∀ᶠ x in 𝓝 p, B (Z x + r x • u) = x ∧ B (Z x) ∈ M ∧
        ∃ t : ℝ, B (Z x) = x + t • u := by
  obtain ⟨dr,_,r0,eq⟩ := local_data h
  let L := fderiv ℝ r p
  change L u = 1 at hu
  let A (x : E) := x + (r x - L (x-p)) • u
  let Z (x : E) := x - L (x-p) • u
  have ap : A p = p := by simp [A,r0]
  have zp : Z p = p := by simp [Z]
  have az (x) : Z x + r x • u = A x := by unfold A Z; rw [sub_smul]; abel
  have cz : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
  have ca : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ A x := by
    filter_upwards [smoothNear h] with x hx
    unfold A
    fun_prop
  have da : HasStrictFDerivAt A ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) p := by
    have hr : HasStrictFDerivAt r L p := dr.hasStrictFDerivAt (by simp)
    have dl : HasStrictFDerivAt (fun x => L (x-p)) L p := by
      simpa only [map_sub] using (L.hasStrictFDerivAt (x := p)).sub_const (L p)
    simpa [A,Pi.add_def] using! (hasStrictFDerivAt_id p (𝕜 := ℝ)).add ((hr.sub dl).smul_const u)
  let T := da.toOpenPartialHomeomorph A
  have m : p ∈ T.source := da.mem_toOpenPartialHomeomorph_source
  have tp : T p = p := ap
  have b : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ T.symm y := by
    simpa only [tp] using inverseNear T m ca da.hasFDerivAt
  have bp : T.symm p = p := by simpa only [tp] using T.left_inv m
  have B : Tendsto T.symm (𝓝 p) (𝓝 p) := by
    simpa only [bp] using b.self_of_nhds.continuousAt.tendsto
  have C : Tendsto Z (𝓝 p) (𝓝 p) := by simpa only [zp] using cz.continuous.tendsto p
  have reg : p ∈ T.target := tp ▸ T.map_source m
  refine ⟨T.symm,bp,b,?_⟩
  filter_upwards [C.eventually (T.open_target.eventually_mem reg),
    (B.comp C).eventually eq,T.open_source.eventually_mem m] with x hx ex mx
  have a : A (T.symm (Z x)) = Z x := T.right_inv hx
  refine ⟨show T.symm (Z x + r x • u) = x by rw [az]; exact T.left_inv mx,?_,?_⟩
  · apply ex.mpr
    have l := congrArg L a
    simp only [Function.comp_apply,A,Z,map_add,map_sub,map_smul,smul_eq_mul,hu,mul_one] at l ⊢
    linarith
  let y := T.symm (Z x)
  refine ⟨-L (x-p) - (r y - L (y-p)),?_⟩
  change y + (r y - L (y-p)) • u = x - L (x-p) • u at a
  change y = _
  have yx : y = x - L (x-p) • u - (r y - L (y-p)) • u := eq_sub_of_add_eq a
  rw [sub_smul,neg_smul]
  exact yx.trans (by abel)

-- 56:11-19 Flatten r in a direction u with dr(u) = 1. Projection Z
-- removes exactly the transverse coordinate in the new chart.
theorem exercise_2_2_2_b (h : p054_l20 ∞ M p r)
    (d : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (vanish : ∀ᶠ x in 𝓝 p, x ∈ M → f x = 0) :
    ∃ q : E → ℝ, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x ∧ f x = r x*q x := by
  obtain ⟨_,ne,r0,_⟩ := local_data h
  let L := fderiv ℝ r p
  have hn : L.toLinearMap ≠ 0 := fun e => ne (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨u,hu⟩ := LinearMap.surjective hn 1
  change L u = 1 at hu
  let Z (x : E) := x - L (x-p) • u
  have zp : Z p = p := by simp [Z]
  have cz : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
  obtain ⟨g,gp,b,H⟩ := implicitLevelChart h u hu
  have B : Tendsto g (𝓝 p) (𝓝 p) := by
    simpa only [gp] using b.self_of_nhds.continuousAt.tendsto
  have D : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (f ∘ g) y := by
    filter_upwards [b,B.eventually d] with y hy dy using dy.comp y hy
  have C : Tendsto Z (𝓝 p) (𝓝 p) := by simpa only [zp] using cz.continuous.tendsto p
  have Q := divideAlong (f ∘ g) Z r u D
    (Eventually.of_forall fun _ => cz.contDiffAt) (smoothNear h) zp r0
  refine ⟨fun x => ∫ t in (0:ℝ)..1, fderiv ℝ (f ∘ g) (Z x + (t*r x) • u) u,?_⟩
  filter_upwards [Q,H,(B.comp C).eventually vanish] with x hx a vx
  have l : g (Z x + r x • u) = x := a.1
  have e : f (g (Z x)) = 0 := vx a.2.1
  exact ⟨hx.1,by simpa only [Function.comp_apply,l,e,sub_zero] using hx.2⟩
abbrev SmoothDivision := @exercise_2_2_2_b

-- 56:6-10 At a common zero the product rule forces q(p) ≠ 0.
theorem exercise_2_2_2_a (h : p054_l20 ∞ M p r) (k : p054_l20 ∞ M p f) :
    ∃ q : E → ℝ, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x ∧ q x ≠ 0 ∧ f x = r x*q x := by
  obtain ⟨q,Q⟩ := exercise_2_2_2_b h (smoothNear k)
    ((local_data k).2.2.2.mono fun _ e => e.mp)
  have d := Q.self_of_nhds.1
  have ne : q p ≠ 0 := by
    intro z
    apply (local_data k).2.1
    have e : f =ᶠ[𝓝 p] r * q := Q.mono fun _ a => a.2
    rw [e.fderiv_eq,(((local_data h).1.differentiableAt (by simp)).hasFDerivAt.mul
      (d.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [z,(local_data h).2.2.1]
  exact ⟨q,(Q.and (d.continuousAt.eventually_ne ne)).mono
    fun _ a => ⟨a.1.1,a.2,a.1.2⟩⟩
abbrev NonvanishingDefinerRatio := @exercise_2_2_2_a

end Division

section PointDerivation
variable {n : ℕ}

def smoothScalars (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := fun {f g} h k =>
    (show ContDiff ℝ ∞ f from h).add (show ContDiff ℝ ∞ g from k)
  zero_mem' := show ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (0:ℝ)) from contDiff_const
  smul_mem' := fun a f h =>
    (contDiff_const (c := a)).smul (show ContDiff ℝ ∞ f from h)

private def coordVector (i : Fin n) : Fin n → ℝ := Pi.single i 1

private theorem expandVector (x : Fin n → ℝ) :
    ∑ i, x i • coordVector i = x := by
  ext j
  simp [Finset.sum_apply,coordVector,Pi.single_apply]

-- Integrate each component of the differential along the radial segment.
-- This gives a global smooth factorization, including the values at zero.
private theorem radialFactors {f : (Fin n → ℝ) → ℝ} (d : ContDiff ℝ ∞ f) :
    ∃ q : Fin n → (Fin n → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (q i)) ∧
      (∀ i, q i 0 = fderiv ℝ f 0 (coordVector i)) ∧
      ∀ x, f x = f 0 + ∑ i, x i * q i x := by
  let F (i : Fin n) (z : (Fin n → ℝ) × ℝ) := fderiv ℝ f (z.2 • z.1) (coordVector i)
  have J (i) : ContDiff ℝ ∞ (F i) := by
    have H : ContDiff ℝ ∞ (fderiv ℝ f) := d.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    exact (H.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_const
  let q (i : Fin n) (x : Fin n → ℝ) := ∫ t in (0:ℝ)..1, F i (x,t)
  refine ⟨q,fun i => contDiff_iff_contDiffAt.mpr
    (fun x => smoothAverage (F i) (fun _ _ => (J i).contDiffAt)),
    fun i => by simp [q,F],fun x => ?_⟩
  have e (t : ℝ) : (∑ i, x i * F i (x,t)) = fderiv ℝ f (t • x) x := by
    have h := congrArg (fderiv ℝ f (t • x)) (expandVector x)
    simpa [F,map_sum,map_smul] using h
  have H (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (s • x)) (∑ i, x i * F i (x,t)) t := by
    rw [e]
    have l : HasDerivAt (fun s : ℝ => s • x) x t := by simpa using (hasDerivAt_id' t).smul_const x
    exact ((d.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t l)
  have c (i : Fin n) : Continuous (fun t : ℝ => x i * F i (x,t)) :=
    continuous_const.mul ((J i).continuous.comp (continuous_const.prodMk continuous_id'))
  have I : IntervalIntegrable (fun t : ℝ => ∑ i, x i * F i (x,t)) volume 0 1 :=
    (continuous_finsetSum _ fun i _ => c i).intervalIntegrable _ _
  have R := intervalIntegral.integral_eq_sub_of_hasDerivAt H I
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t => x i * F i (x,t)) (fun i _ => (c i).intervalIntegrable _ _)] at R
  simp only [intervalIntegral.integral_const_mul,one_smul,zero_smul] at R
  rw [← sub_eq_iff_eq_add']
  exact R.symm

-- 55:89 A linear point derivation on smooth functions is evaluation
-- of the differential on a unique vector. Extend only the linear map
-- to simplify the finite sum. Leibniz is used only on smooth factors.
theorem p055_l89 (D : smoothScalars n →ₗ[ℝ] ℝ)
    (rule : ∀ f g : smoothScalars n,
      D ⟨f.val*g.val,ContDiff.mul (show ContDiff ℝ ∞ f.val from f.property)
        (show ContDiff ℝ ∞ g.val from g.property)⟩ = D f * g.val 0 + f.val 0 * D g) :
    ∃! v : Fin n → ℝ, ∀ f : smoothScalars n, D f = fderiv ℝ f.val 0 v := by
  obtain ⟨A,hA⟩ := D.exists_extend
  have E (f : smoothScalars n) : A f.val = D f := DFunLike.congr_fun hA f
  have H (f g : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      A (f*g) = A f * g 0 + f 0 * A g := by
    simpa only [← E] using rule ⟨f,hf⟩ ⟨g,hg⟩
  have one : A 1 = 0 := by
    have h := H 1 1 contDiff_const contDiff_const
    simp at h
    exact h
  let X (i : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  let v (i : Fin n) := A (X i)
  refine ⟨v,fun f => ?_,fun w hw => ?_⟩
  · obtain ⟨q,dq,q0,exp⟩ := radialFactors (show ContDiff ℝ ∞ f.val from f.property)
    have sum : f.val = f.val 0 • (1 : (Fin n → ℝ) → ℝ) +
        ∑ i, (X i : (Fin n → ℝ) → ℝ) * q i := by
      ext x
      simpa [X,Finset.sum_apply] using exp x
    rw [← E]
    calc
      A f.val = A (f.val 0 • (1 : (Fin n → ℝ) → ℝ) +
          ∑ i, (X i : (Fin n → ℝ) → ℝ) * q i) := congrArg A sum
      _ = ∑ i, v i * fderiv ℝ f.val 0 (coordVector i) := by
        rw [map_add,map_smul,one,smul_zero,zero_add,map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [H _ _ (X i).contDiff (dq i),q0,map_zero,zero_mul,add_zero]
      _ = _ := by
        simpa [map_sum,map_smul] using congrArg (fderiv ℝ f.val 0) (expandVector v)
  funext i
  have s := hw ⟨X i,show ContDiff ℝ ∞ (X i) from (X i).contDiff⟩
  rw [← E] at s
  change A (X i) = fderiv ℝ (X i) 0 w at s
  rw [ContinuousLinearMap.fderiv] at s
  exact s.symm
abbrev SmoothPointDerivations := @p055_l89

end PointDerivation

section Graph
variable {n : ℕ}

def deleteCoord (i : Fin n) (x : Fin n → ℝ) (j : {j // j ≠ i}) := x j

private def insertCoord (i : Fin n) (a : ℝ) (y : {j // j ≠ i} → ℝ) (j : Fin n) :=
  if h : j ≠ i then y ⟨j,h⟩ else a

private theorem deleteSmooth (i : Fin n) : ContDiff ℝ ∞ (deleteCoord i) := by
  apply contDiff_pi.mpr
  intro j
  unfold deleteCoord
  fun_prop

private theorem insertSmooth (i : Fin n) (a : ℝ) : ContDiff ℝ ∞ (insertCoord i a) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j ≠ i
  · simp only [insertCoord,dif_pos h]
    fun_prop
  simp only [insertCoord,dif_neg h]
  exact contDiff_const

-- 54:38-41 The pivot is a coordinate with nonzero partial derivative.
-- A graph function takes precisely the remaining coordinates as input.
theorem p054_l38 (M : Set (Fin n → ℝ)) :
    definition_2_2_1 ∞ M ↔
      ∀ p ∈ M, ∃ (i : Fin n) (g : ({j // j ≠ i} → ℝ) → ℝ),
        (∀ᶠ z in 𝓝 (deleteCoord i p), ContDiffAt ℝ ∞ g z) ∧
        ∀ᶠ x in 𝓝 p, x ∈ M ↔ x i = g (deleteCoord i x) := by
  constructor
  · intro H p hp
    obtain ⟨r,h⟩ := H p hp
    let L := fderiv ℝ r p
    have pivot : ∃ i, L (coordVector i) ≠ 0 := by
      by_contra! z
      apply (local_data h).2.1
      ext x
      change L x = 0
      simpa [map_sum,map_smul,z] using (congrArg L (expandVector x)).symm
    obtain ⟨i,hi⟩ := pivot
    let u := (L (coordVector i))⁻¹ • coordVector i
    have hu : L u = 1 := by simp [u,hi]
    let Z (x : Fin n → ℝ) := x - L (x-p) • u
    have cz : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
    let J := insertCoord i (p i)
    have cj : ContDiff ℝ ∞ J := insertSmooth i (p i)
    have e (x) : J (deleteCoord i x) = x + (p i-x i) • coordVector i := by
      ext j
      by_cases k : j = i
      · subst j; simp [J,insertCoord,coordVector]
      simp [J,insertCoord,deleteCoord,coordVector,k]
    have zz (x) : Z (J (deleteCoord i x)) = Z x := by
      rw [e]
      unfold Z
      rw [add_sub_right_comm x _ p,map_add,map_smul,smul_eq_mul,add_smul]
      have eq : ((p i-x i)*L (coordVector i)) • u = (p i-x i) • coordVector i := by
        rw [mul_smul,show L (coordVector i) • u = coordVector i by simp [u,smul_smul,hi]]
      rw [eq]
      abel
    obtain ⟨B,bp,b,R⟩ := implicitLevelChart h u hu
    let g (z) := B (Z (J z)) i
    have t : Tendsto (Z ∘ J) (𝓝 (deleteCoord i p)) (𝓝 p) := by
      have m : (Z ∘ J) (deleteCoord i p) = p := by rw [Function.comp_apply,zz]; simp [Z]
      simpa only [m] using (cz.comp cj).continuous.tendsto (deleteCoord i p)
    refine ⟨i,g,?_,?_⟩
    · filter_upwards [t.eventually b] with z hz
      exact (contDiffAt_apply ℝ ℝ i _).comp z (hz.comp z (cz.comp cj).contDiffAt)
    filter_upwards [R,(local_data h).2.2.2] with x rx ex
    have a : B (Z x + r x • u) = x := rx.1
    unfold g
    rw [zz]
    constructor
    · intro m
      rw [ex.mp m,zero_smul,add_zero] at a
      rw [a]
    intro m
    obtain ⟨c,k⟩ := rx.2.2
    change B (Z x) = x + c • u at k
    rw [k] at m
    have zero : c = 0 := by
      have a : coordVector i i = 1 := by simp [coordVector]
      simpa [u,a,hi] using m
    rw [zero,zero_smul,add_zero] at k
    exact k ▸ (show B (Z x) ∈ M from rx.2.1)
  intro H p hp
  obtain ⟨i,g,d,e⟩ := H p hp
  let r (x : Fin n → ℝ) := x i - g (deleteCoord i x)
  have b : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ r x ∧ fderiv ℝ r x ≠ 0 ∧ (x ∈ M ↔ r x = 0) := by
    filter_upwards [e,(deleteSmooth i).continuous.continuousAt.eventually d] with x hx dx
    have s : ContDiffAt ℝ ∞ r x :=
      (contDiffAt_apply ℝ ℝ i _).sub (dx.comp x (deleteSmooth i).contDiffAt)
    refine ⟨s,?_,by simpa [r,sub_eq_zero] using hx⟩
    intro z
    let l (t : ℝ) := x + t • coordVector i
    have dl : HasDerivAt l (coordVector i) 0 := by
      simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const (coordVector i)).const_add x
    have ar : r ∘ l = fun t => r x + t := by
      ext t
      have k : deleteCoord i (l t) = deleteCoord i x := by
        ext j
        simp [deleteCoord,l,coordVector,j.property]
      simp only [Function.comp_apply,r,k]
      simp [l,coordVector]
      ring
    have a : HasFDerivAt r (0 : (Fin n → ℝ) →L[ℝ] ℝ) (l 0) := by
      simpa [l,z] using (s.differentiableAt (by simp)).hasFDerivAt
    have D := a.comp_hasDerivAt 0 dl
    rw [ar] at D
    exact zero_ne_one (D.unique ((hasDerivAt_id' (0:ℝ)).const_add (r x)))
  obtain ⟨V,v,o,m⟩ := mem_nhds_iff.mp b
  exact ⟨r,hp,V,o.mem_nhds m,o,fun x hx => (v hx).1.contDiffWithinAt,fun x hx => (v hx).2⟩
abbrev LocalGraphCriterion := @p054_l38

end Graph

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
