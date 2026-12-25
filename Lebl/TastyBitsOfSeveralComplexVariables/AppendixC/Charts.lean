import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.DiscreteSubset
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Interval

abbrev R (k : ℕ) := Fin k → ℝ

theorem p216_l12 (f : ℝ → ℂ) (a b : ℝ) (h : ∀ t ∈ [[a,b]], ContDiffAt ℝ ∞ f t) :
    (∫ t in a..b, deriv f t) = (-1 : ℂ) * f a + 1 * f b := by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t ht => (h t ht).differentiableAt (by simp))]
  · simp only [neg_one_mul, one_mul]; abel
  apply ContinuousOn.intervalIntegrable
  intro t ht
  exact (((h t ht).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := (1 : ℝ)))).continuousWithinAt
abbrev IntervalStokes := p216_l12

theorem p216_l22 {a b : ℝ} (h : a < b) : frontier (Icc a b) = {a,b} :=
  frontier_Icc h.le
abbrev SegmentBoundary := @p216_l22

def p216_l27 (k : ℕ) : Set (R (k+1)) := {x | 0 ≤ x (Fin.last k)}
abbrev Upper := p216_l27
def p216_l29 (k : ℕ) : Set (R (k+1)) := {x | x (Fin.last k) = 0}
abbrev Wall := p216_l29

-- Full charts are the interior case. A terminal chart on a curve uses the other ray.
inductive Model : ℕ → Type
  | full (k) : Model k
  | upper (k) : Model (k+1)
  | terminal : Model 1

def Model.region : {k : ℕ} → Model k → Set (R k)
  | _, .full _ => univ
  | _, .upper k => Upper k
  | _, .terminal => {x | x 0 ≤ 0}

variable {k n : ℕ} {M : Set (R n)}

structure p217_l03 (M : Set (R n)) (k : ℕ) where
  model : Model k
  V : Set (R k)
  W : Set (R n)
  openV : IsOpen V
  openW : IsOpen W
  φ : R k → R n
  back : R n → R k
  into : MapsTo φ (V ∩ model.region) (M ∩ W)
  onto : MapsTo back (M ∩ W) (V ∩ model.region)
  left : LeftInvOn back φ (V ∩ model.region)
  right : RightInvOn back φ (M ∩ W)
  smooth : ∀ x ∈ V ∩ model.region, ContDiffAt ℝ ∞ φ x
  rank : ∀ x ∈ V ∩ model.region, Injective (fderiv ℝ φ x)
  backCont : ContinuousOn back (M ∩ W)
abbrev Patch := @p217_l03

def definition_C_1 (M : Set (R n)) (k : ℕ) : Prop :=
  ∀ p ∈ M, ∃ c : Patch M k, p ∈ c.W
abbrev EmbeddedWithBoundary := @definition_C_1

variable (c d : Patch M k)

def source (c : Patch M k) := c.V ∩ c.model.region

def p217_l04 (M : Set (R n)) (k : ℕ) :=
  {p ∈ M | ∃ c : Patch M k, p ∈ c.W ∧ source c ∉ 𝓝 (c.back p)}
abbrev Boundary := @p217_l04

def p217_l05 (M : Set (R n)) (k : ℕ) :=
  EmbeddedWithBoundary M k ∧ Boundary M k = ∅
abbrev Embedded := @p217_l05

theorem p217_l08 : c.φ '' source c = M ∩ c.W := by
  refine Subset.antisymm c.into.image_subset ?_
  exact fun p hp => ⟨c.back p, c.onto hp, c.right hp⟩
abbrev PatchImage := @p217_l08

def p217_l36 : source c ≃ₜ (M ∩ c.W : Set (R n)) where
  toFun x := ⟨c.φ x, c.into x.2⟩
  invFun y := ⟨c.back y, c.onto y.2⟩
  left_inv x := Subtype.ext (c.left x.2)
  right_inv y := Subtype.ext (c.right y.2)
  continuous_toFun := (show ContinuousOn c.φ (source c) from
    fun x hx => (c.smooth x hx).continuousAt.continuousWithinAt).restrict.subtype_mk _
  continuous_invFun := c.backCont.restrict.subtype_mk _
abbrev ParametrizationHomeomorph := @p217_l36

theorem p216_l36 : IsOpenMap (fun x : source c => (⟨c.φ x,(c.into x.2).1⟩ : M)) := by
  intro V ho
  obtain ⟨W,hw,e⟩ := isOpen_induced_iff.mp ((p217_l36 c).isOpenMap V ho)
  have eq : (fun x : source c => (⟨c.φ x,(c.into x.2).1⟩ : M)) '' V =
      ((↑) : M → R n) ⁻¹' (c.W ∩ W) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(c.into x.2).2,?_⟩
      change p217_l36 c x ∈ Subtype.val ⁻¹' W
      rw [e]; exact mem_image_of_mem _ hx
    rintro ⟨w,h⟩
    have hp : (⟨p.val,p.2,w⟩ : (M ∩ c.W : Set (R n))) ∈ Subtype.val ⁻¹' W := h
    rw [e] at hp
    obtain ⟨x,hx,he⟩ := hp
    have eq := congrArg Subtype.val he
    exact ⟨x,hx,Subtype.ext eq⟩
  rw [eq]
  exact (c.openW.inter hw).preimage continuous_subtype_val
abbrev RelativelyOpenParametrization := @p216_l36

def p217_l42 := (p217_l36 c).symm
abbrev InverseChart := @p217_l42

theorem p217_l38 {x : R (k+1)} (hx : x ∈ Upper k) :
    Upper k ∈ 𝓝 x ↔ x ∉ Wall k := by
  change _ ↔ ¬ x (Fin.last k) = 0
  constructor
  · intro h he
    let g : ℝ → R (k+1) := fun t i => x i + t
    have hg : Tendsto g (𝓝[<] 0) (𝓝 x) := by
      have cg : Continuous g := by unfold g; fun_prop
      simpa [ContinuousWithinAt,g] using (cg.continuousWithinAt (x := 0) (s := Iio 0))
    obtain ⟨t,ht,ht'⟩ := ((hg.eventually h).and self_mem_nhdsWithin).exists
    exact (not_le.mpr (show t < 0 from ht')) (by simpa [g,Upper,p216_l27,he] using ht)
  intro h
  exact mem_of_superset ((isOpen_lt continuous_const (continuous_apply (Fin.last k))).mem_nhds
    (show 0 < x (Fin.last k) from lt_of_le_of_ne hx (Ne.symm h)))
    (fun y hy => show 0 ≤ y (Fin.last k) from le_of_lt hy)
abbrev UpperInterior := @p217_l38

def p218_l10 := source c ∩ (c.φ ⁻¹' (M ∩ d.W))
abbrev Overlap := @p218_l10
def p218_l12 := d.back ∘ c.φ
abbrev Transition := @p218_l12

-- Project to k coordinates by a left inverse of the immersion's differential,
-- then invert the projected map on an ambient open neighborhood.
theorem inverse_extension {x : R k} (hx : x ∈ source c) :
    ∃ g : R n → R k, ContDiffAt ℝ ∞ g (c.φ x) ∧
      g =ᶠ[𝓝[M ∩ c.W] (c.φ x)] c.back := by
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := fderiv ℝ c.φ x) (c.rank x hx)
  have h := c.smooth x hx
  have s : ContDiffAt ℝ ∞ (L ∘ c.φ) x := L.contDiff.contDiffAt.comp x h
  have e : L.comp (fderiv ℝ c.φ x) = (ContinuousLinearEquiv.refl ℝ (R k) : R k →L[ℝ] R k) :=
    ContinuousLinearMap.ext hL
  have a := L.hasFDerivAt.comp x (h.differentiableAt (by simp)).hasFDerivAt
  rw [e] at a
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨s.localInverse a nz ∘ L, (s.to_localInverse a nz).comp (c.φ x) (L.contDiff.contDiffAt (x := c.φ x)), ?_⟩
  have t : Tendsto c.back (𝓝[M ∩ c.W] (c.φ x)) (𝓝 x) := by
    simpa [ContinuousWithinAt,c.left hx] using c.backCont (c.φ x) (c.into hx)
  filter_upwards [t.eventually (s.hasStrictFDerivAt' a nz).eventually_left_inverse,
    self_mem_nhdsWithin] with y hy hm
  change s.localInverse a nz (L (c.φ (c.back y))) = c.back y at hy
  rw [c.right hm] at hy
  exact hy

theorem p218_l35 : ContDiffOn ℝ ∞ (Transition c d) (Overlap c d) := by
  intro x hx
  have h := d.onto hx.2
  obtain ⟨g,sg,eg⟩ := inverse_extension d h
  rw [d.right hx.2] at sg eg
  apply (sg.comp x (c.smooth x hx.1)).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hx
  have t : Tendsto c.φ (𝓝[Overlap c d] x) (𝓝[M ∩ d.W] (c.φ x)) :=
    ((c.smooth x hx.1).continuousAt.continuousWithinAt).tendsto_nhdsWithin
      (fun _ ha => ha.2)
  exact eg.symm.comp_tendsto t
abbrev SmoothTransition := @p218_l35

theorem transfer_interior {p : R n} (hc : p ∈ M ∩ c.W) (hd : p ∈ M ∩ d.W)
    (hi : source c ∈ 𝓝 (c.back p)) : source d ∈ 𝓝 (d.back p) := by
  let x := c.back p
  have hx : x ∈ source c := c.onto hc
  have ex : c.φ x = p := c.right hc
  have ho : Overlap c d ∈ 𝓝 x := by
    have t := (c.smooth x hx).continuousAt.preimage_mem_nhds
      (d.openW.mem_nhds (show c.φ x ∈ d.W by rw [ex]; exact hd.2))
    exact mem_of_superset (inter_mem hi t) (fun z hz => ⟨hz.1,(c.into hz.1).1,hz.2⟩)
  let T := Transition c d
  have eT : T x = d.back p := by change d.back (c.φ x) = _; rw [ex]
  have s : ContDiffAt ℝ ∞ T x := (p218_l35 c d).contDiffAt ho
  have sd := d.smooth (T x) (by rw [eT]; exact d.onto hd)
  have same : d.φ ∘ T =ᶠ[𝓝 x] c.φ := by
    filter_upwards [ho] with y hy using d.right hy.2
  have eq := (sd.differentiableAt (by simp)).hasFDerivAt.comp x
    (s.differentiableAt (by simp)).hasFDerivAt
  have de := (eq.congr_of_eventuallyEq same.symm).fderiv
  have inj : Injective (fderiv ℝ T x) := by
    intro a b hab
    apply c.rank _ hx
    rw [de]; simp only [ContinuousLinearMap.comp_apply,hab]
  have surj : (fderiv ℝ T x).range = ⊤ :=
    LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
      (f := (fderiv ℝ T x).toLinearMap)).mp inj)
  rw [← eT, ← (s.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj surj]
  rw [Filter.mem_map]
  exact mem_of_superset ho (fun z hz => d.onto hz.2)

theorem boundary_in_chart {x : R k} (hx : x ∈ source c) :
    c.φ x ∈ Boundary M k ↔ source c ∉ 𝓝 x := by
  constructor
  · rintro ⟨hp,d,hd,hn⟩ hi
    exact hn (transfer_interior c d (c.into hx) ⟨hp,hd⟩ (by rw [c.left hx]; exact hi))
  intro hn
  exact ⟨(c.into hx).1,c,(c.into hx).2,by rw [c.left hx]; exact hn⟩

def fullPatch (U : Set (R n)) (ho : IsOpen U) : Patch U n where
  model := .full n
  V := U
  W := univ
  openV := ho
  openW := isOpen_univ
  φ := id
  back := id
  into := fun _ h => h
  onto := fun _ h => h
  left := fun _ _ => rfl
  right := fun _ _ => rfl
  smooth := fun _ _ => contDiffAt_id
  rank := by intro x _; simp [fderiv_id, Function.injective_id]
  backCont := continuousOn_id

theorem p217_l08_equal (n : ℕ) :
    let c := fullPatch (univ : Set (R n)) isOpen_univ
    c.φ '' source c = c.W := by
  intro c
  rw [p217_l08,univ_inter]
abbrev PatchCanFillNeighborhood := p217_l08_equal

/-- At a chart point the ambient neighborhood can fit inside M exactly
in full dimension away from the boundary. -/
lemma ambient_neighborhood_iff (c : Patch M k) {x : R k} (hx : x ∈ source c) :
    M ∈ 𝓝 (c.φ x) ↔ k = n ∧ source c ∈ 𝓝 x := by
  have smooth := c.smooth x hx
  constructor
  · intro neighborhood
    have window := inter_mem neighborhood (c.openW.mem_nhds (c.into hx).2)
    obtain ⟨g,regular,equal⟩ := inverse_extension c hx
    rw [nhdsWithin_eq_nhds.mpr window] at equal
    -- The inverse agrees with its smooth extension on a whole ambient
    -- neighborhood, so differentiating gives a right inverse there.
    have inverse : c.φ ∘ g =ᶠ[𝓝 (c.φ x)] id := by
      filter_upwards [equal,window] with y hy member
      exact (congrArg c.φ hy).trans (c.right member)
    have atPoint : g (c.φ x) = x := equal.eq_of_nhds.trans (c.left hx)
    have atInverse : DifferentiableAt ℝ c.φ (g (c.φ x)) := by
      rw [atPoint]
      exact smooth.differentiableAt (by simp)
    have derivative := atInverse.hasFDerivAt.comp (c.φ x)
      (regular.differentiableAt (by simp)).hasFDerivAt
    have identity := (derivative.congr_of_eventuallyEq inverse.symm).fderiv
    rw [fderiv_id] at identity
    have injection : Injective (fderiv ℝ g (c.φ x)) := by
      intro v w relation
      change ContinuousLinearMap.id ℝ (R n) v = ContinuousLinearMap.id ℝ (R n) w
      rw [identity]
      simp only [ContinuousLinearMap.comp_apply,relation]
    -- Both differentials are injective. Equality of dimensions makes
    -- the inverse differential surjective as well.
    have forward := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ c.φ x).toLinearMap) (c.rank x hx)
    have backward := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ g (c.φ x)).toLinearMap) injection
    simp only [R,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at forward backward
    have dimension : k = n := le_antisymm forward backward
    subst n
    refine ⟨rfl,?_⟩
    have full : (fderiv ℝ g (c.φ x)).range = ⊤ :=
      LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
        (f := (fderiv ℝ g (c.φ x)).toLinearMap)).mp injection)
    have covers := (regular.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj full
    rw [atPoint] at covers
    rw [← covers,Filter.mem_map]
    filter_upwards [equal,window] with y hy member
    change g y ∈ source c
    rw [hy]
    exact c.onto member
  rintro ⟨rfl,interior⟩
  have full : (fderiv ℝ c.φ x).range = ⊤ :=
    LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective
      (f := (fderiv ℝ c.φ x).toLinearMap)).mp (c.rank x hx))
  rw [← (smooth.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj full,Filter.mem_map]
  exact mem_of_superset interior fun y hy => (c.into hy).1

/-- The strict comparison in Figure C.1 holds for positive codimension
and at boundary points. The preceding identity patch rules out a
universal strict comparison at full-dimensional interior points. -/
theorem p217_l08_corrected (c : Patch M k) {x : R k} (hx : x ∈ source c) :
    (M ∈ 𝓝 (c.φ x) ↔ k = n ∧ c.φ x ∉ Boundary M k) ∧
    (k < n ∨ c.φ x ∈ Boundary M k → c.φ '' source c ⊂ c.W) := by
  have criterion : M ∈ 𝓝 (c.φ x) ↔ k = n ∧ c.φ x ∉ Boundary M k := by
    rw [ambient_neighborhood_iff c hx,boundary_in_chart c hx,not_not]
  refine ⟨criterion,fun obstruction => ⟨c.into.image_subset.trans inter_subset_right,?_⟩⟩
  intro fills
  have neighborhood : M ∈ 𝓝 (c.φ x) :=
    mem_of_superset (c.openW.mem_nhds (c.into hx).2)
      (fills.trans (c.into.image_subset.trans inter_subset_left))
  obtain ⟨dimension,interior⟩ := criterion.mp neighborhood
  exact obstruction.elim (fun lt => lt.ne dimension) interior

abbrev StrictPatchImageCriterion := @p217_l08_corrected

theorem p217_l47 (U : Set (R n)) (ho : IsOpen U) : Embedded U n := by
  refine ⟨fun p _ => ⟨fullPatch U ho, mem_univ p⟩, eq_empty_of_forall_notMem ?_⟩
  intro p hp
  have h : p ∈ source (fullPatch U ho) := ⟨hp.1,mem_univ p⟩
  exact (boundary_in_chart _ h).mp hp (inter_mem (ho.mem_nhds hp.1) univ_mem)
abbrev OpenDomainHasNoIntrinsicBoundary := @p217_l47

theorem p217_l49 {U : Set (R n)} (ho : IsOpen U) (hf : (frontier U).Nonempty) :
    Boundary U n ≠ frontier U := by
  rw [(p217_l47 U ho).2]
  exact hf.ne_empty.symm
abbrev FrontierIsNotIntrinsicBoundary := @p217_l49

theorem p217_l50 {J : Set (R 1)} (o : IsOpen J) (γ : R 1 → R n) (u : R n → R 1)
    (h : ContDiffOn ℝ ∞ γ J) (rank : ∀ t ∈ J, Injective (fderiv ℝ γ t))
    (left : LeftInvOn u γ J) (cont : ContinuousOn u (γ '' J)) :
    Embedded (γ '' J) 1 := by
  let c : Patch (γ '' J) 1 :=
    { model := .full 1
      V := J
      W := univ
      openV := o
      openW := isOpen_univ
      φ := γ
      back := u
      into := fun _ ht => ⟨mem_image_of_mem _ ht.1,mem_univ _⟩
      onto := by rintro _ ⟨⟨t,ht,rfl⟩,_⟩; rw [left ht]; exact ⟨ht,mem_univ _⟩
      left := fun _ ht => left ht.1
      right := by rintro _ ⟨⟨t,ht,rfl⟩,_⟩; rw [left ht]
      smooth := fun _ ht => h.contDiffAt (o.mem_nhds ht.1)
      rank := fun _ ht => rank _ ht.1
      backCont := cont.mono inter_subset_left }
  refine ⟨fun _ _ => ⟨c,mem_univ _⟩,eq_empty_of_forall_notMem ?_⟩
  rintro _ ⟨⟨t,ht,rfl⟩,d,w,e⟩
  have m : t ∈ source c := ⟨ht,mem_univ _⟩
  exact e (transfer_interior c d (c.into m) ⟨mem_image_of_mem _ ht,w⟩
    (by change source c ∈ 𝓝 (u (γ t)); rw [left ht]; exact inter_mem (o.mem_nhds ht) univ_mem))
abbrev EmbeddedRegularArc := @p217_l50

theorem p218_l22 (h : EmbeddedWithBoundary M 0) : IsDiscrete M := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨a,ha⟩ := h p hp
  refine ⟨a.W,a.openW,eq_singleton_iff_unique_mem.mpr ⟨⟨ha,hp⟩,?_⟩⟩
  intro q hq
  exact (a.right ⟨hq.2,hq.1⟩).symm.trans
    ((congrArg a.φ (Subsingleton.elim (a.back q) (a.back p))).trans (a.right ⟨hp,ha⟩))
abbrev ZeroDimensionalIsDiscrete := @p218_l22

def p218_l42 (M : Set (R n)) (k : ℕ) (f : R n → ℂ) :=
  ∀ a : Patch M k, ContDiffOn ℝ ∞ (f ∘ a.φ) (source a)
abbrev SmoothFunction := @p218_l42

theorem p219_l02 {U : Set (R n)} (o : IsOpen U) (s : M ⊆ U) {f g : R n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (e : EqOn g f M) : SmoothFunction M k g := by
  intro a x hx
  have h := hf.contDiffAt (o.mem_nhds (s (a.into hx).1))
  exact (h.comp x (a.smooth x hx)).contDiffWithinAt.congr
    (fun _ hy => e (a.into hy).1) (e (a.into hx).1)
abbrev SmoothRestriction := @p219_l02

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
