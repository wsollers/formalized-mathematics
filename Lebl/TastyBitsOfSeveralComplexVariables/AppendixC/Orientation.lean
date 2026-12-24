import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Charts
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

variable {k n : ℕ} {M : Set (R n)}

def plane (k : ℕ) : R k →L[ℝ] R (k+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (Fin.last k).insertNth 0 x
      map_add' := by
        intro x y; funext i
        refine (Fin.last k).succAboveCases ?_ (fun j => ?_) i <;> simp
      map_smul' := by
        intro t x; funext i
        refine (Fin.last k).succAboveCases ?_ (fun j => ?_) i <;> simp }

def dropLast (k : ℕ) (x : R (k+1)) : R k := (Fin.last k).removeNth x

lemma drop_plane (x : R k) : dropLast k (plane k x) = x :=
  Fin.removeNth_insertNth _ _ _

lemma plane_drop {x : R (k+1)} (h : x ∈ Wall k) : plane k (dropLast k x) = x := by
  change (Fin.last k).insertNth 0 ((Fin.last k).removeNth x) = x
  rw [← (show x (Fin.last k) = 0 from h), Fin.insertNth_self_removeNth]

lemma edge_model (s : Model (k+1)) {y : R (k+1)} (hy : y ∈ s.region)
    (he : s.region ∉ 𝓝 y) {x : R (k+1)} :
    (x ∈ s.region ∧ s.region ∉ 𝓝 x) ↔ x ∈ Wall k := by
  cases s with
  | full => exact (he univ_mem).elim
  | upper =>
    constructor
    · exact fun ⟨h,e⟩ => Classical.byContradiction fun hw => e ((p217_l38 h).mpr hw)
    · intro hw
      have h : x ∈ Upper _ := le_of_eq (Eq.symm hw)
      exact ⟨h,fun hm => (p217_l38 h).mp hm hw⟩
  | terminal =>
    change (x 0 ≤ 0 ∧ {z : R 1 | z 0 ≤ 0} ∉ 𝓝 x) ↔ x 0 = 0
    constructor
    · rintro ⟨hx,hn⟩
      exact hx.eq_or_lt.resolve_right fun h => hn (mem_of_superset
        ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds h) (fun z e => show z 0 ≤ 0 from le_of_lt e))
    intro hx
    refine ⟨hx.le,fun h => ?_⟩
    let f : ℝ → R 1 := fun t i => x i + t
    have t : Tendsto f (𝓝[>] 0) (𝓝 x) := by
      have cf : Continuous f := by unfold f; fun_prop
      simpa [ContinuousWithinAt,f] using (cf.continuousWithinAt (s := Ioi 0) (x := 0))
    obtain ⟨u,hu,hp⟩ := ((t.eventually h).and self_mem_nhdsWithin).exists
    exact (not_le.mpr (show 0 < u from hp)) (by simpa [f,hx] using hu)

lemma edge_chart (c : Patch M (k+1)) {y : R (k+1)} (hy : y ∈ source c)
    (he : source c ∉ 𝓝 y) {x : R (k+1)} :
    (x ∈ source c ∧ source c ∉ 𝓝 x) ↔ x ∈ c.V ∩ Wall k := by
  have e := edge_model c.model hy.2 (fun h => he (inter_mem (c.openV.mem_nhds hy.1) h))
    (x := x)
  constructor
  · exact fun ⟨h,t⟩ => ⟨h.1,e.mp ⟨h.2,fun a => t (inter_mem (c.openV.mem_nhds h.1) a)⟩⟩
  exact fun ⟨v,w⟩ => ⟨⟨v,(e.mpr w).1⟩,fun t => (e.mpr w).2 (mem_of_superset t inter_subset_right)⟩

def p218_l04 (c : Patch M (k+1)) {y : R (k+1)} (hy : y ∈ source c)
    (he : source c ∉ 𝓝 y) : Patch (Boundary M (k+1)) k := by
  have edge := fun x => edge_chart c hy he (x := x)
  have lift (x : R k) (hx : plane k x ∈ c.V) :
      plane k x ∈ source c ∧ source c ∉ 𝓝 (plane k x) :=
    (edge _).mpr ⟨hx,Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last k) (0 : ℝ) x⟩
  have down (p) (hp : p ∈ Boundary M (k+1) ∩ c.W) :
      c.back p ∈ c.V ∩ Wall k := by
    have h : p ∈ M ∩ c.W := ⟨hp.1.1,hp.2⟩
    exact (edge _).mp ⟨c.onto h,(boundary_in_chart c (c.onto h)).mp
      (by rw [c.right h]; exact hp.1)⟩
  refine
    { model := .full k
      V := plane k ⁻¹' c.V
      W := c.W
      openV := c.openV.preimage (plane k).continuous
      openW := c.openW
      φ := c.φ ∘ plane k
      back := dropLast k ∘ c.back
      into := fun x hx => ⟨(boundary_in_chart c (lift x hx.1).1).mpr
        (lift x hx.1).2, (c.into (lift x hx.1).1).2⟩
      onto := ?_
      left := ?_
      right := ?_
      smooth := fun x hx => (c.smooth _ (lift x hx.1).1).comp x (plane k).contDiff.contDiffAt
      rank := ?_
      backCont := ?_ }
  · intro p hp
    refine ⟨?_,mem_univ _⟩
    change plane k (dropLast k (c.back p)) ∈ c.V
    rw [plane_drop (down p hp).2]; exact (down p hp).1
  · intro x hx
    simp only [comp_apply,c.left (lift x hx.1).1,drop_plane]
  · intro p hp
    simp only [comp_apply,plane_drop (down p hp).2,c.right (show p ∈ M ∩ c.W from ⟨hp.1.1,hp.2⟩)]
  · intro x hx
    have h := (lift x hx.1).1
    rw [((c.smooth _ h).differentiableAt (by simp)).hasFDerivAt.comp x
      (plane k).hasFDerivAt |>.fderiv]
    exact (c.rank _ h).comp (show LeftInverse (dropLast k) (plane k) from drop_plane).injective
  · have cd : Continuous (dropLast k) :=
      continuous_pi fun i => continuous_apply ((Fin.last k).succAbove i)
    exact cd.comp_continuousOn (c.backCont.mono fun _ h => ⟨h.1.1,h.2⟩)
abbrev RestrictedBoundaryPatch := @p218_l04

theorem p218_l03 : Embedded (Boundary M (k+1)) k := by
  have cover (p) (hp : p ∈ Boundary M (k+1)) :
      ∃ c : Patch (Boundary M (k+1)) k, p ∈ c.W ∧ c.model = .full k := by
    obtain ⟨h,c,w,e⟩ := hp
    exact ⟨p218_l04 c (c.onto ⟨h,w⟩) e,w,rfl⟩
  refine ⟨fun p hp => (cover p hp).imp (fun _ h => h.1),eq_empty_of_forall_notMem ?_⟩
  rintro p ⟨hp,d,wd,ed⟩
  obtain ⟨c,w,m⟩ := cover p hp
  apply ed
  apply transfer_interior c d ⟨hp,w⟩ ⟨hp,wd⟩
  have v := c.openV.mem_nhds (c.onto ⟨hp,w⟩).1
  unfold source; rw [m]; exact inter_mem v univ_mem
abbrev BoundaryIsEmbedded := @p218_l03

-- The determinant is taken within the overlap, including the flat face.
def positive (c d : Patch M k) : Prop :=
  ∀ x ∈ Overlap c d, 0 < LinearMap.det (fderivWithin ℝ (Transition c d)
    (Overlap c d) x).toLinearMap

structure definition_C_2 (M : Set (R n)) (k : ℕ) where
  pos : 0 < k
  atlas : Set (Patch M k)
  covers : ∀ p ∈ M, ∃ c ∈ atlas, p ∈ c.W
  compatible : ∀ c ∈ atlas, ∀ d ∈ atlas, positive c d
abbrev Orientation := @definition_C_2

def p218_l18 (a : Orientation M k) :=
  ∀ b : Orientation M k, a.atlas ⊆ b.atlas → b.atlas = a.atlas
abbrev MaximalOrientation := @p218_l18

-- With the inward coordinate last, the outward-first boundary convention
-- compares a restricted chart with a positive boundary chart by (-1)^(k+1).
def p218_l20 (a : Orientation M (k+1)) (b : Orientation (Boundary M (k+1)) k) :=
  ∀ c ∈ a.atlas, ∀ y, ∀ hy : y ∈ source c, ∀ he : source c ∉ 𝓝 y,
    ∀ d ∈ b.atlas, let r := p218_l04 c hy he;
    ∀ x ∈ Overlap r d, 0 < (-1:ℝ)^(k+1) *
      LinearMap.det (fderivWithin ℝ (Transition r d) (Overlap r d) x).toLinearMap
abbrev OutwardFirstBoundary := @p218_l20

def p218_l39 (M : Set (R n)) (k : ℕ) := Nonempty (Orientation M k)
abbrev Orientable := @p218_l39

inductive Polarity | minus | plus
def weight : Polarity → ℂ | .minus => -1 | .plus => 1
def p218_l23 (M : Set (R n)) := M → Polarity
abbrev PointOrientation := @p218_l23

def p218_l25 (a : Orientation M 1) (ε : PointOrientation (Boundary M 1)) : Prop :=
  ∀ c ∈ a.atlas, ∀ p : Boundary M 1, p.val ∈ c.W →
    (c.model = .upper 0 ∧ ε p = .minus) ∨ (c.model = .terminal ∧ ε p = .plus)
abbrev InducedEndpointSigns := @p218_l25

theorem p218_l29 (f : ℝ → ℝ) (c : ContinuousOn f (Ici 0))
    (d : ∀ x ∈ Ioi 0, 0 < deriv f x) : ¬ SurjOn f (Ici 0) (Iic 0) := by
  have h := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) c (by simpa using d)
  intro s
  obtain ⟨t,ht,he⟩ := s (show min 0 (f 0 - 1) ∈ Iic (0 : ℝ) from min_le_left (0 : ℝ) (f 0 - 1))
  have := h.monotoneOn (mem_Ici.mpr le_rfl) ht ht
  linarith [min_le_right (0 : ℝ) (f 0 - 1)]
abbrev OrientedRayObstruction := p218_l29

section Endpoints

private lemma endpointChart (c : Patch M 1) (p : Boundary M 1) (hp : p.val ∈ c.W) :
    c.back p = 0 ∧ 0 ∈ source c ∧ c.φ 0 = p.val ∧
      (c.model = .upper 0 ∨ c.model = .terminal) := by
  have h : p.val ∈ M ∩ c.W := ⟨p.property.1,hp⟩
  have atEnd : source c ∉ 𝓝 (c.back p) := by
    apply (boundary_in_chart c (c.onto h)).mp
    rw [c.right h]
    exact p.property
  have edge := (edge_chart c (c.onto h) atEnd).mp ⟨c.onto h,atEnd⟩
  have zero : c.back p = 0 := by
    funext i
    rw [Subsingleton.elim i (Fin.last 0)]
    exact edge.2
  refine ⟨zero,zero ▸ c.onto h,by rw [← zero]; exact c.right h,?_⟩
  cases model : c.model with
  | full =>
    apply (atEnd _).elim
    unfold source
    rw [model]
    exact inter_mem (c.openV.mem_nhds edge.1) univ_mem
  | upper => exact .inl rfl
  | terminal => exact .inr rfl

-- At a common endpoint only a small right-hand interval of the
-- transition is available. Its right derivative is the determinant
-- of the one-dimensional differential on the overlap.
private lemma oppositeRays {c d : Patch M 1} (agree : positive c d)
    (p : Boundary M 1) (hc : p.val ∈ c.W) (hd : p.val ∈ d.W)
    (initial : c.model = .upper 0) (terminal : d.model = .terminal) : False := by
  obtain ⟨_,origin,value,_⟩ := endpointChart c p hc
  have zero : Transition c d 0 = 0 := by
    change d.back (c.φ 0) = 0
    rw [value,(endpointChart d p hd).1]
  have both : 0 ∈ Overlap c d := ⟨origin,by rw [mem_preimage,value]; exact ⟨p.property.1,hd⟩⟩
  let v : R 1 := Pi.single 0 1
  let ray (t : ℝ) := t • v
  have along : HasDerivAt ray v 0 := by
    simpa [ray] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have r0 : ray 0 = 0 := zero_smul _ _
  have near : ∀ᶠ t in 𝓝[>] 0, ray t ∈ Overlap c d := by
    have t : Tendsto ray (𝓝[>] 0) (𝓝 0) := by
      simpa only [r0] using (along.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    have edge := (c.smooth 0 origin).continuousAt.preimage_mem_nhds
      (d.openW.mem_nhds (show c.φ 0 ∈ d.W by rwa [value]))
    filter_upwards [self_mem_nhdsWithin,t (c.openV.mem_nhds origin.1),t edge] with u hu hv he
    have sourcePoint : ray u ∈ source c := by
      refine ⟨hv,?_⟩
      rw [initial]
      change 0 ≤ u * v 0
      simpa [v] using (show 0 < u from hu).le
    exact ⟨sourcePoint,(c.into sourcePoint).1,he⟩
  let D := fderivWithin ℝ (Transition c d) (Overlap c d) 0
  have pos : 0 < D v 0 := by
    have h := agree 0 both
    rw [← LinearMap.det_toMatrix',Matrix.det_fin_one,LinearMap.toMatrix'_apply] at h
    exact h
  let f (t) := Transition c d (ray t) 0
  have der : HasDerivWithinAt f (D v 0) (Ioi 0) 0 := by
    have diff := ((p218_l35 c d) 0 both).differentiableWithinAt (by simp)
    have comp := diff.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0
      (along.hasDerivWithinAt (s := ray ⁻¹' Overlap c d)) (mapsTo_preimage _ _) r0.symm
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt
      0 comp).mono_of_mem_nhdsWithin near
  have increasing := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp der
  obtain ⟨t,ht,mem,up⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (near.and (increasing.eventually (lt_mem_nhds pos)))).exists
  have neg : Transition c d (ray t) 0 ≤ 0 := by
    have target := (d.onto mem.2).2
    rw [terminal] at target
    exact target
  have f0 : f 0 = 0 := by simp [f,r0,zero]
  rw [slope_pos_iff_of_le ht.le,f0] at up
  exact (not_lt_of_ge neg) up

theorem p218_l25_exists (a : Orientation M 1) :
    ∃ ε : PointOrientation (Boundary M 1), InducedEndpointSigns a ε := by
  classical
  let starts (p : Boundary M 1) := ∃ c ∈ a.atlas, p.val ∈ c.W ∧ c.model = .upper 0
  refine ⟨fun p => if starts p then .minus else .plus,?_⟩
  intro c hc p hp
  rcases (endpointChart c p hp).2.2.2 with h | h
  · exact .inl ⟨h,if_pos (show starts p from ⟨c,hc,hp,h⟩)⟩
  · refine .inr ⟨h,if_neg ?_⟩
    rintro ⟨d,hd,pd,initial⟩
    exact oppositeRays (a.compatible d hd c hc) p pd hp initial h

abbrev ConsistentEndpointSigns := @p218_l25_exists

end Endpoints

theorem p218_l30 :
    BijOn (fun x : R 2 => -x) (Upper 1) {x | x (Fin.last 1) ≤ 0} ∧
    (0 : ℝ) < Matrix.det (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨⟨fun x h => show -(x (Fin.last 1)) ≤ 0 from neg_nonpos.mpr h,neg_injective.injOn,?_⟩, by simp [Matrix.det_neg]⟩
  exact fun x h => ⟨-x,show 0 ≤ -(x (Fin.last 1)) from neg_nonneg.mpr h,neg_neg x⟩
abbrev PlaneHalfTurn := p218_l30

-- Along the core of the rectangle with (0,t) glued to (1,-t), a positive
-- density in the ordered strip coordinates would have to reverse sign.
theorem p218_l40_seam (u : ℝ → ℝ) (c : ContinuousOn u (Icc 0 1))
    (seam : u 1 = -u 0) : ∃ t ∈ Icc (0:ℝ) 1, u t = 0 := by
  rcases le_total (u 0) 0 with h | h
  · exact intermediate_value_Icc zero_le_one c (show (0:ℝ) ∈ Icc (u 0) (u 1) by
      rw [seam]; exact ⟨h,neg_nonneg.mpr h⟩)
  exact intermediate_value_Icc' zero_le_one c (show (0:ℝ) ∈ Icc (u 1) (u 0) by
    rw [seam]; exact ⟨neg_nonpos.mpr h,h⟩)
abbrev TwistedStripObstruction := p218_l40_seam

theorem p218_l33 {a b : ℝ} (h : a < b) (f : ℝ → ℂ) :
    (∑ t ∈ ({a,b} : Finset ℝ), (if t = a then weight .minus else weight .plus) * f t)
      = f b - f a := by
  classical
  simp [h.ne,h.ne',weight] <;> abel
abbrev OrientedSegmentEnds := @p218_l33

theorem p219_l16 (h : EmbeddedWithBoundary M 0) (hc : IsCompact M) : M.Finite :=
  hc.finite (p218_l22 h)
abbrev CompactZeroManifold := @p219_l16

def p219_l05 (M : Set (R n)) (ε : PointOrientation M) (f : M → ℂ) (z : ℂ) :=
  HasSum (fun p => weight (ε p) * f p) z
abbrev HasPointIntegral := @p219_l05

theorem p219_l15 (h : EmbeddedWithBoundary M 0) (ε : PointOrientation M) (f : M → ℂ)
    (hc : HasCompactSupport f) : (support f).Finite ∧ ∃ z, HasPointIntegral M ε f z := by
  letI : DiscreteTopology M := isDiscrete_iff_discreteTopology.mp (p218_l22 h)
  have hf := hc.finite_of_discrete.subset (subset_tsupport f)
  refine ⟨hf,summable_of_hasFiniteSupport (f := fun p => weight (ε p) * f p) ?_⟩
  exact hf.subset fun p hp he => hp (by simp [he])
abbrev CompactlySupportedPointSum := @p219_l15

section BoundaryOrientation

-- The last row at the wall has only its normal entry. The remaining
-- minor is the transition differential in the restricted coordinates.
private lemma determinantAtWall (D : R (k+1) →L[ℝ] R (k+1)) (L : R k →L[ℝ] R k)
    (tangent : ∀ v, D (plane k v) = plane k (L v)) :
    LinearMap.det D.toLinearMap = D (Pi.single (Fin.last k) 1) (Fin.last k) *
      LinearMap.det L.toLinearMap := by
  have basis (i : Fin k) :
      plane k (Pi.single i 1) = Pi.single ((Fin.last k).succAbove i) 1 := by
    funext j
    refine (Fin.last k).succAboveCases ?_ (fun u => ?_) j
    · change Fin.insertNth (α := fun _ => ℝ) (Fin.last k) 0 (Pi.single i (1:ℝ) : R k) (Fin.last k) = _
      simp
    · change Fin.insertNth (α := fun _ => ℝ) (Fin.last k) 0 (Pi.single i (1:ℝ) : R k) ((Fin.last k).succAbove u) = _
      simp [Pi.single_apply]
  let A := LinearMap.toMatrix' D.toLinearMap
  have minor : A.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
      LinearMap.toMatrix' L.toLinearMap := by
    ext i j
    rw [Matrix.submatrix_apply]
    unfold A
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, ← basis]
    change D (plane k _) _ = _
    rw [tangent]
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (Fin.last k) 0 (L (Pi.single j 1)) i
  rw [← LinearMap.det_toMatrix',← LinearMap.det_toMatrix' L.toLinearMap,
    Matrix.det_succ_row _ (Fin.last k),Finset.sum_eq_single (Fin.last k)]
  · rw [show (-1:ℝ) ^ ((Fin.last k).val + (Fin.last k).val) = 1 by
        rw [← two_mul,pow_mul]; simp, one_mul, minor]
    rfl
  · intro j _ ne
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
    rw [LinearMap.toMatrix'_apply,← basis]
    change _ * D (plane k _) (Fin.last k) * _ = _
    rw [tangent]
    simp [plane]
  · simp

private lemma initialWall (c : Patch M (k+1)) (hk : 0 < k)
    {y} (hy : y ∈ source c) (edge : source c ∉ 𝓝 y) : c.model = .upper k := by
  cases model : c.model with
  | full =>
    apply (edge _).elim
    unfold source
    rw [model]
    exact inter_mem (c.openV.mem_nhds hy.1) univ_mem
  | upper => rfl
  | terminal => exact (lt_irrefl _ hk).elim

-- The inward ray lies in the overlap for small positive times.
-- Its image has nonnegative last coordinate and starts on the wall.
private lemma inwardDerivative {c d : Patch M (k+1)}
    (cu : c.model = .upper k) (du : d.model = .upper k)
    {x} (hx : x ∈ Overlap c d) (start : x ∈ Wall k)
    (finish : Transition c d x ∈ Wall k) :
    0 ≤ fderivWithin ℝ (Transition c d) (Overlap c d) x
      (Pi.single (Fin.last k) 1) (Fin.last k) := by
  let v : R (k+1) := Pi.single (Fin.last k) 1
  let ray (t : ℝ) := x + t • v
  have along : HasDerivAt ray v 0 := by
    simpa [ray] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have r0 : ray 0 = x := by simp [ray]
  have near : ∀ᶠ t in 𝓝[>] 0, ray t ∈ Overlap c d := by
    have t : Tendsto ray (𝓝[>] 0) (𝓝 x) := by
      simpa only [r0] using (along.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    have edge := (c.smooth x hx.1).continuousAt.preimage_mem_nhds (d.openW.mem_nhds hx.2.2)
    filter_upwards [self_mem_nhdsWithin,t (c.openV.mem_nhds hx.1.1),t edge] with u hu hv he
    have sourcePoint : ray u ∈ source c := by
      refine ⟨hv,?_⟩
      rw [cu]
      change 0 ≤ x (Fin.last k) + u * v (Fin.last k)
      simpa [v,show x (Fin.last k) = 0 from start] using (show 0 < u from hu).le
    exact ⟨sourcePoint,(c.into sourcePoint).1,he⟩
  let f (t) := Transition c d (ray t) (Fin.last k)
  let D := fderivWithin ℝ (Transition c d) (Overlap c d) x
  have der : HasDerivWithinAt f (D v (Fin.last k)) (Ioi 0) 0 := by
    have diff := ((p218_l35 c d) x hx).differentiableWithinAt (by simp)
    have comp := diff.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0
      (along.hasDerivWithinAt (s := ray ⁻¹' Overlap c d)) (mapsTo_preimage _ _) r0.symm
    let last : R (k+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last k)
    exact (last.hasFDerivAt.comp_hasDerivWithinAt 0 comp).mono_of_mem_nhdsWithin near
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp der)
  filter_upwards [self_mem_nhdsWithin,near] with t ht mem
  have target := (d.onto mem.2).2
  rw [du] at target
  have f0 : f 0 = 0 := by unfold f; rw [r0]; exact finish
  rw [slope_def_field,f0,sub_zero,sub_zero]
  exact div_nonneg target (show 0 < t from ht).le

private lemma overlap_open {c d : Patch M k} (full : c.model = .full k)
    {x} (hx : x ∈ Overlap c d) : Overlap c d ∈ 𝓝 x := by
  have inside : source c ∈ 𝓝 x := by
    unfold source; rw [full]
    exact inter_mem (c.openV.mem_nhds hx.1.1) univ_mem
  filter_upwards [inside,(c.smooth x hx.1).continuousAt.preimage_mem_nhds
    (d.openW.mem_nhds hx.2.2)] with u hu hw using ⟨hu,(c.into hu).1,hw⟩

private lemma restrictedPositive (hk : 0 < k) {c d : Patch M (k+1)}
    (agree : positive c d) {y z} (hy : y ∈ source c) (ey : source c ∉ 𝓝 y)
    (hz : z ∈ source d) (ez : source d ∉ 𝓝 z) :
    positive (p218_l04 c hy ey) (p218_l04 d hz ez) := by
  let C := p218_l04 c hy ey
  let B := p218_l04 d hz ez
  have wall (x : R k) : plane k x ∈ Wall k :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last k) (0 : ℝ) x
  have maps : MapsTo (plane k) (Overlap C B) (Overlap c d) := by
    intro x hx
    exact ⟨((edge_chart c hy ey).mpr ⟨hx.1.1,wall x⟩).1,hx.2.1.1,hx.2.2⟩
  have target (x) (hx : x ∈ Overlap C B) : Transition c d (plane k x) ∈ Wall k := by
    have h := (maps hx).2
    exact ((edge_chart d hz ez).mp ⟨d.onto h,(boundary_in_chart d (d.onto h)).mp
      (by rw [d.right h]; exact hx.2.1)⟩).2
  intro x hx
  change x ∈ Overlap C B at hx
  have interior := overlap_open (c := C) (d := B) rfl hx
  let D := fderivWithin ℝ (Transition c d) (Overlap c d) (plane k x)
  let L := fderivWithin ℝ (Transition C B) (Overlap C B) x
  have tangent : ∀ v, D (plane k v) = plane k (L v) := by
    have diff := ((p218_l35 c d) _ (maps hx)).differentiableWithinAt (by simp)
    have dt := ((p218_l35 C B) x hx).differentiableWithinAt (by simp)
    have one := (diff.hasFDerivWithinAt.comp x (plane k).hasFDerivAt.hasFDerivWithinAt
      maps).hasFDerivAt interior
    have two := ((plane k).hasFDerivAt.comp_hasFDerivWithinAt x
      dt.hasFDerivWithinAt).hasFDerivAt interior
    have eq : Transition c d ∘ plane k =ᶠ[𝓝 x] plane k ∘ Transition C B := by
      filter_upwards [interior] with u hu using (plane_drop (target u hu)).symm
    exact DFunLike.congr_fun ((one.congr_of_eventuallyEq eq.symm).unique two)
  have pos : 0 < LinearMap.det D.toLinearMap := agree _ (maps hx)
  rw [determinantAtWall D L tangent] at pos
  exact pos_of_mul_pos_right pos (inwardDerivative (initialWall c hk hy ey)
    (initialWall d hk hz ez) (maps hx) (wall x) (target x hx))

def restrictedCharts (a : Orientation M (k+1)) : Set (Patch (Boundary M (k+1)) k) :=
  {b | ∃ c ∈ a.atlas, ∃ y, ∃ hy : y ∈ source c, ∃ e : source c ∉ 𝓝 y, b = p218_l04 c hy e}

private def restrictedOrientation (a : Orientation M (k+1)) (hk : 0 < k) :
    Orientation (Boundary M (k+1)) k where
  pos := hk
  atlas := restrictedCharts a
  covers := by
    intro p hp
    obtain ⟨c,hc,pc⟩ := a.covers p hp.1
    have hy := c.onto (show p ∈ M ∩ c.W from ⟨hp.1,pc⟩)
    have edge := (boundary_in_chart c hy).mp (by rw [c.right ⟨hp.1,pc⟩]; exact hp)
    exact ⟨p218_l04 c hy edge,⟨c,hc,c.back p,hy,edge,rfl⟩,pc⟩
  compatible := by
    rintro _ ⟨c,hc,y,hy,ey,rfl⟩ _ ⟨d,hd,z,hz,ez,rfl⟩
    exact restrictedPositive hk (a.compatible c hc d hd) hy ey hz ez

-- The raw restriction atlas is oriented. To use the outward-first
-- convention, change just one boundary coordinate by the sign
-- (-1)^(k+1), where k+1 is the dimension before restriction.
private lemma boundaryAxes (hk : 0 < k) :
    ∃ A : R k →L[ℝ] R k, Involutive A ∧
      LinearMap.det A.toLinearMap = (-1:ℝ)^(k+1) := by
  let first : Fin k := ⟨0,hk⟩
  let sign (i : Fin k) := if i = first then (-1:ℝ)^(k+1) else 1
  let A : R k →L[ℝ] R k := LinearMap.toContinuousLinearMap
    { toFun := fun v i => sign i * v i
      map_add' := by intro x y; funext i; exact mul_add _ _ _
      map_smul' := by intro t x; funext i; exact mul_left_comm _ _ _ }
  refine ⟨A,?_,?_⟩
  · intro v
    funext i
    change sign i * (sign i * v i) = v i
    by_cases h : i = first
    · rw [← mul_assoc,← sq]
      simp only [sign,if_pos h]
      rw [← pow_mul,mul_comm (k+1),pow_mul]
      simp
    · simp [sign,h]
  · have matrix : LinearMap.toMatrix' A.toLinearMap = Matrix.diagonal sign := by
      ext i j
      rw [LinearMap.toMatrix'_apply,Matrix.diagonal_apply]
      change sign i * (Pi.single j (1:ℝ) : R k) i = _
      by_cases h : i = j <;> simp [h]
    rw [← LinearMap.det_toMatrix',matrix,Matrix.det_diagonal]
    simp [sign]

private def reframe (A : R k →L[ℝ] R k) (inv : Involutive A)
    (c : Patch M k) (full : c.model = .full k) : Patch M k := by
  have inSource {x} (hx : A x ∈ c.V) : A x ∈ source c := by
    unfold source; rw [full]; exact ⟨hx,mem_univ _⟩
  refine
    { model := .full k
      V := A ⁻¹' c.V
      W := c.W
      openV := c.openV.preimage A.continuous
      openW := c.openW
      φ := c.φ ∘ A
      back := A ∘ c.back
      into := fun _ hx => c.into (inSource hx.1)
      onto := ?_
      left := ?_
      right := ?_
      smooth := fun x hx => (c.smooth _ (inSource hx.1)).comp x A.contDiff.contDiffAt
      rank := ?_
      backCont := A.continuous.comp_continuousOn c.backCont }
  · intro p hp
    refine ⟨?_,mem_univ _⟩
    change A (A (c.back p)) ∈ c.V
    rw [inv]; exact (c.onto hp).1
  · intro x hx
    simp only [comp_apply,c.left (inSource hx.1),inv x]
  · intro p hp
    simp only [comp_apply,inv _,c.right hp]
  · intro x hx
    rw [((c.smooth _ (inSource hx.1)).differentiableAt (by simp)).hasFDerivAt.comp x
      A.hasFDerivAt |>.fderiv]
    exact (c.rank _ (inSource hx.1)).comp inv.injective

private lemma reframeTarget {A : R k →L[ℝ] R k} (inv : Involutive A)
    {c d : Patch M k} (hc : c.model = .full k) (hd : d.model = .full k)
    (pos : positive c d) {x} (hx : x ∈ Overlap c (reframe A inv d hd)) :
    0 < LinearMap.det A.toLinearMap *
      LinearMap.det (fderivWithin ℝ (Transition c (reframe A inv d hd))
        (Overlap c (reframe A inv d hd)) x).toLinearMap := by
  have both : x ∈ Overlap c d := hx
  have diff := (((p218_l35 c d) x both).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have deriv := A.hasFDerivAt.comp_hasFDerivWithinAt x diff
  have derivative := deriv.fderivWithin (uniqueDiffWithinAt_of_mem_nhds (overlap_open hc both))
  change 0 < LinearMap.det A.toLinearMap *
    LinearMap.det (fderivWithin ℝ (A ∘ Transition c d) (Overlap c d) x).toLinearMap
  have square : A.toLinearMap.comp A.toLinearMap = LinearMap.id :=
    LinearMap.ext fun y => inv y
  rw [derivative,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp,← mul_assoc,
    ← LinearMap.det_comp,square,LinearMap.det_id,one_mul]
  exact pos x both

private lemma reframePositive {A : R k →L[ℝ] R k} (inv : Involutive A)
    {c d : Patch M k} (hc : c.model = .full k) (hd : d.model = .full k)
    (pos : positive c d) : positive (reframe A inv c hc) (reframe A inv d hd) := by
  let C := reframe A inv c hc
  let B := reframe A inv d hd
  intro x hx
  have both : A x ∈ Overlap c B := by
    refine ⟨⟨hx.1.1,?_⟩,hx.2⟩
    rw [hc]; exact mem_univ _
  have diff := (((p218_l35 c B) _ both).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have deriv := (diff.hasFDerivAt (overlap_open hc both)).comp x A.hasFDerivAt
  change 0 < LinearMap.det (fderivWithin ℝ (Transition c B ∘ A) (Overlap C B) x).toLinearMap
  rw [deriv.hasFDerivWithinAt.fderivWithin
    (uniqueDiffWithinAt_of_mem_nhds (overlap_open (c := C) (d := B) rfl hx)),
    ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp,mul_comm]
  exact reframeTarget inv hc hd pos both

theorem p218_l20_induced (a : Orientation M (k+1)) (hk : 0 < k) :
    (∃ b : Orientation (Boundary M (k+1)) k, b.atlas = restrictedCharts a) ∧
    ∃ b : Orientation (Boundary M (k+1)) k, OutwardFirstBoundary a b := by
  let r := restrictedOrientation a hk
  have full (c) (hc : c ∈ r.atlas) : c.model = .full k := by
    obtain ⟨d,_,y,hy,e,rfl⟩ := hc
    rfl
  obtain ⟨A,inv,sign⟩ := boundaryAxes hk
  let B (c : r.atlas) := reframe A inv c.val (full _ c.property)
  let b : Orientation (Boundary M (k+1)) k :=
    { pos := hk
      atlas := range B
      covers := by
        intro p hp
        obtain ⟨c,hc,mem⟩ := r.covers p hp
        exact ⟨B ⟨c,hc⟩,mem_range_self _,mem⟩
      compatible := by
        rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩
        exact reframePositive inv (full _ c.property) (full _ d.property)
          (r.compatible _ c.property _ d.property) }
  refine ⟨⟨r,rfl⟩,b,?_⟩
  rintro c hc y hy e _ ⟨d,rfl⟩
  dsimp only
  intro x hx
  have mem : p218_l04 c hy e ∈ r.atlas := ⟨c,hc,y,hy,e,rfl⟩
  rw [← sign]
  exact reframeTarget inv (full _ mem) (full _ d.property)
    (r.compatible _ mem _ d.property) hx

abbrev InducedBoundaryOrientation := @p218_l20_induced

end BoundaryOrientation

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
