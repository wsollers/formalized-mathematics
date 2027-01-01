import Laures.ABasicCourseInTopology.Chapter09.Suspension
import Laures.ABasicCourseInTopology.Chapter09.HigherGroups

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter07 Topology
open scoped unitInterval RealInnerProductSpace

variable {m n : ℕ}

-- The circle with diameter from the base point to the given point, standing over the equator.
-- It shrinks to the base point there, so no basepoint has to be moved afterwards.
def circlePoint (base point : ↥(UnitSphere n)) (time : ℝ) : ℝ × Rn (n+1) :=
  (Real.sin (2 * Real.pi * time) * (‖point.val - base.val‖ / 2),
    ((1 + Real.cos (2 * Real.pi * time)) / 2) • base.val +
      ((1 - Real.cos (2 * Real.pi * time)) / 2) • point.val)

lemma circleOnSphere (base point : ↥(UnitSphere n)) (time : ℝ) :
    (circlePoint base point time).1 ^ 2 + ‖(circlePoint base point time).2‖ ^ 2 = 1 := by
  have first : ‖base.val‖ = 1 := base.property
  have second : ‖point.val‖ = 1 := point.property
  have chord := norm_sub_sq_real point.val base.val
  rw [first, second, real_inner_comm] at chord
  have turn := Real.sin_sq_add_cos_sq (2 * Real.pi * time)
  simp only [circlePoint]
  rw [norm_add_sq_real, norm_smul, norm_smul, first, second, inner_smul_left, inner_smul_right,
    mul_pow, div_pow, chord]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, conj_trivial]
  linear_combination ((1 - ⟪base.val, point.val⟫) / 2) * turn

def equator (base : ↥(UnitSphere n)) : LatitudeSphere n :=
  ⟨(0, base.val), by
    have unit : ‖base.val‖ = 1 := base.property
    simp [unit]⟩

def circleMap (base : ↥(UnitSphere n)) : C(↥(UnitSphere n) × I, LatitudeSphere n) where
  toFun pair := ⟨circlePoint base pair.1 pair.2, circleOnSphere _ _ _⟩
  continuous_toFun := Continuous.subtype_mk (by unfold circlePoint; fun_prop) _

lemma circleBase (base : ↥(UnitSphere n)) (time : I) : circleMap base (base,time) = equator base := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change _ * (‖base.val - base.val‖ / 2) = (0 : ℝ)
    simp
  · change (_ : ℝ) • base.val + (_ : ℝ) • base.val = base.val
    rw [← add_smul]
    convert one_smul ℝ base.val using 2
    ring

lemma circleEnds (base point : ↥(UnitSphere n)) (time : I) (edge : time = 0 ∨ time = 1) :
    circleMap base (point,time) = equator base := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change Real.sin (2 * Real.pi * time) * _ = (0 : ℝ)
    rcases edge with rfl | rfl <;> simp
  · change ((1 + Real.cos (2 * Real.pi * time)) / 2) • base.val + _ = base.val
    rcases edge with rfl | rfl <;> simp

-- The new cube direction comes last, so products keep their first direction.
def suspendLoop {base : ↥(UnitSphere n)} {k : ℕ} (loop : ↥(GenLoop (Fin k) ↥(UnitSphere n) base)) :
    ↥(GenLoop (Fin (k+1)) (LatitudeSphere n) (equator base)) :=
  ⟨(circleMap base).comp ((loop.val.comp ⟨fun point => Fin.init point, by
      unfold Fin.init; fun_prop⟩).prodMk ⟨fun point => point (Fin.last k), by fun_prop⟩), by
    rintro point ⟨index,edge⟩
    change circleMap base (loop.val (Fin.init point), point (Fin.last k)) = equator base
    induction index using Fin.lastCases with
    | last => exact circleEnds _ _ _ edge
    | cast index =>
      have constant : loop.val (Fin.init point) = base := loop.property _ ⟨index,edge⟩
      rw [constant, circleBase]⟩

def suspendClass (base : ↥(UnitSphere n)) (k : ℕ) :
    HigherGroup k base → HigherGroup (k+1) (equator base) :=
  Quotient.map suspendLoop fun first second related => by
    obtain ⟨homotopy⟩ := related
    refine ⟨{ toFun := fun pair => circleMap base
                (homotopy (pair.1, Fin.init pair.2), pair.2 (Fin.last k))
              continuous_toFun := by
                unfold Fin.init
                fun_prop
              map_zero_left := fun point => by
                change circleMap base (homotopy (0,_),_) = _
                rw [homotopy.apply_zero]; rfl
              map_one_left := fun point => by
                change circleMap base (homotopy (1,_),_) = _
                rw [homotopy.apply_one]; rfl
              prop' := ?_ }⟩
    rintro time point ⟨index,edge⟩
    change circleMap base (homotopy (time,Fin.init point), point (Fin.last k)) =
      circleMap base (first.val (Fin.init point), point (Fin.last k))
    induction index using Fin.lastCases with
    | last => exact (circleEnds _ _ _ edge).trans (circleEnds _ _ _ edge).symm
    | cast index => rw [homotopy.eq_fst time (show Fin.init point ∈ _ from ⟨index,edge⟩)]

def suspensionHom (base : ↥(UnitSphere n)) (k : ℕ) :
    HigherGroup (k+1) base →* HigherGroup (k+2) (equator base) :=
  MonoidHom.mk' (suspendClass base (k+1)) (by
    intro left right
    obtain ⟨first,rfl⟩ := Quotient.exists_rep left
    obtain ⟨second,rfl⟩ := Quotient.exists_rep right
    have commute : suspendLoop (GenLoop.transAt 0 second first) =
        GenLoop.transAt 0 (suspendLoop second) (suspendLoop first) := by
      apply GenLoop.ext
      intro point
      have starts (value : I) : Fin.init (Function.update point 0 value) =
          Function.update (Fin.init point) 0 value := Fin.init_update_castSucc point 0 value
      have ends (value : I) : Function.update point 0 value (Fin.last (k+1)) =
          point (Fin.last (k+1)) := Function.update_of_ne (Fin.last_pos.ne') _ _
      change circleMap base (GenLoop.transAt 0 second first (Fin.init point), _) = _
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      change circleMap base ((if (point 0 : ℝ) ≤ 1 / 2 then _ else _), _) =
        if (point 0 : ℝ) ≤ 1 / 2 then
          circleMap base (second.val (Fin.init (Function.update point 0 _)), Function.update point 0 _ _)
        else circleMap base (first.val (Fin.init (Function.update point 0 _)), Function.update point 0 _ _)
      simp only [starts, ends]
      split <;> rfl
    have sourceProduct := p142_l33 k base first second
    have targetProduct := p142_l33 (k+1) (equator base) (suspendLoop first) (suspendLoop second)
    exact (congrArg (suspendClass base (k+1)) sourceProduct).trans
      ((congrArg Quotient.mk' commute).trans targetProduct.symm))

def latitudeNorm (vector : ℝ × Rn (n+1)) : ℝ := Real.sqrt (vector.1 ^ 2 + ‖vector.2‖ ^ 2)

lemma latitudeNormPositive {vector : ℝ × Rn (n+1)} (nonzero : vector ≠ 0) :
    0 < latitudeNorm vector := by
  apply Real.sqrt_pos.mpr
  by_contra small
  have height : vector.1 ^ 2 = 0 := by nlinarith [sq_nonneg vector.1, sq_nonneg ‖vector.2‖]
  have radius : ‖vector.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg vector.1, sq_nonneg ‖vector.2‖]
  exact nonzero (Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp height)
    (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp radius)))

lemma scaledToSphere {vector : ℝ × Rn (n+1)} (nonzero : vector ≠ 0) :
    ((latitudeNorm vector)⁻¹ • vector).1 ^ 2 + ‖((latitudeNorm vector)⁻¹ • vector).2‖ ^ 2 = 1 := by
  have positive := latitudeNormPositive nonzero
  have square : latitudeNorm vector ^ 2 = vector.1 ^ 2 + ‖vector.2‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos positive, mul_pow]
  rw [← mul_add, ← square, ← mul_pow, inv_mul_cancel₀ positive.ne', one_pow]

lemma segmentNonzero (first second : LatitudeSphere n)
    (sameSide : 0 ≤ first.val.1 * second.val.1)
    (together : first.val.1 = 0 → second.val.1 = 0 → first = second) (time : I) :
    (1 - (time : ℝ)) • first.val + (time : ℝ) • second.val ≠ 0 := by
  intro vanish
  have nonzero (point : LatitudeSphere n) : point.val ≠ 0 := by
    intro zero
    have unit := point.property
    rw [zero] at unit
    simp at unit
  have height : (1 - (time : ℝ)) * first.val.1 + time * second.val.1 = 0 := congrArg Prod.fst vanish
  obtain ⟨low,high⟩ := time.2
  have left : (1 - (time : ℝ)) * first.val.1 ^ 2 = 0 := by
    have scaled := congrArg (· * first.val.1) height
    nlinarith [mul_nonneg low sameSide, mul_nonneg (sub_nonneg.mpr high) (sq_nonneg first.val.1)]
  have right : (time : ℝ) * second.val.1 ^ 2 = 0 := by
    have scaled := congrArg (· * second.val.1) height
    nlinarith [mul_nonneg (sub_nonneg.mpr high) sameSide, mul_nonneg low (sq_nonneg second.val.1)]
  rcases mul_eq_zero.mp left with start | start
  · rw [start, show (time : ℝ) = 1 by linarith] at vanish
    exact nonzero second (by simpa using vanish)
  rcases mul_eq_zero.mp right with stop | stop
  · rw [stop] at vanish
    exact nonzero first (by simpa using vanish)
  rw [← together (pow_eq_zero_iff two_ne_zero |>.mp start)
    (pow_eq_zero_iff two_ne_zero |>.mp stop), ← add_smul] at vanish
  exact nonzero first (by simpa using vanish)

-- Points of the sphere that are nowhere opposite move along the normalized segment.
theorem nearbyHomotopic {T : Type*} [TopologicalSpace T] (first second : C(T,LatitudeSphere n))
    (sameSide : ∀ point, 0 ≤ (first point).val.1 * (second point).val.1)
    (together : ∀ point, (first point).val.1 = 0 → (second point).val.1 = 0 →
      first point = second point) (fixed : Set T)
    (agree : ∀ point ∈ fixed, first point = second point) :
    first.HomotopicRel second fixed := by
  let segment (pair : I × T) : ℝ × Rn (n+1) :=
    (1 - (pair.1 : ℝ)) • (first pair.2).val + (pair.1 : ℝ) • (second pair.2).val
  have nonzero (pair) : segment pair ≠ 0 :=
    segmentNonzero _ _ (sameSide pair.2) (together pair.2) pair.1
  have continuousSegment : Continuous segment := by fun_prop
  have continuousNorm : Continuous (fun pair => latitudeNorm (segment pair)) := by
    unfold latitudeNorm
    fun_prop
  have still (point : LatitudeSphere n) : (latitudeNorm point.val)⁻¹ • point.val = point.val := by
    rw [latitudeNorm, point.property, Real.sqrt_one, inv_one, one_smul]
  refine ⟨{ toFun := fun pair => ⟨(latitudeNorm (segment pair))⁻¹ • segment pair,
              scaledToSphere (nonzero pair)⟩
            continuous_toFun := Continuous.subtype_mk
              ((continuousNorm.inv₀ fun pair => (latitudeNormPositive (nonzero pair)).ne').smul
                continuousSegment) _
            map_zero_left := fun point => Subtype.ext (by
              have start : segment (0,point) = (first point).val := by simp [segment]
              simp only [start, still])
            map_one_left := fun point => Subtype.ext (by
              have stop : segment (1,point) = (second point).val := by simp [segment]
              simp only [stop, still])
            prop' := ?_ }⟩
  intro time point inside
  apply Subtype.ext
  have rest : segment (time,point) = (first point).val := by
    simp only [segment, ← agree point inside]
    rw [← add_smul, sub_add_cancel, one_smul]
  change (latitudeNorm (segment (time,point)))⁻¹ • segment (time,point) = (first point).val
  rw [rest, still]

lemma suspendEquator (map : C(↥(UnitSphere m),↥(UnitSphere n))) (base : ↥(UnitSphere m)) :
    SuspendSphereMap map (equator base) = equator (map base) := by
  have unit : ‖base.val‖ = 1 := base.property
  have nonzero : base.val ≠ 0 := by
    intro zero
    simp [zero] at unit
  refine Subtype.ext (Prod.ext rfl ?_)
  change radialMap map base.val = (map base).val
  have same : (⟨NormedSpace.normalize base.val, NormedSpace.norm_normalize nonzero⟩ :
      ↥(UnitSphere m)) = base := Subtype.ext (by simp [NormedSpace.normalize, unit])
  rw [radialMap, dif_pos nonzero, same, unit, one_smul]

lemma circleReturns (base point : ↥(UnitSphere n)) (time : I)
    (flat : Real.sin (2 * Real.pi * time) = 0) (turn : Real.cos (2 * Real.pi * time) = 1) :
    circleMap base (point,time) = equator base :=
  Subtype.ext (by simp [circleMap, circlePoint, equator, flat, turn])

lemma circleCrosses (base point : ↥(UnitSphere n)) (time : I)
    (flat : Real.sin (2 * Real.pi * time) = 0) (turn : Real.cos (2 * Real.pi * time) = -1) :
    circleMap base (point,time) = equator point :=
  Subtype.ext (by simp [circleMap, circlePoint, equator, flat, turn])

-- The suspended map agrees with the suspension of classes on every cube representative.
theorem suspensionNatural (map : C(↥(UnitSphere m),↥(UnitSphere n))) {base : ↥(UnitSphere m)}
    {k : ℕ} (loop : ↥(GenLoop (Fin k) ↥(UnitSphere m) base)) :
    ((SuspendSphereMap map).comp (suspendLoop loop).val).HomotopicRel
      (suspendLoop (loopImage map loop)).val (Cube.boundary (Fin (k+1))) := by
  have meet (point : Fin (k+1) → I)
      (flat : ((SuspendSphereMap map) ((suspendLoop loop).val point)).val.1 = 0) :
      SuspendSphereMap map ((suspendLoop loop).val point) =
        (suspendLoop (loopImage map loop)).val point := by
    change Real.sin (2 * Real.pi * point (Fin.last k)) *
      (‖(loop.val (Fin.init point)).val - base.val‖ / 2) = 0 at flat
    change SuspendSphereMap map (circleMap base (loop.val (Fin.init point), point (Fin.last k))) =
      circleMap (map base) (map (loop.val (Fin.init point)), point (Fin.last k))
    rcases mul_eq_zero.mp flat with level | short
    · rcases Real.sin_eq_zero_iff_cos_eq.mp level with turn | turn
      · rw [circleReturns _ _ _ level turn, circleReturns _ _ _ level turn, suspendEquator]
      · rw [circleCrosses _ _ _ level turn, circleCrosses _ _ _ level turn, suspendEquator]
    · have same : loop.val (Fin.init point) = base :=
        Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
      rw [same, circleBase, circleBase, suspendEquator]
  apply nearbyHomotopic
  · intro point
    change 0 ≤ Real.sin (2 * Real.pi * point (Fin.last k)) *
      (‖(loop.val (Fin.init point)).val - base.val‖ / 2) *
        (Real.sin (2 * Real.pi * point (Fin.last k)) *
          (‖(map (loop.val (Fin.init point))).val - (map base).val‖ / 2))
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (by positivity)
  · exact fun point flat _ => meet point flat
  · intro point boundary
    change SuspendSphereMap map ((suspendLoop loop).val point) = _
    rw [(suspendLoop loop).property point boundary, suspendEquator]
    exact ((suspendLoop (loopImage map loop)).property point boundary).symm

theorem p212_l14 (base : ↥(UnitSphere n)) (k : ℕ) :
    ∃ suspension : HigherGroup (k+1) base →* HigherGroup (k+2) (equator base),
      ∀ {m : ℕ} (map : C(↥(UnitSphere m),↥(UnitSphere n))) {start : ↥(UnitSphere m)}
        (based : map start = base) (loop : ↥(GenLoop (Fin (k+1)) ↥(UnitSphere m) start)),
        ∃ representative : ↥(GenLoop (Fin (k+2)) (LatitudeSphere n) (equator base)),
          representative.val = (SuspendSphereMap map).comp (suspendLoop loop).val ∧
          suspension ⟦⟨map.comp loop.val, fun point boundary =>
            (congrArg map (loop.property point boundary)).trans based⟩⟧ = ⟦representative⟧ := by
  refine ⟨suspensionHom base k, ?_⟩
  rintro m map start rfl loop
  refine ⟨⟨(SuspendSphereMap map).comp (suspendLoop loop).val, fun point boundary =>
    (congrArg (SuspendSphereMap map) ((suspendLoop loop).property point boundary)).trans
      (suspendEquator map start)⟩, rfl, ?_⟩
  exact Quotient.sound (suspensionNatural map loop).symm
abbrev SphereSuspensionHom := @p212_l14

end Laures.ABasicCourseInTopology.Chapter09
