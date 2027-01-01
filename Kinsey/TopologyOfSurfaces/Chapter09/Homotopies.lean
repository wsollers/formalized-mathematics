import Kinsey.TopologyOfSurfaces.Chapter03.Wrapping
import Mathlib.Topology.Homotopy.Contractible

namespace Kinsey.TopologyOfSurfaces.Chapter09
open unitInterval Set
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev definition_9_1 (f g : C(X, Y)) := f.Homotopic g
abbrev MapsHomotopic := @definition_9_1

-- Joint continuity: added because of Errata Kinsey-042.
theorem p190_l22 (f g : C(X, Y)) :
    f.Homotopic g ↔ ∃ F : C(X × I, Y), (∀ x, F (x,0) = f x) ∧ ∀ x, F (x,1) = g x := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨fun p => H p.swap, H.continuous.comp continuous_swap⟩, H.apply_zero, H.apply_one⟩
  · rintro ⟨F,h,k⟩
    exact ⟨⟨⟨fun p => F p.swap, F.continuous.comp continuous_swap⟩,h,k⟩⟩
abbrev JointCylinderDescription := @p190_l22

theorem p190_l19 {f g : C(X, Y)} (H : f.Homotopy g) :
    (∀ t, Continuous fun x => H (t,x)) ∧ ∀ x, Continuous fun t => H (t,x) :=
  ⟨fun t => (H.curry t).continuous,fun x => (H.evalAt x).continuous⟩
abbrev ContinuousTimeAndSpaceSections := @p190_l19

def ratio (s t : ℝ) := s*t / (s^2 + t^2)

theorem p190_l19_counterexample :
    (∀ s : ℝ, Continuous fun t : I => ratio s t) ∧
    (∀ t : I, Continuous fun s : ℝ => ratio s t) ∧
    ¬ Continuous (fun p : ℝ × I => ratio p.1 p.2) := by
  refine ⟨fun s => ?_,fun t => ?_,fun hc => ?_⟩
  · by_cases h : s = 0
    · simp [h,ratio]
      exact continuous_const
    · unfold ratio
      exact (continuous_const.mul continuous_subtype_val).div
        (continuous_const.add (continuous_subtype_val.pow 2)) fun _ =>
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  · by_cases h : (t : ℝ) = 0
    · simp [h,ratio]
      exact continuous_const
    · unfold ratio
      exact (continuous_id.mul continuous_const).div
        ((continuous_id.pow 2).add continuous_const) fun _ =>
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
  · have d : Continuous (fun t : I => ratio t t) :=
      hc.comp (continuous_subtype_val.prodMk continuous_id)
    obtain ⟨t,ht⟩ := intermediate_value_univ (a := (0 : I)) (b := 1) d
      (show (1/4 : ℝ) ∈ Icc (ratio (0 : I) (0 : I)) (ratio (1 : I) (1 : I)) by
        norm_num [ratio])
    change ratio t t = 1/4 at ht
    by_cases h : (t : ℝ) = 0
    · norm_num [h,ratio] at ht
    · have hp := sq_pos_of_ne_zero h
      have e := (div_eq_iff (add_pos hp hp).ne').mp ht
      nlinarith
abbrev SeparateContinuityMissesTheDiagonal := p190_l19_counterexample

def cloth (t : I) (p : Chapter03.Square) : (ℝ × ℝ) × ℝ :=
  ((p.1.val,p.2.val),p.1.val * (p.1.val - t.val))

theorem p191_l02 :
    Continuous (fun p : I × Chapter03.Square => cloth p.1 p.2) ∧
    (∀ t, Topology.IsEmbedding (cloth t)) ∧
    (∀ t s, cloth t (0,s) = cloth 0 (0,s)) ∧ cloth 0 ≠ cloth 1 := by
  have h : Continuous (fun p : I × Chapter03.Square => cloth p.1 p.2) := by
    unfold cloth
    fun_prop
  refine ⟨h,fun t => ?_,fun t s => ?_,fun e => ?_⟩
  · have hc : Continuous (cloth t) :=
      h.comp ((continuous_const (y := t)).prodMk continuous_id)
    refine (hc.isClosedEmbedding
      (fun x y he => ?_)).isEmbedding
    have a : (x.1.val,x.2.val) = (y.1.val,y.2.val) := congrArg Prod.fst he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst a)) (Subtype.ext (congrArg Prod.snd a))
  · simp [cloth]
  · have he := congrArg Prod.snd (congrFun e (1,0))
    norm_num [cloth] at he
abbrev MovingEmbeddedRectangle := p191_l02

private def shrink (f : C(I, Y)) : (ContinuousMap.const I (f 0)).Homotopy f where
  toFun p := f (p.1 * p.2)
  continuous_toFun := f.continuous.comp (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _)
  map_zero_left := by simp
  map_one_left := by simp

theorem figure_9_1_2 (f g : C(I, Y)) :
    f.Homotopic g ↔ Joined (f 0) (g 0) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.evalAt 0⟩
  · rintro ⟨p⟩
    exact ⟨((shrink f).symm.trans (p.toHomotopyConst (Y := I))).trans (shrink g)⟩
abbrev FreeIntervalHomotopyCriterion := @figure_9_1_2

def quarter : C(Circle,Circle) :=
  ⟨fun z => Circle.exp (Real.pi/2) * z,continuous_const.mul continuous_id⟩

def p191_l13 : (ContinuousMap.id Circle).Homotopy quarter where
  toFun p := Circle.exp (Real.pi/2 * p.1.val) * p.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp [quarter]
abbrev GrowQuarterTurn := p191_l13

theorem p191_l09 (s t : I) :
    p191_l13 (t,Chapter03.loopMap s) =
      Circle.exp (2*Real.pi*s.val + Real.pi/2*t.val) ∧
    quarter (Chapter03.loopMap s) = Circle.exp (2*Real.pi*s.val + Real.pi/2) := by
  constructor <;> rw [Circle.exp_add,mul_comm] <;> rfl
abbrev TurnInAngularCoordinates := p191_l09

theorem p191_l18 : quarter.Homotopic (ContinuousMap.id Circle) := ⟨p191_l13.symm⟩
abbrev QuarterTurnHomotopicToIdentity := p191_l18

abbrev p192_l32 (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩
abbrev SubspaceInclusion := @p192_l32
abbrev inclusion := @p192_l32

def definition_9_3 (A : Set X) (r : C(X,A)) := ∀ a : A, r a = a
abbrev Retraction := @definition_9_3

theorem p192_l30 {A : Set X} {r : C(X,A)} (h : Retraction A r) : Function.Surjective r :=
  fun a => ⟨a,h a⟩
abbrev OntoTheRetract := @p192_l30

theorem p192_l34 (A : Set X) (r : C(X,A)) :
    Retraction A r ↔ r.comp (inclusion A) = ContinuousMap.id A :=
  ⟨fun h => ContinuousMap.ext h,fun h => DFunLike.congr_fun h⟩
abbrev RetractAfterInclusion := @p192_l34

theorem p192_l35 (A : Set X) (r : C(X,A)) (h : Retraction A r) :
    (inclusion A).comp r = ContinuousMap.id X ↔ A = univ := by
  constructor
  · intro e
    exact eq_univ_of_forall fun x => (show (r x).val = x from DFunLike.congr_fun e x) ▸
      (r x).property
  · intro e
    apply ContinuousMap.ext
    intro x
    exact congrArg Subtype.val (h ⟨x,by rw [e]; trivial⟩)
abbrev InclusionAfterRetract := @p192_l35

def definition_9_4 (A : Set X) :=
  ∃ r : C(X,A), Retraction A r ∧ ((inclusion A).comp r).Homotopic (ContinuousMap.id X)
abbrev DeformationRetract := @definition_9_4

abbrev p194_l18_type (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :=
  Nonempty (ContinuousMap.HomotopyEquiv X Y)
abbrev HomotopyEquivalentSpaces := p194_l18_type

def pointMap (x : X) : C(X,↥({x} : Set X)) := ContinuousMap.const _ ⟨x,rfl⟩

theorem p195_l03 (x : X) : Retraction {x} (pointMap x) :=
  fun _ => Subsingleton.elim _ _
abbrev RetractionToAnyPoint := @p195_l03

lemma point_iff (x : X) :
    DeformationRetract {x} ↔ (ContinuousMap.const X x).Homotopic (ContinuousMap.id X) := by
  constructor
  · rintro ⟨r,_,h⟩
    have e : (inclusion {x}).comp r = ContinuousMap.const X x :=
      ContinuousMap.ext fun y => (r y).property
    exact e ▸ h
  · exact fun h => ⟨pointMap x,p195_l03 x,h⟩

theorem definition_9_4_point (X : Type) [TopologicalSpace X] :
    ContractibleSpace X ↔ ∃ x : X, DeformationRetract {x} := by
  rw [contractible_iff_id_nullhomotopic]
  exact exists_congr fun x => ⟨fun h => (point_iff x).2 h.symm,fun h => ((point_iff x).1 h).symm⟩
abbrev ContractibilityByRetraction := definition_9_4_point

theorem p193_l06 : DeformationRetract ({0} : Set I) ∧ ContractibleSpace I := by
  have h := (point_iff (0 : I)).2 ⟨shrink (ContinuousMap.id I)⟩
  exact ⟨h,(definition_9_4_point I).2 ⟨0,h⟩⟩
abbrev IntervalShrinksToZero := p193_l06

end
end Kinsey.TopologyOfSurfaces.Chapter09
