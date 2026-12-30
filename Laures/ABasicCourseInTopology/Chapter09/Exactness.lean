import Laures.ABasicCourseInTopology.Chapter09.Connecting

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter07 Chapter08 Set Topology
open scoped unitInterval

variable {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  {p : C(X,Y)} {n : ℕ}

def fiberInclusion (p : C(X,Y)) (x : X) : C(Fiber p (p x),X) :=
  ⟨Subtype.val,continuous_subtype_val⟩

abbrev baseClass (n : ℕ) (x : X) : HigherGroup n x :=
  ⟦(GenLoop.const : ↥(GenLoop (Fin n) X x))⟧

-- Keep the base class explicit: the same argument works for pointed
-- components in degree zero, where there is no multiplication.
theorem p210_l19 (fibration : SerreFibration p) (x : X) (c : HigherGroup n x)
    (null : inducedMap p x n c = baseClass n (p x)) :
    c ∈ range (inducedMap (fiberInclusion p x) (markedPoint p x) n) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep c
  have related : GenLoop.Homotopic (loopImage p a) GenLoop.const := Quotient.exact null
  obtain ⟨H⟩ := related
  obtain ⟨lift,over,fixed⟩ := liftRelative fibration H.toHomotopy.toContinuousMap
    (fun z => a.val z.2) (a.val.continuous.comp continuous_snd).continuousOn (by
      rintro ⟨t,z⟩ (low|edge)
      · change t = 0 at low
        subst t
        exact (H.apply_zero z).symm
      · exact (H.eq_fst t edge).symm)
  let top : ↥(GenLoop (Fin n) (Fiber p (p x)) (markedPoint p x)) :=
    ⟨⟨fun z => ⟨lift (1,z),(over (1,z)).trans (H.apply_one z)⟩,
      (lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      fun z edge => Subtype.ext ((fixed (show (1,z) ∈ horn (Fin n) from .inr edge)).trans
        (a.property z edge))⟩
  refine ⟨⟦top⟧,Eq.symm (Quotient.sound ?_)⟩
  change GenLoop.Homotopic a (loopImage (fiberInclusion p x) top)
  exact ⟨{ toFun := lift
           continuous_toFun := lift.continuous
           map_zero_left := fun z => fixed (show (0,z) ∈ horn (Fin n) from .inl rfl)
           map_one_left := fun _ => rfl
           prop' := fun t z edge => fixed (show (t,z) ∈ horn (Fin n) from .inr edge) }⟩
abbrev KernelOfProjectionLiftsToFiber := @p210_l19

lemma cylinderLoop (x : X) (map : C(I × Box n,X))
    (fixed : ∀ z ∈ horn (Fin n), map z = x) (top : ∀ z, map (1,z) = x) :
    ∃ a : ↥(GenLoop (Fin (n+1)) X x), ∀ z, a.val ((splitBox n).symm z) = map z := by
  refine ⟨⟨map.comp ⟨splitBox n,(splitBox n).continuous⟩,?_⟩,?_⟩
  · intro u edge
    change map (splitBox n u) = x
    have faces := boxEdge (splitBox n u)
    rw [Homeomorph.symm_apply_apply] at faces
    rcases faces.mp edge with (low|high)|side
    · exact fixed _ (.inl low)
    · have endFace : splitBox n u = (1,(splitBox n u).2) := Prod.ext high rfl
      exact (congrArg map endFace).trans (top _)
    · exact fixed _ (.inr side)
  · intro z
    exact congrArg map ((splitBox n).apply_symm_apply z)

theorem p210_l18 (fibration : SerreFibration p) (x : X)
    (c : HigherGroup n (markedPoint p x)) :
    c ∈ range (ConnectingMap fibration x n) ↔
      inducedMap (fiberInclusion p x) (markedPoint p x) n c = baseClass n x := by
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep d
    obtain ⟨lift⟩ := markedLiftExists fibration x a
    rw [connectingOfLift fibration lift]
    apply Eq.symm
    apply Quotient.sound
    change GenLoop.Homotopic GenLoop.const (loopImage (fiberInclusion p x) lift.top)
    exact ⟨{ toFun := lift.map
             continuous_toFun := lift.map.continuous
             map_zero_left := fun z => lift.fixed (0,z) (.inl rfl)
             map_one_left := fun _ => rfl
             prop' := fun t z edge => lift.fixed (t,z) (.inr edge) }⟩
  · intro null
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    have related : GenLoop.Homotopic (loopImage (fiberInclusion p x) a) GenLoop.const :=
      Quotient.exact null
    obtain ⟨H⟩ := related.symm
    have fixed : ∀ z ∈ horn (Fin n), H z = x := by
      rintro ⟨t,z⟩ (low|side)
      · change t = 0 at low
        subst t
        exact H.apply_zero z
      · exact H.eq_fst t side
    obtain ⟨b,reads⟩ := cylinderLoop (p x) (p.comp H.toHomotopy.toContinuousMap)
      (fun z h => congrArg p (fixed z h))
      (fun z => (congrArg p (H.apply_one z)).trans (a.val z).property)
    let lift : MarkedLift p x b :=
      ⟨H.toHomotopy.toContinuousMap,fun z => (reads z).symm,fixed⟩
    have endpoint : lift.top = a := GenLoop.ext _ _ fun z => Subtype.ext (H.apply_one z)
    exact ⟨⟦b⟧,(connectingOfLift fibration lift).trans (congrArg Quotient.mk' endpoint)⟩
abbrev ImageOfConnectingMap := @p210_l18

private def speed (s t : I) : I := projIcc 0 1 zero_le_one ((1 + s.val) * t.val)

private lemma speedEdge (s t : I) (edge : t = 0 ∨ t = 1) : speed s t = t := by
  rcases edge with rfl|rfl
  · simp [speed]
  · unfold speed
    rw [show (1 : I).val = 1 from rfl,mul_one]
    exact projIcc_of_right_le zero_le_one (by linarith [s.property.1])

private lemma changeSpeed {y : Y} (a b : ↥(GenLoop (Fin (n+1)) Y y))
    (reads : ∀ t z, b.val ((splitBox n).symm (t,z)) =
      a.val ((splitBox n).symm (speed 1 t,z))) : GenLoop.Homotopic a b := by
  let run (s : I) (u : Box (n+1)) :=
    (splitBox n).symm (speed s (splitBox n u).1,(splitBox n u).2)
  refine ⟨{ toFun := fun pair => a.val (run pair.1 pair.2)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · have hs : Continuous (fun z : I × Box (n+1) => splitBox n z.2) :=
      (splitBox n).continuous.comp continuous_snd
    exact a.val.continuous.comp ((splitBox n).symm.continuous.comp ((continuous_projIcc.comp
      ((continuous_const.add continuous_fst.subtype_val).mul hs.fst.subtype_val)).prodMk hs.snd))
  · intro u
    simp [run,speed]
  · intro u
    exact (reads (splitBox n u).1 (splitBox n u).2).symm.trans
      (congrArg b.val ((splitBox n).symm_apply_apply u))
  · intro s u edge
    change a.val (run s u) = a.val u
    have faces := boxEdge (splitBox n u)
    rw [Homeomorph.symm_apply_apply] at faces
    refine (a.property _ ?_).trans (a.property u edge).symm
    apply (boxEdge _).mpr
    rcases faces.mp edge with endFace|side
    · left
      change speed s (splitBox n u).1 = 0 ∨ speed s (splitBox n u).1 = 1
      rw [speedEdge s _ endFace]
      exact endFace
    · exact Or.inr side

theorem figure_9_7 (fibration : SerreFibration p) (x : X) (c : HigherGroup (n+1) (p x)) :
    ConnectingMap fibration x n c = baseClass n (markedPoint p x) ↔
      c ∈ range (inducedMap p x (n+1)) := by
  constructor
  · intro null
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    obtain ⟨lift⟩ := markedLiftExists fibration x a
    rw [connectingOfLift fibration lift] at null
    have related : GenLoop.Homotopic lift.top GenLoop.const := Quotient.exact null
    obtain ⟨H⟩ := related
    let start : (ContinuousMap.const (Box n) x).Homotopy ((fiberInclusion p x).comp lift.top.val) :=
      { toFun := lift.map
        continuous_toFun := lift.map.continuous
        map_zero_left := fun z => lift.fixed (0,z) (.inl rfl)
        map_one_left := fun _ => rfl }
    let finish : ((fiberInclusion p x).comp lift.top.val).Homotopy (ContinuousMap.const (Box n) x) :=
      { toFun := fun u => (H u).val
        continuous_toFun := H.continuous.subtype_val
        map_zero_left := fun z => congrArg Subtype.val (H.apply_zero z)
        map_one_left := fun z => congrArg Subtype.val (H.apply_one z) }
    let splice := start.trans finish
    have fixed : ∀ z ∈ horn (Fin n), splice z = x := by
      rintro ⟨t,z⟩ (low|edge)
      · change t = 0 at low
        subst t
        exact splice.apply_zero z
      · unfold splice
        rw [ContinuousMap.Homotopy.trans_apply]
        split
        · exact lift.fixed _ (.inr edge)
        · exact congrArg Subtype.val (H.eq_snd _ edge)
    obtain ⟨b,reads⟩ := cylinderLoop x splice.toContinuousMap fixed splice.apply_one
    refine ⟨⟦b⟧,Eq.symm (Quotient.sound (changeSpeed a (loopImage p b) ?_))⟩
    intro t z
    change p (b.val ((splitBox n).symm (t,z))) = _
    rw [reads]
    change p ((start.trans finish) (t,z)) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · rename_i low
      change t.val ≤ 1 / 2 at low
      have doubled : (2 : ℝ) * t.val ∈ I :=
        (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨t.property.1,low⟩
      have clock : speed 1 t = ⟨2 * t.val,doubled⟩ := by
        unfold speed
        rw [show 1 + (1 : I).val = 2 by norm_num,projIcc_of_mem _ doubled]
      rw [clock]
      exact lift.over _
    · rename_i high
      change ¬ t.val ≤ 1 / 2 at high
      have clock : speed 1 t = 1 := by
        unfold speed
        rw [show 1 + (1 : I).val = 2 by norm_num]
        exact projIcc_of_right_le zero_le_one (by linarith)
      rw [clock,a.property _ ((boxEdge (1,z)).mpr (.inl (.inr rfl)))]
      exact (H _).property
  · rintro ⟨d,rfl⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep d
    let lift : MarkedLift p x (loopImage p a) :=
      ⟨a.val.comp ⟨(splitBox n).symm,(splitBox n).symm.continuous⟩,fun _ => rfl,
        fun z member => a.property _ ((boxEdge z).mpr (Or.imp Or.inl id member))⟩
    have top : lift.top = GenLoop.const := GenLoop.ext _ _ fun z =>
      Subtype.ext (a.property _ ((boxEdge (1,z)).mpr (.inl (.inr rfl))))
    exact (connectingOfLift fibration lift).trans (congrArg Quotient.mk' top)
abbrev KernelOfConnectingMap := @figure_9_7

-- The two images of a marked point in a pullback are propositionally,
-- not definitionally, equal. Use the square's equation at the boundary.
def imageAt (f : C(X,Y)) {x : X} {y : Y} (mark : f x = y)
    (a : ↥(GenLoop (Fin n) X x)) : ↥(GenLoop (Fin n) Y y) :=
  ⟨f.comp a.val,fun z edge => (congrArg f (a.property z edge)).trans mark⟩

def inducedAt (f : C(X,Y)) {x : X} {y : Y} (mark : f x = y) (n : ℕ) :
    HigherGroup n x → HigherGroup n y :=
  Quotient.map (imageAt f mark) fun _ _ related =>
    ContinuousMap.HomotopicRel.comp_continuousMap related f

def pullFiber (p : C(X,Y)) (along : C(B,Y)) (x : FiberProduct along p) :
    C(Fiber (BaseChange p along) x.val.1,Fiber p (p x.val.2)) :=
  ⟨fun z => ⟨z.val.val.2,z.val.property.symm.trans
    ((congrArg along (show z.val.val.1 = x.val.1 from z.property)).trans x.property)⟩,
    continuous_subtype_val.subtype_val.snd.subtype_mk _⟩

theorem p210_l10 (fibration : SerreFibration p) (along : C(B,Y))
    (x : FiberProduct along p) (n : ℕ) :
    let q := BaseChange p along
    let total := rightProjection along p
    let fiber := pullFiber p along x
    (∀ c : HigherGroup n (markedPoint q x),
      inducedMap total x n (inducedMap (fiberInclusion q x) (markedPoint q x) n c) =
        inducedMap (fiberInclusion p x.val.2) (markedPoint p x.val.2) n
          (inducedMap fiber (markedPoint q x) n c)) ∧
    (∀ c : HigherGroup n x, inducedAt along x.property n (inducedMap q x n c) =
      inducedMap p x.val.2 n (inducedMap total x n c)) ∧
    (∀ c : HigherGroup (n+1) (q x),
      inducedMap fiber (markedPoint q x) n (ConnectingMap (theorem_9_5_7 p along fibration) x n c) =
        ConnectingMap fibration x.val.2 n (inducedAt along x.property (n+1) c)) := by
  intro q total fiber
  refine ⟨?_,?_,?_⟩
  · intro c
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    rfl
  · intro c
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    exact congrArg Quotient.mk' (show imageAt along x.property (loopImage q a) =
      loopImage p (loopImage total a) from GenLoop.ext _ _ fun z => (a.val z).property)
  · intro c
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    have pulled := theorem_9_5_7 p along fibration
    obtain ⟨lift⟩ := markedLiftExists pulled x a
    let projected : MarkedLift p x.val.2 (imageAt along x.property a) :=
      ⟨total.comp lift.map,fun z => (lift.map z).property.symm.trans (congrArg along (lift.over z)),
        fun z member => congrArg total (lift.fixed z member)⟩
    rw [connectingOfLift pulled lift]
    exact (connectingOfLift fibration projected).symm
abbrev PullbackNaturality := @p210_l10

end Laures.ABasicCourseInTopology.Chapter09
