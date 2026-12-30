import Laures.ABasicCourseInTopology.Chapter09.HigherGroups
import Laures.ABasicCourseInTopology.Chapter09.RelativeLifting

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter07 Chapter08 Set Topology
open scoped unitInterval Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

abbrev markedPoint (p : C(X,Y)) (x : X) : Fiber p (p x) := ⟨x,rfl⟩

structure MarkedLift (p : C(X,Y)) (x : X) (loop : ↥(GenLoop (Fin (n+1)) Y (p x))) where
  map : C(I × Box n,X)
  over : ∀ z, p (map z) = loop.val ((splitBox n).symm z)
  fixed : ∀ z ∈ horn (Fin n), map z = x

variable {p : C(X,Y)} {x : X} {a b : ↥(GenLoop (Fin (n+1)) Y (p x))}

lemma markedLiftExists (fibration : SerreFibration p) (x : X)
    (loop : ↥(GenLoop (Fin (n+1)) Y (p x))) : Nonempty (MarkedLift p x loop) := by
  let motion : C(I × Box n,Y) := loop.val.comp ⟨(splitBox n).symm,(splitBox n).symm.continuous⟩
  obtain ⟨lift,over,fixed⟩ := liftRelative fibration motion (fun _ => x) continuousOn_const (by
    intro z member
    exact (loop.property _ ((boxEdge z).mpr (Or.imp Or.inl id member))).symm)
  exact ⟨⟨lift,over,fun _ member => fixed member⟩⟩

def MarkedLift.top (lift : MarkedLift p x a) :
    ↥(GenLoop (Fin n) (Fiber p (p x)) (markedPoint p x)) :=
  ⟨⟨fun z => ⟨lift.map (1,z),(lift.over _).trans
    (a.property _ ((boxEdge (1,z)).mpr (.inl (.inr rfl))))⟩,
    (lift.map.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun z edge => Subtype.ext (lift.fixed (1,z) (.inr edge))⟩

-- The lifting direction stays first. Put the homotopy parameter in the
-- next coordinate so the two prescribed lifts are opposite side faces.
lemma liftComparison (first : MarkedLift p x a) (last : MarkedLift p x b)
    (fibration : SerreFibration p) (H : a.val.HomotopyRel b.val (Cube.boundary (Fin (n+1)))) :
    ∃ lift : C(I × Box (n+1),X),
      (∀ t s z, p (lift (t,(splitBox n).symm (s,z))) = H (s,(splitBox n).symm (t,z))) ∧
      (∀ t z, lift (t,(splitBox n).symm (0,z)) = first.map (t,z)) ∧
      (∀ t z, lift (t,(splitBox n).symm (1,z)) = last.map (t,z)) ∧
      ∀ t s z, (t,z) ∈ horn (Fin n) → lift (t,(splitBox n).symm (s,z)) = x := by
  let time (u : I × Box (n+1)) := u.2 0
  let point (u : I × Box (n+1)) : I × Box n := (u.1,(splitBox n u.2).2)
  have ht : Continuous time := (continuous_apply 0).comp continuous_snd
  have hp : Continuous point :=
    continuous_fst.prodMk (((splitBox n).continuous.comp continuous_snd).snd)
  let motion : C(I × Box (n+1),Y) :=
    ⟨fun u => H (time u,(splitBox n).symm (point u)),
      H.continuous.comp (ht.prodMk ((splitBox n).symm.continuous.comp hp))⟩
  let front := {u | time u = 0}
  let back := {u | time u = 1}
  let wall := point ⁻¹' horn (Fin n)
  have faces : horn (Fin (n+1)) = (front ∪ back) ∪ wall := by
    ext u
    have edge := boxEdge (splitBox n u.2)
    rw [Homeomorph.symm_apply_apply] at edge
    change (u.1 = 0 ∨ u.2 ∈ Cube.boundary (Fin (n+1))) ↔
      ((time u = 0 ∨ time u = 1) ∨ u.1 = 0 ∨ (splitBox n u.2).2 ∈ Cube.boundary (Fin n))
    rw [edge]
    exact or_left_comm
  let data (u : I × Box (n+1)) :=
    if time u = 0 then first.map (point u) else if time u = 1 then last.map (point u) else x
  have atFront (u) (h : time u = 0) : data u = first.map (point u) := if_pos h
  have atBack (u) (h : time u = 1) : data u = last.map (point u) := by
    simp [data,h]
  have atWall (u) (h : point u ∈ horn (Fin n)) : data u = x := by
    simp [data,first.fixed _ h,last.fixed _ h]
  have paste : ContinuousOn data (horn (Fin (n+1))) := by
    rw [faces]
    have left : ContinuousOn data front := (first.map.continuous.comp hp).continuousOn.congr atFront
    have right : ContinuousOn data back := (last.map.continuous.comp hp).continuousOn.congr atBack
    have side : ContinuousOn data wall := (continuous_const (y := x)).continuousOn.congr atWall
    have hf : IsClosed front := isClosed_eq ht continuous_const
    have hb : IsClosed back := isClosed_eq ht continuous_const
    have hw : IsClosed wall := ((isClosed_eq continuous_fst continuous_const).union
      ((closedBoundary (Fin n)).preimage continuous_snd)).preimage hp
    exact (left.union_of_isClosed right hf hb).union_of_isClosed side (hf.union hb) hw
  obtain ⟨lift,over,agrees⟩ := liftRelative fibration motion data paste (by
    rw [faces]
    intro u member
    change p (data u) = H (time u,(splitBox n).symm (point u))
    rcases member with (h|h)|h
    · change time u = 0 at h
      rw [atFront u h,h,H.apply_zero,first.over]
    · change time u = 1 at h
      rw [atBack u h,h,H.apply_one,last.over]
    · change point u ∈ horn (Fin n) at h
      have edge := (boxEdge (point u)).mpr (Or.imp Or.inl id h)
      rw [atWall u h,H.eq_fst _ edge,a.property _ edge])
  rw [faces] at agrees
  refine ⟨lift,fun t s z => over (t,(splitBox n).symm (s,z)),?_,?_,?_⟩
  · intro t z
    let u := (t,(splitBox n).symm (0,z))
    exact (agrees (show u ∈ (front ∪ back) ∪ wall from .inl (.inl rfl))).trans (atFront u rfl)
  · intro t z
    let u := (t,(splitBox n).symm (1,z))
    exact (agrees (show u ∈ (front ∪ back) ∪ wall from .inl (.inr rfl))).trans (atBack u rfl)
  · intro t s z h
    let u := (t,(splitBox n).symm (s,z))
    exact (agrees (show u ∈ (front ∪ back) ∪ wall from .inr h)).trans (atWall u h)

theorem figure_9_6 (fibration : SerreFibration p) (first : MarkedLift p x a)
    (last : MarkedLift p x b) (related : GenLoop.Homotopic a b) :
    GenLoop.Homotopic first.top last.top := by
  obtain ⟨H⟩ := related
  obtain ⟨lift,over,start,finish,wall⟩ := liftComparison first last fibration H
  have inFiber (s : I) (z : Box n) : p (lift (1,(splitBox n).symm (s,z))) = p x := by
    have edge := (boxEdge (1,z)).mpr (.inl (.inr rfl))
    exact (over 1 s z).trans ((H.eq_fst s edge).trans (a.property _ edge))
  refine ⟨{ toFun := fun u => ⟨lift (1,(splitBox n).symm u),inFiber u.1 u.2⟩
            continuous_toFun := (lift.continuous.comp
              (continuous_const.prodMk (splitBox n).symm.continuous)).subtype_mk _
            map_zero_left := fun z => Subtype.ext (start 1 z)
            map_one_left := fun z => Subtype.ext (finish 1 z)
            prop' := ?_ }⟩
  intro s z edge
  exact Subtype.ext ((wall 1 s z (.inr edge)).trans (first.fixed (1,z) (.inr edge)).symm)
abbrev TerminalFacesHomotopic := @figure_9_6

def p210_l08 (fibration : SerreFibration p) (x : X) (n : ℕ) :
    HigherGroup (n+1) (p x) → HigherGroup n (markedPoint p x) :=
  Quotient.map (fun a => (Classical.choice (markedLiftExists fibration x a)).top)
    fun a b related => figure_9_6 fibration (Classical.choice (markedLiftExists fibration x a))
      (Classical.choice (markedLiftExists fibration x b)) related
abbrev ConnectingMap := @p210_l08

lemma connectingOfLift (fibration : SerreFibration p) (lift : MarkedLift p x a) :
    ConnectingMap fibration x n ⟦a⟧ = ⟦lift.top⟧ :=
  Quotient.sound (figure_9_6 fibration (Classical.choice (markedLiftExists fibration x a)) lift
    (GenLoop.Homotopic.refl _))

end Laures.ABasicCourseInTopology.Chapter09
