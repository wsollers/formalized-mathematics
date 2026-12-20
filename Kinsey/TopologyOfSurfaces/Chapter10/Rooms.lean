import Kinsey.TopologyOfSurfaces.Chapter07.Bottle
import Kinsey.TopologyOfSurfaces.Chapter06.Collapse
import Kinsey.TopologyOfSurfaces.Chapter10.Balls

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter03 Chapter04 Chapter07 Function Set Topology
noncomputable section

abbrev I := unitInterval
abbrev Room := I × I × I
abbrev T3 := Circle × Circle × Circle

def coord (s : I) : ℝ := 2*s.val-1
def p219_l12 (x : Room) : ℝ × ℝ × ℝ := (coord x.1,coord x.2.1,coord x.2.2)
abbrev CenteredCubeCoordinates := p219_l12

theorem figure_10_16 :
    range p219_l12 = Icc (-1) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
    Injective p219_l12 ∧ Continuous p219_l12 ∧ coord 0 = -1 ∧ coord 1 = 1 ∧
    ∀ t, coord (unitInterval.symm t) = -coord t := by
  have bounds (s : I) : coord s ∈ Icc (-1) 1 := by
    unfold coord; constructor <;> linarith [s.property.1,s.property.2]
  have hit (x : ℝ) (h : x ∈ Icc (-1) 1) : ∃ t, coord t = x :=
    ⟨⟨(x+1)/2,by constructor <;> linarith [h.1,h.2]⟩,by simp [coord]; ring⟩
  have inj : Injective coord := by
    intro s t e
    unfold coord at e
    exact Subtype.ext (by linarith)
  refine ⟨?_,fun s t e => ?_,by unfold p219_l12 coord; fun_prop,
    by norm_num [coord],by norm_num [coord],fun t => by simp [coord]; ring⟩
  · ext ⟨x,y,z⟩
    constructor
    · rintro ⟨p,e⟩
      rw [← e]
      exact ⟨bounds _,bounds _,bounds _⟩
    · rintro ⟨hx,hy,hz⟩
      obtain ⟨s,rfl⟩ := hit x hx
      obtain ⟨t,rfl⟩ := hit y hy
      obtain ⟨u,rfl⟩ := hit z hz
      exact ⟨(s,t,u),rfl⟩
  · exact Prod.ext (inj (congrArg Prod.fst e)) (Prod.ext
      (inj (congrArg (fun q => q.2.1) e)) (inj (congrArg (fun q => q.2.2) e)))
abbrev CubeBoundsAndSigns := figure_10_16

theorem p218_l12 : ∃ R : Setoid (Solid 3),
    (∀ x y, R.r x y ↔ x = y ∨ (‖x.val‖ = 1 ∧ ‖y.val‖ = 1)) ∧
    Nonempty (Quotient R ≃ₜ Chapter02.UnitSphere 3) :=
  Chapter06.p139_l06_realization 3 (by decide)
abbrev ThreeSphereFromCollapsedBall := p218_l12

theorem p218_l12_sphere : Manifold 3 (Chapter02.UnitSphere 3) := by
  letI : Fact (Module.finrank ℝ (Chapter02.Point 4) = 3+1) :=
    ⟨by simp [Chapter02.Point,Chapter02.p013_l25]⟩
  exact ⟨inferInstance,fun x => roundOfChart x (stereographic' 3 (-x))
    (by simpa using ne_neg_of_mem_unit_sphere ℝ x)
    (stereographic'_target _) (Homeomorph.refl _)⟩
abbrev RoundThreeSphereIsManifold := p218_l12_sphere

def roomMap (p : Room) : T3 := (loopMap p.1,loopMap p.2.1,loopMap p.2.2)

lemma room_onto : Surjective roomMap := by
  rintro ⟨x,y,z⟩
  obtain ⟨a,rfl⟩ := loop_surj x
  obtain ⟨b,rfl⟩ := loop_surj y
  obtain ⟨c,rfl⟩ := loop_surj z
  exact ⟨(a,b,c),rfl⟩

theorem example_10_18_quotient :
    (∀ p q, roomMap p = roomMap q ↔
      ends p.1 q.1 ∧ ends p.2.1 q.2.1 ∧ ends p.2.2 q.2.2) ∧
    Nonempty (Quotient (Setoid.ker roomMap) ≃ₜ T3) := by
  have hc : Continuous roomMap := (loop_cont.comp continuous_fst).prodMk
    ((loop_cont.comp continuous_snd.fst).prodMk (loop_cont.comp continuous_snd.snd))
  exact ⟨fun p q => by simp only [roomMap,Prod.mk.injEq,loop_ker],
    ⟨compactModel hc room_onto⟩⟩
abbrev ThreeIndependentSeams := example_10_18_quotient

lemma circleTimes {X : Type} [TopologicalSpace X] (h : Surface X) :
    Manifold 3 (Circle × X) := by
  letI := h.1
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  refine ⟨inferInstance,?_⟩
  rintro ⟨z,x⟩
  let e := stereographic' 1 (-z : Metric.sphere (0 : ℂ) 1)
  have hz : z ∈ e.source := by
    change z ∈ (stereographic' 1 (-z : Metric.sphere (0 : ℂ) 1)).source
    rw [stereographic'_source]
    exact (Circle.neg_ne_self z).symm
  have full : e.target = univ := stereographic'_target _
  let a := (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr full)).trans
    (Homeomorph.Set.univ _)
  obtain ⟨U,hU,hx,⟨b⟩⟩ := (p071_l04 x).mp (h.2 x)
  let j : (Chapter02.Point 1 × Chapter02.Point 2) ≃L[ℝ] Chapter02.Point 3 :=
    ContinuousLinearEquiv.ofFinrankEq
      (by simp [Module.finrank_prod,Chapter02.Point,Chapter02.p013_l25])
  exact (p071_l04 _).mpr ⟨e.source ×ˢ U,e.open_source.prod hU,⟨hz,hx⟩,
    ⟨((Homeomorph.Set.prod _ _).trans (a.prodCongr b)).trans j.toHomeomorph⟩⟩

theorem example_10_18 : Manifold 3 T3 := circleTimes p071_l27
abbrev ThreeTorusHasBallCharts := example_10_18

def atEnd (s : I) := s = 0 ∨ s = 1

theorem figure_10_20 (p : Room) :
    roomMap p = roomMap (0,0,0) ↔ atEnd p.1 ∧ atEnd p.2.1 ∧ atEnd p.2.2 := by
  rw [example_10_18_quotient.1]
  simp [ends,atEnd]
abbrev AllCornersShareOneClass := figure_10_20

open scoped Classical in
private lemma representatives (a : I) :
    Nat.card {b : I // ends b a} = if atEnd a then 2 else 1 := by
  classical
  split
  · next h =>
    let f (i : Bool) : {b : I // ends b a} :=
      ⟨if i then 1 else 0,by rcases h with rfl|rfl <;> cases i <;> simp [ends]⟩
    have b : Bijective f := by
      constructor
      · intro i j e
        cases i <;> cases j <;> simp_all [f,Subtype.ext_iff]
      · rintro ⟨x,hx⟩
        have hx' : x = 0 ∨ x = 1 := by unfold ends at hx; unfold atEnd at h; grind
        rcases hx' with rfl|rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f b)]
    simp
  · next h =>
    let e : {b : I // ends b a} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨a,.inl rfl⟩
        left_inv := by
          rintro ⟨b,hb⟩
          apply Subtype.ext
          change a = b
          unfold ends at hb
          unfold atEnd at h
          grind
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp

open scoped Classical in
theorem p220_l03 (p : Room) :
    Nat.card {q : Room // roomMap q = roomMap p} =
      (if atEnd p.1 then 2 else 1) *
      ((if atEnd p.2.1 then 2 else 1) * (if atEnd p.2.2 then 2 else 1)) := by
  let e : {q : Room // roomMap q = roomMap p} ≃
      {a : I // ends a p.1} × {b : I // ends b p.2.1} × {c : I // ends c p.2.2} :=
    { toFun := fun q =>
        let h := (example_10_18_quotient.1 _ _).mp q.property
        (⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2⟩)
      invFun := fun q => ⟨(q.1.val,q.2.1.val,q.2.2.val),
        (example_10_18_quotient.1 _ _).mpr ⟨q.1.property,q.2.1.property,q.2.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_prod,representatives,representatives,representatives]
abbrev OneTwoFourOrEightRepresentatives := p220_l03

def walk (x y z : ℝ) : T3 := (Wrap x,Wrap y,Wrap z)

theorem exercise_10_6_walk (x y z a b c : ℝ) :
    walk x y z = walk a b c ↔
      ∃ i j k : ℤ, a = x+i ∧ b = y+j ∧ c = z+k := by
  simp only [walk,Prod.mk.injEq,p059_l08]
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
    exact ⟨i,j,k,hi,hj,hk⟩
  · rintro ⟨i,j,k,hi,hj,hk⟩
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
abbrev WalkReturnsExactlyAtLatticeDisplacements := exercise_10_6_walk

theorem exercise_10_6_front (x y z t : ℝ) :
    walk x y z = walk (x+t) y z ↔ ∃ k : ℤ, t = k := by
  simp [walk,p059_l08]
abbrev ForwardCopiesAtWholeRoomWidths := exercise_10_6_front

theorem exercise_10_6_up (x y z t : ℝ) :
    walk x y z = walk x y (z+t) ↔ ∃ k : ℤ, t = k := by
  simp [walk,p059_l08]
abbrev UpwardCopiesAtWholeRoomHeights := exercise_10_6_up

end
end Kinsey.TopologyOfSurfaces.Chapter10
