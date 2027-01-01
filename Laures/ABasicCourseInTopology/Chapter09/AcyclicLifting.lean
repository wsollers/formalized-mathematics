import Laures.ABasicCourseInTopology.Chapter09.Exactness

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter06 Chapter07 Chapter08 Set Topology
open scoped unitInterval Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X,Y)} {n : ℕ}

lemma liftHorn (fibration : SerreFibration p) (motion : C(I × Box n,Y)) (low : C(Box n,X))
    (wall : I × Box n → X) (continuous : ContinuousOn wall (Prod.snd ⁻¹' Cube.boundary (Fin n)))
    (lowOver : ∀ z, p (low z) = motion (0,z))
    (wallOver : ∀ u : I × Box n, u.2 ∈ Cube.boundary (Fin n) → p (wall u) = motion u)
    (seam : ∀ z ∈ Cube.boundary (Fin n), wall (0,z) = low z) :
    ∃ L : C(I × Box n,X), (∀ u, p (L u) = motion u) ∧ (∀ z, L (0,z) = low z) ∧
      ∀ u : I × Box n, u.2 ∈ Cube.boundary (Fin n) → L u = wall u := by
  let data (u : I × Box n) := if u.2 ∈ Cube.boundary (Fin n) then wall u else low u.2
  have side (u : I × Box n) (h : u.2 ∈ Cube.boundary (Fin n)) : data u = wall u := if_pos h
  have bottom (u : I × Box n) (h : u.1 = 0) : data u = low u.2 := by
    obtain ⟨t,z⟩ := u
    change t = 0 at h
    subst t
    by_cases edge : z ∈ Cube.boundary (Fin n)
    · exact (side _ edge).trans (seam z edge)
    · exact if_neg edge
  have paste : ContinuousOn data (horn (Fin n)) :=
    ((low.continuous.comp continuous_snd).continuousOn.congr bottom).union_of_isClosed
      (continuous.congr side) (isClosed_eq continuous_fst continuous_const)
      ((closedBoundary (Fin n)).preimage continuous_snd)
  obtain ⟨L,over,agrees⟩ := liftRelative fibration motion data paste (by
    rintro ⟨t,z⟩ (h|h)
    · change t = 0 at h
      subst t
      exact (congrArg p (bottom (0,z) rfl)).trans (lowOver z)
    · exact (congrArg p (side (t,z) h)).trans (wallOver _ h))
  exact ⟨L,over,fun z => (agrees (show (0,z) ∈ horn (Fin n) from .inl rfl)).trans (bottom (0,z) rfl),
    fun u h => (agrees (show u ∈ horn (Fin n) from .inr h)).trans (side u h)⟩

-- Prescribe the bottom of a cube, one pair of opposite faces and the
-- remaining walls.
lemma liftPrism (fibration : SerreFibration p) (motion : C(I × (I × Box n),Y))
    (low front back : C(I × Box n,X)) (wall : C(I × (I × Box n),X))
    (lowOver : ∀ t z, p (low (t,z)) = motion (0,t,z))
    (frontOver : ∀ s z, p (front (s,z)) = motion (s,0,z))
    (backOver : ∀ s z, p (back (s,z)) = motion (s,1,z))
    (wallOver : ∀ s t z, z ∈ Cube.boundary (Fin n) → p (wall (s,t,z)) = motion (s,t,z))
    (frontLow : ∀ z, front (0,z) = low (0,z)) (backLow : ∀ z, back (0,z) = low (1,z))
    (wallLow : ∀ t z, z ∈ Cube.boundary (Fin n) → wall (0,t,z) = low (t,z))
    (wallFront : ∀ s z, z ∈ Cube.boundary (Fin n) → front (s,z) = wall (s,0,z))
    (wallBack : ∀ s z, z ∈ Cube.boundary (Fin n) → back (s,z) = wall (s,1,z)) :
    ∃ L : C(I × (I × Box n),X), (∀ u, p (L u) = motion u) ∧ (∀ u, L (0,u) = low u) ∧
      (∀ s z, L (s,0,z) = front (s,z)) ∧ (∀ s z, L (s,1,z) = back (s,z)) ∧
      ∀ s t z, z ∈ Cube.boundary (Fin n) → L (s,t,z) = wall (s,t,z) := by
  let e := splitBox n
  let t (u : I × Box (n+1)) := (e u.2).1
  let z (u : I × Box (n+1)) := (e u.2).2
  have he : Continuous (fun u : I × Box (n+1) => e u.2) := e.continuous.comp continuous_snd
  have ht : Continuous t := he.fst
  have hz : Continuous z := he.snd
  let side (u : I × Box (n+1)) :=
    if t u = 0 then front (u.1,z u) else if t u = 1 then back (u.1,z u) else wall (u.1,t u,z u)
  have atFront (u) (h : t u = 0) : side u = front (u.1,z u) := if_pos h
  have atBack (u) (h : t u = 1) : side u = back (u.1,z u) := by simp [side,h]
  have atWall (u) (h : z u ∈ Cube.boundary (Fin n)) : side u = wall (u.1,t u,z u) := by
    by_cases h0 : t u = 0
    · rw [atFront u h0,h0,wallFront _ _ h]
    · by_cases h1 : t u = 1
      · rw [atBack u h1,h1,wallBack _ _ h]
      · exact (if_neg h0).trans (if_neg h1)
  have faces (u : I × Box (n+1)) : u.2 ∈ Cube.boundary (Fin (n+1)) ↔
      (t u = 0 ∨ t u = 1) ∨ z u ∈ Cube.boundary (Fin n) := by
    have edge := boxEdge (e u.2)
    rw [Homeomorph.symm_apply_apply] at edge
    exact edge
  have paste : ContinuousOn side (Prod.snd ⁻¹' Cube.boundary (Fin (n+1))) := by
    have l : ContinuousOn side {u | t u = 0} :=
      (front.continuous.comp (continuous_fst.prodMk hz)).continuousOn.congr atFront
    have r : ContinuousOn side {u | t u = 1} :=
      (back.continuous.comp (continuous_fst.prodMk hz)).continuousOn.congr atBack
    have w : ContinuousOn side (z ⁻¹' Cube.boundary (Fin n)) :=
      (wall.continuous.comp (continuous_fst.prodMk (ht.prodMk hz))).continuousOn.congr atWall
    have hl : IsClosed {u | t u = 0} := isClosed_eq ht continuous_const
    have hr : IsClosed {u | t u = 1} := isClosed_eq ht continuous_const
    exact ((l.union_of_isClosed r hl hr).union_of_isClosed w (hl.union hr)
      ((closedBoundary _).preimage hz)).mono (fun u h => (faces u).mp h)
  obtain ⟨L,over,bottom,walls⟩ := liftHorn fibration
    (motion.comp ⟨fun u => (u.1,e u.2),continuous_fst.prodMk he⟩)
    (low.comp ⟨e,e.continuous⟩) side paste (fun v => lowOver (e v).1 (e v).2) (by
      intro u h
      change p (side u) = motion (u.1,t u,z u)
      rcases (faces u).mp h with (h|h)|h
      · rw [atFront u h,h,frontOver]
      · rw [atBack u h,h,backOver]
      · rw [atWall u h,wallOver _ _ _ h]) (by
      intro v h
      change side (0,v) = low (t (0,v),z (0,v))
      rcases (faces (0,v)).mp h with (h|h)|h
      · rw [atFront _ h,h]; exact frontLow _
      · rw [atBack _ h,h]; exact backLow _
      · rw [atWall _ h]; exact wallLow _ _ h)
  have edge (v : I × Box n) (h : (v.1 = 0 ∨ v.1 = 1) ∨ v.2 ∈ Cube.boundary (Fin n)) (s : I) :
      L (s,e.symm v) = side (s,e.symm v) := walls _ ((boxEdge v).mpr h)
  refine ⟨L.comp ⟨fun u => (u.1,e.symm u.2),continuous_fst.prodMk
    (e.symm.continuous.comp continuous_snd)⟩,?_,?_,?_,?_,?_⟩
  · intro u
    exact (over (u.1,e.symm u.2)).trans (congrArg (fun v => motion (u.1,v)) (e.apply_symm_apply u.2))
  · intro u
    exact (bottom (e.symm u)).trans (congrArg low (e.apply_symm_apply u))
  · intro s z
    exact (edge (0,z) (.inl (.inl rfl)) s).trans (atFront (s,e.symm (0,z)) rfl)
  · intro s z
    exact (edge (1,z) (.inl (.inr rfl)) s).trans (atBack (s,e.symm (1,z)) rfl)
  · intro s r z h
    exact (edge (r,z) (.inr h) s).trans (atWall (s,e.symm (r,z)) h)

lemma injectiveInDegreeZero (injective : Function.Injective (OnComponents p)) (x : X) :
    Function.Injective (inducedMap p x 0) := by
  intro c d same
  obtain ⟨a,rfl⟩ := Quotient.exists_rep c
  obtain ⟨b,rfl⟩ := Quotient.exists_rep d
  obtain ⟨H⟩ : GenLoop.Homotopic (loopImage p a) (loopImage p b) := Quotient.exact same
  let o : Box 0 := fun i => i.elim0
  have joined : Joined (p (a.val o)) (p (b.val o)) := ⟨H.toHomotopy.evalAt o⟩
  have up : (ZerothHomotopy.mk (a.val o)) = ZerothHomotopy.mk (b.val o) :=
    injective (Quotient.sound joined)
  obtain ⟨path⟩ : Joined (a.val o) (b.val o) := Quotient.exact up
  refine Quotient.sound ⟨{ toFun := fun u => path u.1
                           continuous_toFun := path.continuous.comp continuous_fst
                           map_zero_left := fun z => path.source.trans (congrArg a.val (Subsingleton.elim _ _))
                           map_one_left := fun z => path.target.trans (congrArg b.val (Subsingleton.elim _ _))
                           prop' := fun t z edge => edge.choose.elim0 }⟩

theorem fiberGroupsVanish (fibration : SerreFibration p) (acyclic : AcyclicMap p) (x : X) (n : ℕ)
    (c : HigherGroup n (markedPoint p x)) : c = baseClass n (markedPoint p x) := by
  have injective : Function.Injective (inducedMap p x n) := by
    cases n with
    | zero => exact injectiveInDegreeZero acyclic.1.1 x
    | succ n => exact (acyclic.2 x n).1
  have trivial : inducedMap (fiberInclusion p x) (markedPoint p x) n c = baseClass n x := by
    apply injective
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    exact congrArg Quotient.mk' (show loopImage p (loopImage (fiberInclusion p x) a) =
      loopImage p GenLoop.const from GenLoop.ext _ _ fun z => (a.val z).property)
  obtain ⟨d,rfl⟩ := (p210_l18 fibration x c).mpr trivial
  exact (figure_9_7 fibration x d).mpr ((acyclic.2 x n).2 d)

private def shrink (n : ℕ) : C(I × Box n,Box n) := ⟨fun u i => σ u.1 * u.2 i,by fun_prop⟩
private lemma shrinkStart (z : Box n) : shrink n (0,z) = z := by funext i; simp [shrink]
private lemma shrinkEnd (z : Box n) : shrink n (1,z) = 0 := by funext i; simp [shrink]
private def backwards (n : ℕ) : C(I × Box n,I × Box n) :=
  ⟨fun u => (σ u.1,u.2),by fun_prop⟩

-- Pull both lifts to one fiber along a contraction of the cube. Their
-- difference bounds there. Lift the contraction backwards once more to
-- return that bounding homotopy to the original cube.
theorem liftsHomotopic (fibration : SerreFibration p) (acyclic : AcyclicMap p)
    (c d : C(Box n,X)) (same : ∀ z, p (c z) = p (d z))
    (edge : ∀ z ∈ Cube.boundary (Fin n), c z = d z) :
    ∃ K : C(I × Box n,X), (∀ t z, p (K (t,z)) = p (c z)) ∧ (∀ z, K (0,z) = c z) ∧
      (∀ z, K (1,z) = d z) ∧ ∀ t z, z ∈ Cube.boundary (Fin n) → K (t,z) = c z := by
  let x := c 0
  let D := c.comp (shrink n)
  obtain ⟨E,over,start,wall⟩ := liftHorn fibration (p.comp D) d D D.continuous.continuousOn
    (fun z => ((congrArg (fun v => p (c v)) (shrinkStart z)).trans (same z)).symm)
    (fun _ _ => rfl) (fun z h => (congrArg c (shrinkStart z)).trans (edge z h))
  have DEnd (z : Box n) : D (1,z) = x := congrArg c (shrinkEnd z)
  let e : ↥(GenLoop (Fin n) (Fiber p (p x)) (markedPoint p x)) :=
    ⟨⟨fun z => ⟨E (1,z),(over (1,z)).trans (congrArg p (DEnd z))⟩,
      (E.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      fun z h => Subtype.ext ((wall (1,z) h).trans (DEnd z))⟩
  obtain ⟨N⟩ : GenLoop.Homotopic GenLoop.const e :=
    Quotient.exact (fiberGroupsVanish fibration acyclic x n ⟦e⟧).symm
  let low : C(I × Box n,X) := ⟨fun u => (N u).val,N.continuous.subtype_val⟩
  obtain ⟨L,Lover,_,front,back,sides⟩ := liftPrism fibration
    (p.comp ((D.comp (backwards n)).comp ⟨fun u => (u.1,u.2.2),by fun_prop⟩))
    low (D.comp (backwards n)) (E.comp (backwards n))
    ((D.comp (backwards n)).comp ⟨fun u => (u.1,u.2.2),by fun_prop⟩)
    (fun t z => by
      change p (N (t,z)).val = p (D (σ 0,z))
      rw [unitInterval.symm_zero,DEnd]
      exact (N (t,z)).property)
    (fun _ _ => rfl) (fun s z => over (σ s,z)) (fun _ _ _ _ => rfl)
    (fun z => by
      change D (σ 0,z) = (N (0,z)).val
      rw [unitInterval.symm_zero,DEnd,N.apply_zero]; rfl)
    (fun z => by
      change E (σ 0,z) = (N (1,z)).val
      rw [unitInterval.symm_zero,N.apply_one]; rfl)
    (fun t z h => by
      change D (σ 0,z) = (N (t,z)).val
      rw [unitInterval.symm_zero,DEnd,N.eq_fst t h]; rfl)
    (fun _ _ _ => rfl) (fun s z h => wall (σ s,z) h)
  have atEnd (z : Box n) : D (σ 1,z) = c z := by
    rw [unitInterval.symm_one]; exact congrArg c (shrinkStart z)
  refine ⟨L.comp ⟨fun u => (1,u),by fun_prop⟩,?_,?_,?_,?_⟩
  · exact fun t z => (Lover (1,t,z)).trans (congrArg p (atEnd z))
  · exact fun z => (front 1 z).trans (atEnd z)
  · intro z
    refine (back 1 z).trans ?_
    change E (σ 1,z) = d z
    rw [unitInterval.symm_one]
    exact start z
  · exact fun t z h => (sides 1 t z h).trans (atEnd z)

def cubeRim (n : ℕ) : C(↥(Cube.boundary (Fin n)),Box n) := ⟨Subtype.val,continuous_subtype_val⟩

theorem acyclicSurjective (fibration : SerreFibration p) (acyclic : AcyclicMap p) :
    Function.Surjective p := by
  intro y
  obtain ⟨c,hc⟩ := acyclic.1.2 (ZerothHomotopy.mk y)
  obtain ⟨x,rfl⟩ := Quotient.exists_rep c
  obtain ⟨path⟩ : Joined (p x) y := Quotient.exact hc
  obtain ⟨L,over,_⟩ := fibration.2 0 (ContinuousMap.const _ x)
    ⟨fun u => path u.1,path.continuous.comp continuous_fst⟩ (fun _ => path.source)
  exact ⟨L (1,fun i => i.elim0),(congrFun over _).trans path.target⟩

theorem cubeRimLifts (fibration : SerreFibration p) (acyclic : AcyclicMap p) (n : ℕ) :
    LeftLifting (cubeRim n) p := by
  intro top bottom square
  have compatible (z : ↥(Cube.boundary (Fin n))) : p (top z) = bottom z.val :=
    DFunLike.congr_fun square z
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := acyclicSurjective fibration acyclic (bottom fun i => i.elim0)
    exact ⟨ContinuousMap.const _ x,ContinuousMap.ext fun z => z.property.choose.elim0,
      ContinuousMap.ext fun z => hx.trans (congrArg bottom (Subsingleton.elim _ _))⟩
  | succ n =>
    let e := splitBox n
    have inRim (u : I × Box n) (h : (u.1 = 0 ∨ u.1 = 1) ∨ u.2 ∈ Cube.boundary (Fin n)) :
        e.symm u ∈ Cube.boundary (Fin (n+1)) := (boxEdge u).mpr h
    let prescribed : C(↥(horn (Fin n)),X) :=
      top.comp ⟨fun u => ⟨e.symm u.val,inRim u.val (Or.imp Or.inl id u.property)⟩,
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨L,Lover,agrees⟩ := (remark_9_5_2_corrected.mp fibration).2 n
      (bottom.comp ⟨e.symm,e.symm.continuous⟩) prescribed (fun u => compatible _)
    let roof : C(Box n,X) := top.comp ⟨fun z => ⟨e.symm (1,z),inRim (1,z) (.inl (.inr rfl))⟩,
      (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    obtain ⟨K,Kover,first,last,sides⟩ := liftsHomotopic fibration acyclic
      (L.comp ⟨fun z => (1,z),by fun_prop⟩) roof
      (fun z => (congrFun Lover (1,z)).trans
        (compatible ⟨e.symm (1,z),inRim (1,z) (.inl (.inr rfl))⟩).symm)
      (fun z h => agrees ⟨(1,z),.inr h⟩)
    obtain ⟨M,Mover,_,front,back,wall⟩ := liftPrism fibration
      ((bottom.comp ⟨e.symm,e.symm.continuous⟩).comp ⟨Prod.snd,continuous_snd⟩) L
      (L.comp ⟨fun u => (0,u.2),by fun_prop⟩) K (L.comp ⟨Prod.snd,continuous_snd⟩)
      (fun t z => congrFun Lover (t,z)) (fun _ z => congrFun Lover (0,z))
      (fun s z => (Kover s z).trans (congrFun Lover (1,z))) (fun _ t z _ => congrFun Lover (t,z))
      (fun _ => rfl) first (fun _ _ _ => rfl) (fun _ _ _ => rfl) sides
    refine ⟨M.comp ⟨fun v => (1,e v),by fun_prop⟩,ContinuousMap.ext ?_,ContinuousMap.ext ?_⟩
    · rintro ⟨v,h⟩
      obtain ⟨⟨t,z⟩,rfl⟩ := e.symm.surjective v
      change M (1,e (e.symm (t,z))) = top _
      rw [e.apply_symm_apply]
      rcases (boxEdge (t,z)).mp h with (h|h)|h
      · change t = 0 at h
        subst t
        exact (front 1 z).trans (agrees ⟨(0,z),.inl rfl⟩)
      · change t = 1 at h
        subst t
        exact (back 1 z).trans (last z)
      · exact (wall 1 t z h).trans (agrees ⟨(t,z),.inr h⟩)
    · intro v
      exact (Mover (1,e v)).trans (congrArg bottom (e.symm_apply_apply v))

end Laures.ABasicCourseInTopology.Chapter09
