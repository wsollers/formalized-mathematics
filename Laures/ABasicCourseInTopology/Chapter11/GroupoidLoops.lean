import Laures.ABasicCourseInTopology.Chapter11.Groupoids
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite Topology MeasureTheory
open scoped unitInterval ContinuousMap
universe u

section Steps

-- Weights cut [0,1) into consecutive intervals, one for each vertex.
private def below {n : ℕ} (weights : GeometricSimplex n) (i : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.Iio i, weights j
private def upto {n : ℕ} (weights : GeometricSimplex n) (i : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.Iic i, weights j
private def Located {n : ℕ} (weights : GeometricSimplex n) (s : ℝ) (i : Fin (n + 1)) : Prop :=
  below weights i ≤ s ∧ s < upto weights i

private lemma uptoBelow {n : ℕ} (weights : GeometricSimplex n) {i j : Fin (n + 1)} (less : i < j) :
    upto weights i ≤ below weights j :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ member => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp member).trans_lt less))
    (fun _ _ _ => weights.property.1 _)

private lemma locatedUnique {n : ℕ} {weights : GeometricSimplex n} {s : ℝ} {i j : Fin (n + 1)}
    (first : Located weights s i) (second : Located weights s j) : i = j := by
  rcases lt_trichotomy i j with less | same | less
  · exact absurd (first.2.trans_le ((uptoBelow weights less).trans second.1)) (lt_irrefl _)
  · exact same
  · exact absurd (second.2.trans_le ((uptoBelow weights less).trans first.1)) (lt_irrefl _)

private lemma locatedExists {n : ℕ} (weights : GeometricSimplex n) {s : ℝ}
    (member : s ∈ Set.Ico (0 : ℝ) 1) : ∃ i, Located weights s i := by
  let reached := Finset.univ.filter fun i => below weights i ≤ s
  have start : (0 : Fin (n + 1)) ∈ reached := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have empty : Finset.Iio (0 : Fin (n + 1)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i less => absurd (Finset.mem_Iio.mp less) (Fin.not_lt_zero i)
    rw [below, empty, Finset.sum_empty]
    exact member.1
  let i := reached.max' ⟨0,start⟩
  refine ⟨i, (Finset.mem_filter.mp (reached.max'_mem ⟨0,start⟩)).2, ?_⟩
  by_contra large
  by_cases final : i = Fin.last n
  · apply large
    have total : upto weights i = 1 := by
      rw [final, upto]
      have whole : Finset.Iic (Fin.last n) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun j => Finset.mem_Iic.mpr (Fin.le_last j)
      rw [whole]
      exact weights.property.2
    exact total ▸ member.2
  · have less : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      fun equal => final (Fin.ext equal)
    let next : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ less⟩
    have same : below weights next = upto weights i := by
      unfold below upto
      congr 1
    have member' : next ∈ reached :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.trans_le (not_lt.mp large)⟩
    have bound := reached.le_max' next member'
    exact absurd bound (not_le.mpr (Fin.lt_def.mpr (Nat.lt_succ_self i.val)))

private lemma mapWeight {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (weights : GeometricSimplex m)
    (j : Fin (n + 1)) :
    stdSimplex.map f weights j = ∑ i with f i = j, weights i := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

private lemma mapSum {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (weights : GeometricSimplex m)
    (indices : Finset (Fin (n + 1))) :
    ∑ j ∈ indices, stdSimplex.map f weights j = ∑ i with f i ∈ indices, weights i := by
  simp only [mapWeight]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => f i ∈ indices)
    (t := indices) (g := f) (fun i member => (Finset.mem_filter.mp member).2)]
  refine Finset.sum_congr rfl fun j member => Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun same => ⟨same ▸ member, same⟩, fun both => both.2⟩

private lemma locatedMap {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) {weights : GeometricSimplex m}
    {s : ℝ} {i : Fin (m + 1)} (located : Located weights s i) :
    Located (stdSimplex.map f weights) s (f i) := by
  constructor
  · refine le_trans ?_ located.1
    rw [below, mapSum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j member => ?_)
      (fun _ _ _ => weights.property.1 _)
    have less := Finset.mem_Iio.mp (Finset.mem_filter.mp member).2
    exact Finset.mem_Iio.mpr (not_le.mp fun order => absurd (f.monotone order) (not_le.mpr less))
  · refine located.2.trans_le ?_
    rw [upto, upto, mapSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j member => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_Iic.mpr (f.monotone (Finset.mem_Iic.mp member))⟩)
      (fun _ _ _ => weights.property.1 _)

private lemma uptoContinuous {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun weights : GeometricSimplex n => upto weights i :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

end Steps

variable {G : Type u} [Groupoid.{u} G] (X : G)

-- A simplex upstairs is a diagram with an arrow from X to its first object.
private def Arrows : SSet.{u} where
  obj degree := Σ diagram : (nerve G).obj degree, X ⟶ diagram.obj 0
  map arrow := ↾fun simplex => ⟨(nerve G).map arrow simplex.1,
    simplex.2 ≫ simplex.1.map (homOfLE (Fin.zero_le (arrow.unop.toOrderHom 0)))⟩
  map_id degree := by
    refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
    obtain ⟨diagram,start⟩ := simplex
    exact congrArg (Sigma.mk (β := fun diagram : (nerve G).obj degree => X ⟶ diagram.obj 0) diagram)
      (show start ≫ diagram.map (𝟙 _) = start by rw [diagram.map_id, Category.comp_id])
  map_comp first second := by
    refine ConcreteCategory.hom_ext _ _ fun simplex => ?_
    obtain ⟨diagram,start⟩ := simplex
    exact congrArg (Sigma.mk (β := fun diagram : (nerve G).obj _ => X ⟶ diagram.obj 0)
      ((nerve G).map (first ≫ second) diagram))
      (show start ≫ diagram.map _ = (start ≫ diagram.map _) ≫ diagram.map _ by
        rw [Category.assoc, ← diagram.map_comp]; rfl)

private def turn (a : Aut X) : Arrows X ⟶ Arrows X where
  app degree := ↾fun simplex => ⟨simplex.1, a.inv ≫ simplex.2⟩
  naturality _ _ arrow := by
    ext simplex
    exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)

private abbrev Total := Glued (Arrows X)

private instance : MulAction (Aut X) (Total X) where
  smul a := mapGlued (turn X a)
  one_smul point := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram,start⟩,weights⟩ := piece
      change chart (X := Arrows X) (degree := degree) ⟨diagram,𝟙 X ≫ start⟩ weights = _
      rw [Category.id_comp]
      rfl
  mul_smul a b point := by
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram,start⟩,weights⟩ := piece
      change chart (X := Arrows X) (degree := degree) ⟨diagram,(a.inv ≫ b.inv) ≫ start⟩ weights =
        chart (X := Arrows X) (degree := degree) ⟨diagram,a.inv ≫ b.inv ≫ start⟩ weights
      rw [Category.assoc]

private lemma turnChart (a : Aut X) {degree : SimplexCategory}
    (simplex : (Arrows X).obj (op degree)) (weights : GeometricSimplex degree.len) :
    a • chart simplex weights =
      chart (X := Arrows X) (degree := degree) ⟨simplex.1,a.inv ≫ simplex.2⟩ weights := rfl

section Contraction

private def toUnder : Arrows X ⟶ nerve (Under X) where
  app degree := ↾fun simplex =>
    { obj := fun i => Under.mk (simplex.2 ≫ simplex.1.map (homOfLE (Fin.zero_le i)))
      map := fun {i j} arrow => Under.homMk (simplex.1.map arrow) (by
        change (simplex.2 ≫ simplex.1.map _) ≫ simplex.1.map _ = simplex.2 ≫ simplex.1.map _
        rw [Category.assoc, ← simplex.1.map_comp]
        rfl)
      map_id := fun i => Under.UnderMorphism.ext (simplex.1.map_id i)
      map_comp := fun first second => Under.UnderMorphism.ext (simplex.1.map_comp first second) }
  naturality source target arrow := by
    ext simplex
    refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j step => ?_)
    · change Under.mk ((simplex.2 ≫ simplex.1.map _) ≫ simplex.1.map _) =
        Under.mk (simplex.2 ≫ simplex.1.map _)
      rw [Category.assoc, ← simplex.1.map_comp]
      rfl
    · apply Under.UnderMorphism.ext
      simp only [Under.comp_right, Under.eqToHom_right]
      exact (Category.comp_id _).symm.trans (Category.id_comp _).symm

private def fromUnder : nerve (Under X) ⟶ Arrows X where
  app degree := ↾fun diagram => ⟨diagram ⋙ Under.forget X, (diagram.obj 0).hom⟩
  naturality source target arrow := by
    ext diagram
    exact Sigma.ext rfl (heq_of_eq (Under.w (diagram.map _)).symm)

private lemma underRetract : toUnder X ≫ fromUnder X = 𝟙 _ := by
  ext degree simplex
  obtain ⟨diagram,start⟩ := simplex
  refine Sigma.ext rfl (heq_of_eq ?_)
  change start ≫ diagram.map (𝟙 _) = start
  rw [diagram.map_id, Category.comp_id]

private instance totalContractible : ContractibleSpace (Total X) := by
  letI := ContractibleFromExtremeObject (Under.mk (𝟙 X)) (Or.inl ⟨Under.mkIdInitial⟩)
  apply (contractible_iff_id_nullhomotopic _).mpr
  have nullhomotopic := (contractible_iff_id_nullhomotopic (Glued (nerve (Under X)))).mp inferInstance
  have composite := (nullhomotopic.comp_right (mapGlued (fromUnder X))).comp_left
    (mapGlued (toUnder X))
  convert composite using 1
  ext point
  have same := (gluing.map_comp (toUnder X) (fromUnder X)).symm.trans
    ((congrArg (fun f => gluing.map f) (underRetract X)).trans (gluing.map_id _))
  have value := ConcreteCategory.congr_hom same point
  exact value.symm

end Contraction

section Labels

private abbrev Names := Σ Y : G, (X ⟶ Y)

private def nameAt {degree : SimplexCategory} (simplex : (Arrows X).obj (op degree))
    (i : Fin (degree.len + 1)) : Names X :=
  ⟨simplex.1.obj i, simplex.2 ≫ simplex.1.map (homOfLE (Fin.zero_le i))⟩

private lemma nameReindex {source target : SimplexCategory} (arrow : source ⟶ target)
    (simplex : (Arrows X).obj (op target)) (i : Fin (source.len + 1)) :
    nameAt X ((Arrows X).map arrow.op simplex) i = nameAt X simplex (arrow.toOrderHom i) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (simplex.2 ≫ simplex.1.map _) ≫ simplex.1.map _ = simplex.2 ≫ simplex.1.map _
  rw [Category.assoc, ← simplex.1.map_comp]
  rfl

-- The name over s does not depend on the chosen chart.
private def Name : Total X → Set.Ico (0 : ℝ) 1 → Names X → Prop :=
  Quot.lift (fun piece s name => ∃ i, Located piece.2 s i ∧ name = nameAt X piece.1.2 i) (by
    intro left right related
    cases related with
    | reindex arrow simplex weights =>
      funext s name
      apply propext
      constructor
      · rintro ⟨i,located,rfl⟩
        exact ⟨_, locatedMap arrow.toOrderHom located, nameReindex X arrow simplex i⟩
      · rintro ⟨j,located,rfl⟩
        obtain ⟨i,placed⟩ := locatedExists weights s.property
        refine ⟨i, placed, ?_⟩
        rw [nameReindex, locatedUnique located (locatedMap arrow.toOrderHom placed)])

private lemma nameExists (point : Total X) (s : Set.Ico (0 : ℝ) 1) : ∃ name, Name X point s name := by
  induction point using Quot.ind with
  | _ piece =>
    obtain ⟨i,located⟩ := locatedExists piece.2 s.property
    exact ⟨_,i,located,rfl⟩

private lemma nameUnique {point : Total X} {s : Set.Ico (0 : ℝ) 1} {first second : Names X}
    (one : Name X point s first) (two : Name X point s second) : first = second := by
  induction point using Quot.ind with
  | _ piece =>
    obtain ⟨i,located,rfl⟩ := one
    obtain ⟨j,placed,rfl⟩ := two
    rw [locatedUnique located placed]

private lemma nameTurn (a : Aut X) {point : Total X} {s : Set.Ico (0 : ℝ) 1} {name : Names X}
    (named : Name X point s name) : Name X (a • point) s ⟨name.1, a.inv ≫ name.2⟩ := by
  induction point using Quot.ind with
  | _ piece =>
    obtain ⟨i,located,rfl⟩ := named
    exact ⟨i,located,Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)⟩

private def differ (first second : Total X) : Set ℝ :=
  {s | ∃ member : s ∈ Set.Ico (0 : ℝ) 1,
    ¬ ∃ name, Name X first ⟨s,member⟩ name ∧ Name X second ⟨s,member⟩ name}

private lemma differSelf (point : Total X) : differ X point point = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro s ⟨member,none⟩
  obtain ⟨name,named⟩ := nameExists X point ⟨s,member⟩
  exact none ⟨name,named,named⟩

private def near (center : Total X) : Set (Total X) :=
  {point | volume (differ X point center) < 1 / 2}

private lemma locatedMove {n : ℕ} {weights moved : GeometricSimplex n} {s : ℝ} {i j : Fin (n + 1)}
    (located : Located weights s i) (placed : Located moved s j) (different : i ≠ j) :
    s ∈ ⋃ k, Set.uIcc (upto weights k) (upto moved k) := by
  rcases lt_or_gt_of_ne different with less | less
  · exact Set.mem_iUnion.mpr ⟨i, Set.mem_uIcc.mpr
      (Or.inr ⟨(uptoBelow moved less).trans placed.1, located.2.le⟩)⟩
  · exact Set.mem_iUnion.mpr ⟨j, Set.mem_uIcc.mpr
      (Or.inl ⟨(uptoBelow weights less).trans located.1, placed.2.le⟩)⟩

private lemma nearOpen (center : Total X) : IsOpen (near X center) := by
  apply (isQuotientMap_quot_mk (r := Identification (Arrows X))).isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  rintro ⟨degree,simplex⟩
  apply isOpen_iff_mem_nhds.mpr
  intro weights member
  let bound := fun moved : GeometricSimplex degree.len =>
    volume (differ X (chart simplex weights) center) +
      ∑ k, ENNReal.ofReal |upto moved k - upto weights k|
  have continuousBound : Continuous bound := continuous_const.add
    (continuous_finsetSum _ fun k _ => ENNReal.continuous_ofReal.comp
      (((uptoContinuous k).sub continuous_const).abs))
  have start : bound weights < 1 / 2 := by
    have same : bound weights = volume (differ X (chart simplex weights) center) := by
      simp [bound]
    exact same.trans_lt member
  filter_upwards [continuousBound.continuousAt.eventually (gt_mem_nhds start)] with moved small
  refine lt_of_le_of_lt ?_ small
  have covered : differ X (chart simplex moved) center ⊆
      differ X (chart simplex weights) center ∪
        ⋃ k, Set.uIcc (upto weights k) (upto moved k) := by
    rintro s ⟨inside,none⟩
    by_cases old : s ∈ differ X (chart simplex weights) center
    · exact Or.inl old
    right
    have agree : ∃ name, Name X (chart simplex weights) ⟨s,inside⟩ name ∧
        Name X center ⟨s,inside⟩ name := by
      by_contra absent
      exact old ⟨inside,absent⟩
    obtain ⟨name,⟨i,located,rfl⟩,named⟩ := agree
    obtain ⟨j,placed⟩ := locatedExists moved inside
    refine locatedMove located placed ?_
    rintro rfl
    exact none ⟨_,⟨i,placed,rfl⟩,named⟩
  refine (measure_mono covered).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  rw [Real.volume_interval]

private lemma nearDisjoint (center : Total X) (a : Aut X)
    (meet : ((a • ·) '' near X center ∩ near X center).Nonempty) : a = 1 := by
  obtain ⟨_,⟨point,first,rfl⟩,second⟩ := meet
  by_contra moved
  have covered : Set.Ico (0 : ℝ) 1 ⊆ differ X point center ∪ differ X (a • point) center := by
    intro s member
    by_contra neither
    have one : ∃ name, Name X point ⟨s,member⟩ name ∧ Name X center ⟨s,member⟩ name := by
      by_contra absent
      exact neither (Or.inl ⟨member,absent⟩)
    have two : ∃ name, Name X (a • point) ⟨s,member⟩ name ∧ Name X center ⟨s,member⟩ name := by
      by_contra absent
      exact neither (Or.inr ⟨member,absent⟩)
    obtain ⟨⟨target,arrow⟩,atPoint,atCenter⟩ := one
    obtain ⟨other,atTurned,again⟩ := two
    have same := (nameUnique X (nameTurn X a atPoint) atTurned).trans
      (nameUnique X again atCenter)
    have fixed : a.inv ≫ arrow = arrow := eq_of_heq (Sigma.mk.inj same).2
    have trivial : a.inv = 𝟙 X := by
      have cancelled := congrArg (· ≫ Groupoid.inv arrow) fixed
      simpa using cancelled
    exact moved (inv_injective (Iso.ext (trivial.trans rfl)))
  have total : (1 : ENNReal) < 1 := calc
    1 = volume (Set.Ico (0 : ℝ) 1) := by simp
    _ ≤ volume (differ X point center) + volume (differ X (a • point) center) :=
      (measure_mono covered).trans (measure_union_le _ _)
    _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add first second
    _ = 1 := ENNReal.add_halves 1
  exact lt_irrefl _ total

end Labels

private abbrev Orbits := Quotient (MulAction.orbitRel (Aut X) (Total X))

private def orbit : Total X → Orbits X := Quotient.mk (MulAction.orbitRel (Aut X) (Total X))

private lemma orbitCover : IsQuotientCoveringMap (orbit X) (Aut X) where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul a := (mapGlued (turn X a)).continuous
  apply_eq_iff_mem_orbit := Quotient.eq (r := MulAction.orbitRel (Aut X) (Total X))
  disjoint center := ⟨near X center, (nearOpen X center).mem_nhds (by
    change volume (differ X center center) < 1 / 2
    rw [differSelf, measure_empty]
    exact ENNReal.half_pos one_ne_zero), nearDisjoint X center⟩

private def forgetStart : Arrows X ⟶ nerve G where
  app degree := ↾fun simplex => simplex.1

private def descend : C(Orbits X, Glued (nerve G)) where
  toFun := Quotient.lift (mapGlued (forgetStart X)) (by
    rintro _ point ⟨a,rfl⟩
    induction point using Quot.ind with | _ piece => rfl)
  continuous_toFun := (mapGlued (forgetStart X)).continuous.quotient_lift _

private def start : Total X :=
  chart (X := Arrows X) (degree := ⦋0⦌) ⟨ComposableArrows.mk₀ X,𝟙 X⟩ (stdSimplex.vertex 0)

-- Outside the component of X the value is irrelevant; it is constant there.
private def ascend : Glued (nerve G) → Orbits X := by
  classical
  exact Quot.lift (fun piece : Pieces (nerve G) =>
    if joined : Nonempty (X ⟶ piece.1.2.obj 0) then
      orbit X (chart (X := Arrows X) (degree := piece.1.1) ⟨piece.1.2,joined.some⟩ piece.2)
    else orbit X (start X)) (by
      intro left right related
      cases related with
      | @reindex source target arrow diagram weights =>
        let step := diagram.map (homOfLE (Fin.zero_le (arrow.toOrderHom 0)))
        by_cases joined : Nonempty (X ⟶ diagram.obj 0)
        · have other : Nonempty (X ⟶ ((nerve G).map arrow.op diagram).obj 0) :=
            ⟨joined.some ≫ step⟩
          rw [dif_pos other, dif_pos joined]
          have moved := chart_reindex (X := Arrows X) arrow ⟨diagram,joined.some⟩ weights
          rw [← moved]
          let first : X ⟶ diagram.obj (arrow.toOrderHom 0) := other.some
          let second : X ⟶ diagram.obj (arrow.toOrderHom 0) := joined.some ≫ step
          let a : Aut X := (asIso (first ≫ Groupoid.inv second)).symm
          apply Quotient.sound
          refine ⟨a, ?_⟩
          have cancel : (first ≫ Groupoid.inv second) ≫ second = first := by simp
          exact congrArg (fun q : X ⟶ ((nerve G).map arrow.op diagram).obj 0 =>
            chart (X := Arrows X) (degree := source) ⟨(nerve G).map arrow.op diagram,q⟩ weights)
            cancel
        · have other : ¬ Nonempty (X ⟶ ((nerve G).map arrow.op diagram).obj 0) :=
            fun ⟨arrow'⟩ => joined ⟨arrow' ≫ Groupoid.inv step⟩
          rw [dif_neg other, dif_neg joined])

private lemma ascendContinuous : Continuous (ascend X) := by
  classical
  apply (ContinuousOnSimplices _).mpr
  intro degree diagram
  by_cases joined : Nonempty (X ⟶ diagram.obj 0)
  · refine ((orbitCover X).continuous.comp
      (chart (X := Arrows X) (degree := degree) ⟨diagram,joined.some⟩).continuous).congr ?_
    intro weights
    exact (show ascend X (chart (X := nerve G) diagram weights) = _ from dif_pos joined).symm
  · refine (continuous_const (y := orbit X (start X))).congr ?_
    intro weights
    exact (show ascend X (chart (X := nerve G) diagram weights) = _ from dif_neg joined).symm

private lemma ascendDescend (point : Orbits X) : ascend X (descend X point) = point := by
  classical
  induction point using Quotient.ind with
  | _ point =>
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨⟨degree,diagram,first⟩,weights⟩ := piece
      have joined : Nonempty (X ⟶ diagram.obj 0) := ⟨first⟩
      refine (dif_pos joined).trans ?_
      apply Quotient.sound
      let second : X ⟶ diagram.obj 0 := joined.some
      refine ⟨(asIso (second ≫ Groupoid.inv first)).symm, ?_⟩
      change chart (X := Arrows X) (degree := degree) ⟨diagram,(second ≫ Groupoid.inv first) ≫ first⟩
        weights = chart (X := Arrows X) (degree := degree) ⟨diagram,second⟩ weights
      rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]

private lemma descendAscend (point : Glued (nerve G))
    (near : classLabel point = Quotient.mk (objectClasses G) X) :
    descend X (ascend X point) = point := by
  classical
  induction point using Quot.ind with
  | _ piece =>
    obtain ⟨⟨degree,diagram⟩,weights⟩ := piece
    obtain ⟨iso⟩ := Quotient.exact near
    have joined : Nonempty (X ⟶ diagram.obj 0) := ⟨iso.inv⟩
    exact (congrArg (descend X) (dif_pos joined)).trans rfl

private lemma labelOnLoop {base : Glued (nerve G)} (loop : Path base base) (t : I) :
    classLabel (loop t) = classLabel base := by
  letI : TopologicalSpace (Quotient (objectClasses G)) := ⊥
  letI : DiscreteTopology (Quotient (objectClasses G)) := ⟨rfl⟩
  have continuousLabel : Continuous (classLabel (G := G)) :=
    (ContinuousOnSimplices _).mpr (fun _ diagram =>
      continuous_const (y := Quotient.mk (objectClasses G) (diagram.obj 0)))
  exact (PreconnectedSpace.constant inferInstance
    (continuousLabel.comp loop.continuous) (x := t) (y := 0)).trans (congrArg _ loop.source)

private def onLoops : FundamentalGroup (Orbits X) (orbit X (start X)) →*
    FundamentalGroup (Glued (nerve G)) (objectPoint X) :=
  FundamentalGroup.map (descend X) (orbit X (start X))

private lemma onLoopsBijective : Function.Bijective (onLoops X) := by
  constructor
  · intro first second same
    induction first using Quotient.ind with | _ first =>
    induction second using Quotient.ind with | _ second =>
    obtain ⟨H⟩ := Quotient.exact same
    apply Quotient.sound
    exact ⟨{ toFun := fun pair => ascend X (H pair)
             continuous_toFun := (ascendContinuous X).comp H.continuous
             map_zero_left := fun t =>
               (congrArg (ascend X) (H.map_zero_left t)).trans (ascendDescend X (first t))
             map_one_left := fun t =>
               (congrArg (ascend X) (H.map_one_left t)).trans (ascendDescend X (second t))
             prop' := fun t s fixed =>
               (congrArg (ascend X) (H.prop' t s fixed)).trans (ascendDescend X (first s)) }⟩
  · intro loop
    induction loop using Quotient.ind with | _ loop =>
    have base : ascend X (objectPoint X) = orbit X (start X) := ascendDescend X (orbit X (start X))
    let lifted : Path (orbit X (start X)) (orbit X (start X)) :=
      { toFun := fun t => ascend X (loop t)
        continuous_toFun := (ascendContinuous X).comp loop.continuous
        source' := (congrArg (ascend X) loop.source).trans base
        target' := (congrArg (ascend X) loop.target).trans base }
    refine ⟨Quotient.mk _ lifted, ?_⟩
    have same : lifted.map (descend X).continuous = loop :=
      Path.ext (funext fun t => descendAscend X (loop t) (labelOnLoop loop t))
    exact congrArg (Quotient.mk _) same

def p241_l08 : FundamentalGroup (Glued (nerve G)) (objectPoint X) ≃* Aut X :=
  (MulEquiv.ofBijective (onLoops X) (onLoopsBijective X)).symm.trans
    (((orbitCover X).fundamentalGroupEquiv ⟨start X,rfl⟩).trans (MulEquiv.inv' (Aut X)).symm)
abbrev GroupoidLoopGroup := @p241_l08

end Laures.ABasicCourseInTopology.Chapter11
