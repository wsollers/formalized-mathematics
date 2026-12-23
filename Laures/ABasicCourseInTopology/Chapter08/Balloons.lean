import Laures.ABasicCourseInTopology.Chapter08.Counting
import Laures.ABasicCourseInTopology.Chapter07.Wedge

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02 Chapter06 Chapter07 ContinuousMap Set
open scoped unitInterval Topology

abbrev TwoSphere := ↥(UnitSphere 2)
abbrev BalloonWedge (north : TwoSphere) :=
  {point : Circle × TwoSphere // point.1 = 1 ∨ point.2 = north}

def circleInWedge (north : TwoSphere) : C(Circle,BalloonWedge north) :=
  ⟨fun z => ⟨(z,north),Or.inr rfl⟩,by fun_prop⟩

def sphereInWedge (north : TwoSphere) : C(TwoSphere,BalloonWedge north) :=
  ⟨fun x => ⟨(1,x),Or.inl rfl⟩,by fun_prop⟩

theorem wedgeLocallyJoined (north : TwoSphere) : LocallyPathConnectedSpace (BalloonWedge north) := by
  letI : LocallyPathConnectedSpace Circle := p177_l31 figure_6_6 wrap_surj
  letI := sphereLocalPaths 2
  letI : CompactSpace TwoSphere := isCompact_iff_compactSpace.mp (by
    rw [show UnitSphere 2 = Metric.sphere (0 : Rn 3) 1 by
      ext; simp [UnitSphere,p032_l11,Metric.mem_sphere]]
    exact isCompact_sphere _ _)
  let joinSummands := Sum.elim (circleInWedge north) (sphereInWedge north)
  have continuousJoin : Continuous joinSummands :=
    (circleInWedge north).continuous.sumElim (sphereInWedge north).continuous
  have onto : Function.Surjective joinSummands := by
    rintro ⟨⟨z,x⟩,onAxis⟩
    rcases (show z = 1 ∨ x = north from onAxis) with rfl|rfl
    · exact ⟨.inr x,rfl⟩
    exact ⟨.inl z,rfl⟩
  exact (continuousJoin.isClosedMap.isQuotientMap continuousJoin onto).locallyPathConnectedSpace

theorem wedgeJoined (north : TwoSphere) : PathConnectedSpace (BalloonWedge north) := by
  letI := theorem_7_2_8 2 le_rfl
  let base := sphereInWedge north north
  have joinBase (point : BalloonWedge north) : Joined base point := by
    rcases point with ⟨⟨z,x⟩,onAxis⟩
    rcases (show z = 1 ∨ x = north from onAxis) with onSphere | onCircle
    · subst z
      exact ⟨(PathConnectedSpace.joined north x).somePath.map (sphereInWedge north).continuous⟩
    subst x
    exact ⟨(PathConnectedSpace.joined (1 : Circle) z).somePath.map (circleInWedge north).continuous⟩
  exact ⟨⟨base⟩,fun x y => (joinBase x).symm.trans (joinBase y)⟩

def cutWedge (north : TwoSphere) (angle : ℝ) : Set (BalloonWedge north) :=
  {point | point.val.1 ≠ Wrap angle}

def retractCut (north : TwoSphere) (angle : ℝ) (away : (1 : Circle) ≠ Wrap angle) :
    ↥(cutWedge north angle) ≃ₕ TwoSphere := by
  let chart := p125_l38 angle
  let anchor := chart.symm ⟨1,away⟩
  let straighten := figure_6_5 anchor.property
    ((convex_Ioo angle (angle+1)).starConvex anchor.property)
  let includeSphere : C(TwoSphere,↥(cutWedge north angle)) :=
    ⟨fun x => ⟨sphereInWedge north x,away⟩,by fun_prop⟩
  let projectSphere : C(↥(cutWedge north angle),TwoSphere) :=
    ⟨fun point => point.val.val.2,by fun_prop⟩
  let position : C(↥(cutWedge north angle),{z : Circle // z ≠ Wrap angle}) :=
    ⟨fun point => ⟨point.val.val.1,point.property⟩,by fun_prop⟩
  let move (t : I) (point : cutWedge north angle) :=
    chart (straighten (t,chart.symm (position point)))
  have start (point) : move 0 point = ⟨1,away⟩ := by
    unfold move; rw [straighten.apply_zero]; exact chart.apply_symm_apply _
  have finish (point) : move 1 point = position point := by
    unfold move; rw [straighten.apply_one]; exact chart.apply_symm_apply _
  have onAxis (t : I) (point : cutWedge north angle) :
      (move t point).val = 1 ∨ projectSphere point = north := by
    rcases point.val.property with fixed|atNorth
    · have angleFixed : chart.symm (position point) = anchor :=
        congrArg chart.symm (Subtype.ext fixed)
      have stationary : straighten (t,anchor) = anchor := Subtype.ext (by
        change (1-t.val) • anchor.val + t.val • anchor.val = anchor.val
        rw [← add_smul,sub_add_cancel,one_smul])
      left
      unfold move
      rw [angleFixed,stationary]
      exact congrArg Subtype.val (chart.apply_symm_apply _)
    exact .inr atNorth
  exact { toFun := projectSphere, invFun := includeSphere, right_inv := sameMap fun _ => rfl
          left_inv := ⟨{
            toFun := fun z => ⟨⟨((move z.1 z.2).val,projectSphere z.2),onAxis _ _⟩,
              (move z.1 z.2).property⟩
            continuous_toFun := by unfold move; fun_prop
            map_zero_left := fun point => Subtype.ext (Subtype.ext
              (Prod.ext (congrArg Subtype.val (start point)) rfl))
            map_one_left := fun point => Subtype.ext (Subtype.ext
              (Prod.ext (congrArg Subtype.val (finish point)) rfl)) }⟩ }

theorem wedgeSemilocal (north : TwoSphere) : Semilocal (BalloonWedge north) := by
  letI := theorem_7_2_8 2 le_rfl
  apply example_8_4_5
  intro point
  have avoidOne (t : ℝ) (positive : 0 < t) (short : t < 1) : (1 : Circle) ≠ Wrap t := by
    intro equal
    obtain ⟨k,integer⟩ := (p125_l36 t 0).mp (equal.symm.trans wrap_zero.symm)
    have lower : (0 : ℝ) < k := by linarith
    have upper : (k : ℝ) < 1 := by linarith
    norm_cast at lower upper
    omega
  have distinct : Wrap (1/2) ≠ Wrap (1/4) := by
    intro equal
    apply avoidOne (1/4) (by norm_num) (by norm_num)
    rw [show (1/2 : ℝ) = 1/4 + 1/4 by ring,wrap_add] at equal
    exact mul_left_cancel ((mul_one _).trans equal.symm)
  obtain ⟨angle,away,misses⟩ : ∃ t, (1 : Circle) ≠ Wrap t ∧ point.val.1 ≠ Wrap t := by
    by_cases half : point.val.1 = Wrap (1/2)
    · exact ⟨1/4,avoidOne _ (by norm_num) (by norm_num),half ▸ distinct⟩
    exact ⟨1/2,avoidOne _ (by norm_num) (by norm_num),half⟩
  exact ⟨cutWedge north angle,misses,
    isClosed_singleton.isOpen_compl.preimage continuous_subtype_val.fst,
    (retractCut north angle away).simplyConnectedSpace⟩

-- The total space consists of endpoint-marked homotopy classes of paths
-- from the attaching point, with the continuation topology.
theorem exercise_8_5_146 (north : TwoSphere) :
    letI := wedgeLocallyJoined north
    Universal (p180_l15 (p184_l36 (sphereInWedge north north)) (wedgeSemilocal north)).p := by
  letI := wedgeLocallyJoined north
  letI := wedgeJoined north
  exact p184_l34 (wedgeSemilocal north) (sphereInWedge north north)
abbrev CircleSphereUniversalCover := exercise_8_5_146

end Laures.ABasicCourseInTopology.Chapter08
