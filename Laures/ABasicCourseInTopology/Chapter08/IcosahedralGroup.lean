import Laures.ABasicCourseInTopology.Chapter08.Icosahedron

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Matrix Gold

variable {R Q : Rotation} {t : GoldFrame}

def references : List GoldPoint := icosahedronVertices ++ dodecahedronVertices ++ unitPoints ++
  (List.finRange 5).flatMap axes

theorem Carries.turn (carries : Carries R face t) {v w : GoldPoint} (member : v ∈ references)
    (value : turn t v = double w) : R.val *ᵥ goldVector v = goldVector w := by
  apply goldVector_cancel 2 (by norm_num)
  change R.val *ᵥ goldVector (double v) = goldVector (double w)
  rw [← turn_face v member,← value]
  exact carries.apply faceDual v

def unitPoint : Fin 3 → GoldPoint := ![((1,0),(0,0),(0,0)),((0,0),(1,0),(0,0)),((0,0),(0,0),(1,0))]

theorem unitPoint_member : ∀ j,unitPoint j ∈ unitPoints := by decide
theorem unitPoint_injective : ∀ i j,unitPoint i = unitPoint j ↔ i = j := by decide

theorem unitPoint_value (j : Fin 3) : goldVector (unitPoint j) = Pi.single j 1 := by
  ext i; fin_cases i <;> fin_cases j <;> simp [unitPoint,goldVector,goldValue]

theorem Carries.unique (first : Carries R face t) (second : Carries Q face t) : R = Q := by
  apply Subtype.ext
  ext i j
  have member : unitPoint j ∈ references := by
    have inside := unitPoint_member j
    simp only [references,List.mem_append]; tauto
  have same : R.val *ᵥ goldVector (double (unitPoint j)) =
      Q.val *ᵥ goldVector (double (unitPoint j)) := by
    rw [← turn_face _ member]
    exact (first.apply faceDual _).trans (second.apply faceDual _).symm
  simp only [double,goldVector_scale,mulVec_smul] at same
  have cancelled := smul_right_injective _ (by norm_num [goldValue] : goldValue (2,0) ≠ 0) same
  simpa [unitPoint_value] using congrFun cancelled i

def turnMatrix (t : GoldFrame) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1/2 : ℝ) • goldMatrix (turn t (unitPoint 0),turn t (unitPoint 1),turn t (unitPoint 2))

theorem turnMatrix_column (i j : Fin 3) :
    turnMatrix t i j = (1/2) * goldVector (turn t (unitPoint j)) i := by
  fin_cases j <;> rfl

theorem turnMatrix_apply (v : GoldPoint) :
    turnMatrix t *ᵥ goldVector v = (1/2 : ℝ) • goldVector (turn t v) := by
  have one : goldValue (1,0) = 1 := by simp [goldValue]
  have zero : goldValue (0,0) = 0 := by simp [goldValue]
  ext i
  simp only [mulVec,dotProduct,Fin.sum_univ_three,turnMatrix_column,turn,Gold.apply,
    goldVector_plus,goldVector_scale,Gold.dot,goldValue_add,goldValue_mul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  simp [unitPoint,goldVector,one,zero]
  ring

theorem turnMatrix_member (member : t ∈ faces) : turnMatrix t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨dots,volumes⟩ := turn_rigid t member
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff'.mpr ?_,?_⟩
  · ext i j
    have entry := congrArg goldValue (dots _ (unitPoint_member i) _ (unitPoint_member j))
    simp only [← goldVector_dot,unitPoint_injective] at entry
    have expand : (star (turnMatrix t) * turnMatrix t) i j =
        (1/4) * (goldVector (turn t (unitPoint i)) ⬝ᵥ goldVector (turn t (unitPoint j))) := by
      simp only [star_eq_conjTranspose,mul_apply,conjTranspose_apply,turnMatrix_column,star_trivial,
        dotProduct,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [expand,entry,one_apply]
    split_ifs <;> norm_num [goldValue]
  · rw [turnMatrix,det_smul,goldMatrix_det]
    have eight : goldValue (volume (turn t (unitPoint 0),turn t (unitPoint 1),
      turn t (unitPoint 2))) = 8 := by
        refine (congrArg goldValue volumes).trans ?_
        norm_num [goldValue]
    rw [eight]; norm_num

def turnRotation (member : t ∈ faces) : Rotation := ⟨turnMatrix t,turnMatrix_member member⟩

theorem turnRotation_carries (member : t ∈ faces) : Carries (turnRotation member) face t := by
  have half (v : GoldPoint) : (1/2 : ℝ) • goldVector (double v) = goldVector v := by
    rw [double,goldVector_scale,smul_smul]; norm_num [goldValue]
  obtain ⟨first,second,third⟩ := turn_marks t member
  refine ⟨?_,?_,?_⟩ <;> change turnMatrix t *ᵥ _ = _ <;> rw [turnMatrix_apply]
  · rw [first,half]
  · rw [second,half]
  · rw [third,half]

theorem mem_icosahedral : R ∈ symmetries icosahedron ↔ ∃ t ∈ faces,Carries R face t := by
  rw [icosahedron,mem_solid_symmetries icosahedron_round]
  constructor
  · intro maps
    obtain ⟨x,hx,first⟩ := maps _ face_members.1
    obtain ⟨y,hy,second⟩ := maps _ face_members.2.1
    obtain ⟨z,hz,third⟩ := maps _ face_members.2.2
    have carries : Carries R face (x,y,z) := ⟨first,second,third⟩
    exact ⟨_,mem_congruent.mpr ⟨hx,hy,hz,carries.dots.1,carries.dots.2.1,carries.dots.2.2,
      carries.volumes⟩,carries⟩
  · rintro ⟨t,member,carries⟩ v hv
    obtain ⟨w,hw,value⟩ := turn_vertices t member v hv
    exact ⟨w,hw,carries.turn (by simp only [references,List.mem_append]; tauto) value⟩

theorem icosahedral_dodecahedral : symmetries dodecahedron = symmetries icosahedron := by
  ext R
  constructor
  · intro preserves
    rw [dodecahedron,mem_solid_symmetries dodecahedron_round] at preserves
    obtain ⟨x,hx,first⟩ := preserves _ corner_members.1
    obtain ⟨y,hy,second⟩ := preserves _ corner_members.2.1
    obtain ⟨z,hz,third⟩ := preserves _ corner_members.2.2
    have carries : Carries R corner (x,y,z) := ⟨first,second,third⟩
    have member : (x,y,z) ∈ corners := mem_congruent.mpr ⟨hx,hy,hz,carries.dots.1,carries.dots.2.1,
      carries.dots.2.2,carries.volumes⟩
    rw [icosahedron,mem_solid_symmetries icosahedron_round]
    intro v hv
    obtain ⟨w,hw,value⟩ := corner_vertices _ member v hv
    refine ⟨w,hw,goldVector_cancel 10 (by norm_num) ?_⟩
    rw [← corner_dual v hv,← value]
    exact carries.apply cornerDual v
  · intro preserves
    obtain ⟨t,member,carries⟩ := mem_icosahedral.mp preserves
    rw [dodecahedron,mem_solid_symmetries dodecahedron_round]
    intro v hv
    obtain ⟨w,hw,value⟩ := turn_dodecahedron t member v hv
    exact ⟨w,hw,carries.turn (by simp only [references,List.mem_append]; tauto) value⟩

theorem icosahedral_card : Nat.card (symmetries icosahedron) = 60 := by
  let frame : symmetries icosahedron → {t // t ∈ faces} := fun R =>
    ⟨(mem_icosahedral.mp R.property).choose,(mem_icosahedral.mp R.property).choose_spec.1⟩
  have carries (R : symmetries icosahedron) : Carries R.val face (frame R).val :=
    (mem_icosahedral.mp R.property).choose_spec.2
  have bijective : Function.Bijective frame := by
    constructor
    · intro R Q same
      exact Subtype.ext ((carries R).unique (same ▸ carries Q))
    · rintro ⟨t,member⟩
      let R : symmetries icosahedron := ⟨turnRotation member,
        mem_icosahedral.mpr ⟨t,member,turnRotation_carries member⟩⟩
      refine ⟨R,Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩ <;> apply goldVector_injective
      · exact (carries R).1.symm.trans (turnRotation_carries member).1
      · exact (carries R).2.1.symm.trans (turnRotation_carries member).2.1
      · exact (carries R).2.2.symm.trans (turnRotation_carries member).2.2
  rw [Nat.card_eq_of_bijective frame bijective,
    Nat.card_congr (Equiv.subtypeEquivRight fun t => List.mem_toFinset.symm),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup faces_distinct,faces_length]

/-- The rotation carries one triple of axes into another. -/
def MovesAxes (R : Rotation) (i j : Fin 5) : Prop :=
  ∀ v ∈ axes i,∃ w ∈ axes j,R.val *ᵥ goldVector v = goldVector w

theorem axes_nonempty : ∀ i,axes i ≠ [] := by decide

theorem MovesAxes.unique {i j k : Fin 5} (first : MovesAxes R i j) (second : MovesAxes R i k) :
    j = k := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (axes_nonempty i)
  obtain ⟨w,hw,toW⟩ := first v hv
  obtain ⟨u,hu,toU⟩ := second v hv
  exact axes_disjoint j k w hw (goldVector_injective (toW.symm.trans toU) ▸ hu)

theorem axes_reference {i : Fin 5} {v : GoldPoint} (member : v ∈ axes i) : v ∈ references := by
  simp only [references,List.mem_append,List.mem_flatMap]
  exact Or.inr ⟨i,List.mem_finRange i,member⟩

theorem moves_exists (R : symmetries icosahedron) (i : Fin 5) : ∃ j,MovesAxes R.val i j := by
  obtain ⟨t,member,carries⟩ := mem_icosahedral.mp R.property
  obtain ⟨j,maps⟩ := turn_axes t member i
  refine ⟨j,fun v hv => ?_⟩
  obtain ⟨w,hw,value⟩ := maps v hv
  exact ⟨w,hw,carries.turn (axes_reference hv) value⟩

def axisAction : symmetries icosahedron →* Equiv.Perm (Fin 5) := MonoidHom.toHomPerm
  { toFun := fun R i => (moves_exists R i).choose
    map_one' := by
      funext i
      refine (moves_exists 1 i).choose_spec.unique (k := i) fun v hv => ⟨v,hv,?_⟩
      exact one_mulVec _
    map_mul' := fun R Q => by
      funext i
      refine (moves_exists (R * Q) i).choose_spec.unique fun v hv => ?_
      obtain ⟨w,hw,toW⟩ := (moves_exists Q i).choose_spec v hv
      obtain ⟨u,hu,toU⟩ := (moves_exists R _).choose_spec w hw
      refine ⟨u,hu,?_⟩
      change (R.val.val * Q.val.val) *ᵥ _ = _
      rw [← mulVec_mulVec,toW,toU] }

theorem axisAction_moves (R : symmetries icosahedron) (i : Fin 5) :
    MovesAxes R.val i (axisAction R i) := (moves_exists R i).choose_spec

theorem axisAction_injective : Function.Injective axisAction := by
  rw [injective_iff_map_eq_one]
  intro R trivial
  obtain ⟨t,member,carries⟩ := mem_icosahedral.mp R.property
  have standard : t = face := by
    apply turn_trivial t member
    intro i v hv
    have fixes := axisAction_moves R i
    rw [trivial] at fixes
    obtain ⟨w,hw,toW⟩ := fixes v hv
    refine ⟨w,hw,goldVector_injective ?_⟩
    rw [show goldVector (turn t v) = R.val.val *ᵥ goldVector (double v) by
      rw [← turn_face v (axes_reference hv)]; exact (carries.apply faceDual v).symm]
    rw [double,double,goldVector_scale,goldVector_scale,mulVec_smul,toW]
  apply Subtype.ext
  apply (standard ▸ carries).unique
  exact ⟨one_mulVec _,one_mulVec _,one_mulVec _⟩

theorem axisAction_range : axisAction.range = alternatingGroup (Fin 5) := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have size : Nat.card axisAction.range = 60 :=
    (Nat.card_congr (MonoidHom.ofInjective axisAction_injective).toEquiv).symm.trans icosahedral_card
  have total := axisAction.range.card_mul_index
  rw [size,Nat.card_perm,Nat.card_fin] at total
  norm_num [Nat.factorial] at total
  omega

def icosahedralAlternating : symmetries icosahedron ≃* alternatingGroup (Fin 5) :=
  (MonoidHom.ofInjective axisAction_injective).trans (MulEquiv.subgroupCongr axisAction_range)

theorem p187_l33 : Nonempty (symmetries icosahedron ≃* alternatingGroup (Fin 5)) ∧
    Nonempty (symmetries dodecahedron ≃* alternatingGroup (Fin 5)) :=
  ⟨⟨icosahedralAlternating⟩,
    ⟨(MulEquiv.subgroupCongr icosahedral_dodecahedral).trans icosahedralAlternating⟩⟩
abbrev RegularSolidsGiveAlternating := p187_l33

end Laures.ABasicCourseInTopology.Chapter08
