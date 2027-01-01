import Laures.ABasicCourseInTopology.Chapter07.Collars

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

instance (a b c d : ℤ) (h : a*d-b*c = 1 ∨ a*d-b*c = -1) :
    TopologicalSpace (exercise_7_3_126_space a b c d h) :=
  inferInstanceAs (TopologicalSpace (Chapter02.definition_2_4_14 _ _))

instance : ContractibleSpace PlaneDisk :=
  (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,by simp⟩

private def onto (K : Type) [TopologicalSpace K] : PlaneDisk × K ≃ₕ K :=
  ((ContractibleSpace.hequiv_unit PlaneDisk).some.prodCongr (HomotopyEquiv.refl K)).trans
    (Homeomorph.uniqueProd Unit K).toHomotopyEquiv
private def onto' (K : Type) [TopologicalSpace K] : K × PlaneDisk ≃ₕ K :=
  ((HomotopyEquiv.refl K).prodCongr (ContractibleSpace.hequiv_unit PlaneDisk).some).trans
    (Homeomorph.prodUnique K Unit).toHomotopyEquiv

def firstSeam : C(Torus,PlaneDisk × Circle) := ⟨fun z => (boundaryIn z.1,z.2),by fun_prop⟩
def secondSeam (a b c d : ℤ) : C(Torus,Circle × PlaneDisk) :=
  ⟨fun z => ((matrixMap a b c d z).1,boundaryIn (matrixMap a b c d z).2),by fun_prop⟩

/-- Two solid tori glued along a unimodular torus map have cyclic fundamental group of order `a`. -/
theorem exercise_7_3_126_group (a b c d : ℤ) (h : a*d-b*c = 1 ∨ a*d-b*c = -1)
    (x : exercise_7_3_126_space a b c d h) :
    Nonempty (FundamentalGroup (exercise_7_3_126_space a b c d h) x ≃*
      Multiplicative (ZMod a.natAbs)) := by
  let i := firstSeam
  let j := secondSeam a b c d
  let C : Collar i := solidCollar Circle
  let D : Collar j := (solidCollar Circle).move
    ((p159_l05 a b c d h).trans (Homeomorph.prodComm _ _)) (Homeomorph.prodComm _ _) j
    fun _ => rfl
  let φ := (corollary_7_1_17 (onto Circle) (i 1)).trans (exercise_7_1_111 1).symm
  let ψ := (corollary_7_1_17 (onto' Circle) (j 1)).trans
    (exercise_7_1_111 (matrixMap a b c d 1).1).symm
  have hu (w) : φ (FundamentalGroup.map i 1 w) = MonoidHom.snd Z Z (p154_l36 1 w) := by
    induction w using Quotient.ind with | _ p => rfl
  have hv (w) : ψ (FundamentalGroup.map j 1 w) = slope a b (p154_l36 1 w) := by
    obtain ⟨⟨m,n⟩,rfl⟩ := (p154_l36 1).symm.surjective w
    have e : (p154_l36 1).symm (m,n) = ⟦(wind m.toAdd).prod (wind n.toAdd)⟧ :=
      (p154_l36 1).symm_apply_eq.mpr (p155_l12 _ _).symm
    rw [e]
    exact (congrArg Prod.fst (p159_l07 a b c d m.toAdd n.toAdd)).trans
      (congrArg (slope a b) (p155_l12 m.toAdd n.toAdd).symm)
  obtain ⟨E⟩ := collaredGroup C D 1 (p154_l36 1) φ ψ hu hv (p161_l08 a b)
  have o := collarCover C D
  have join (y : Pushout i j) : _root_.Joined (pushLeft i j (i 1)) y := by
    induction y using Quot.ind with
    | _ w =>
      cases w with
      | inl x => exact ⟨(PathConnectedSpace.somePath (i 1) x).map (pushLeft i j).continuous⟩
      | inr y =>
        rw [pushCommutes i j 1]
        exact ⟨(PathConnectedSpace.somePath (j 1) y).map (pushRight i j).continuous⟩
  letI : PathConnectedSpace (Pushout i j) := ⟨⟨pushLeft i j (i 1)⟩,fun n m => (join n).symm.trans (join m)⟩
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := Pushout i j) x
    (pushLeft i j (i 1))).trans E⟩
abbrev SolidTorusGluingGroup := exercise_7_3_126_group

end Laures.ABasicCourseInTopology.Chapter07
