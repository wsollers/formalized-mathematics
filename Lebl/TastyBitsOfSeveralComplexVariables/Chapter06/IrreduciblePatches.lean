import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PureEnvelope
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Decomposition

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace PureEnvelope
variable {n k : ℕ} {X Y V W : Set (Space n)} {p : Space n}

/-- An irreducible germ below a finite analytic union lies in one
member. The members themselves need not be irreducible. -/
lemma capture (a : EquationsAt p X) (m : p ∈ X) (irr : ¬ ReducibleGerm X p)
    (s : Finset (Set (Space n))) (f : Set (Space n) → Set (Space n))
    (ana : ∀ i ∈ s, EquationsAt p (f i))
    (sub : ∀ᶠ z in 𝓝 p, z ∈ X → ∃ i ∈ s, z ∈ f i) :
    ∃ i ∈ s, Below p X (f i) := by
  have le : s.inf (fun i => VanishingIdeal p (f i)) ≤ VanishingIdeal p X := by
    intro b h
    obtain ⟨g,d,rfl⟩ := represent b
    have zero (i) (j : i ∈ s) : ∀ᶠ z in 𝓝 p, z ∈ f i → g z = 0 :=
      mem_van.mp ((show s.inf (fun i => VanishingIdeal p (f i)) ≤ VanishingIdeal p (f i)
        from Finset.inf_le j) h)
    apply mem_van.mpr
    filter_upwards [sub,(eventually_all_finset s).mpr zero] with z t u
    intro hit
    obtain ⟨i,j,k⟩ := t hit
    exact u i j k
  obtain ⟨i,j,h⟩ := (exercise_6_7_1_forward a m irr).inf_le'.mp le
  exact ⟨i,j,(below_iff (ana i j)).mpr h⟩

/-- Run the finite connected sheet construction in a prescribed
neighborhood. This lets us continue the equations of X on a whole
piece, even though the original containment was only germwise. -/
lemma selectPiece (a : EquationsAt p X) (m : p ∈ X) (irr : ¬ ReducibleGerm X p)
    (h : PureGerm p Y k) (sub : Below p X Y) (near : W ∈ 𝓝 p) :
    ∃ V Z, p ∈ V ∧ V ⊆ W ∧ Subvariety V Z ∧ PureDimension Z k ∧
      IsConnected (Reg Z) ∧ Below p X Z ∧
      ∃ C ⊆ W, IsConnected C ∧ (∀ q ∈ C, GraphAt C q k ∧ GraphAt Y q k) ∧
        Below p X (closure C) := by
  classical
  obtain ⟨L,s,r,d,P,data,small,dense⟩ := p189_l31_preparation h (sub.self_of_nhds m) near
  let A : VectorSheets.Frame Y p k := ⟨L,s,r,d,P,data,fun y j => (small y j).2,dense⟩
  have center : p ∈ A.region A.U := by
    rw [VectorSheets.Frame.region,mem_preimage,VectorSheets.Frame.encode,sub_self,map_zero]
    exact ⟨mem_ball_self A.data.basePositive,mem_ball_self A.data.fiberPositive⟩
  have inside : A.region A.U ⊆ W := by
    intro z j
    have hit : A.decode (A.encode z) ∈ W := (small _ j).1
    rwa [A.left] at hit
  obtain ⟨g,b,hol,ne,count⟩ := A.common
  have reg : A.RegularBase g := ⟨hol,ne,b,count⟩
  have finite : (A.pieces g).Finite := A.components reg
  have parts (C) (i : C ∈ finite.toFinset) :
      Subvariety (A.region A.U) (A.piece C) ∧ PureDimension (A.piece C) k ∧
        IsConnected (Reg (A.piece C)) := by
    obtain ⟨_,⟨l,sheets⟩,dim,conn⟩ := A.relative reg (finite.mem_toFinset.mp i)
    exact ⟨A.analyticPiece reg sheets,dim,conn⟩
  have cover : ∀ᶠ z in 𝓝 p, z ∈ X → ∃ C ∈ finite.toFinset, z ∈ A.piece C := by
    filter_upwards [sub,A.cylinder.1.eventually_mem center] with z j b
    intro l
    have hit : z ∈ A.over A.U := ⟨j l,b⟩
    rw [A.full reg] at hit
    obtain ⟨C,i,e⟩ := mem_iUnion₂.mp hit
    exact ⟨C,finite.mem_toFinset.mpr i,e⟩
  obtain ⟨C,i,t⟩ := capture a m irr _ A.piece (fun C j => (parts C j).1.2.2 p center) cover
  obtain ⟨_,⟨_,sheets⟩,_⟩ := A.relative reg (finite.mem_toFinset.mp i)
  have region : C ⊆ W := fun _ j => inside ⟨(sheets.inside j).2.1.1,(sheets.inside j).2.2⟩
  refine ⟨_,_,center,inside,(parts C i).1,(parts C i).2.1,(parts C i).2.2,t,C,region,
    sheets.connected,?_,(show ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ A.piece C from t).mono
      fun _ e h => (e h).2⟩
  obtain ⟨q,_,rfl⟩ := (show C ∈ A.pieces g from finite.mem_toFinset.mp i)
  intro z j
  exact ⟨ConnectedSheets.localComponent (A.regionOpen (A.goodBase reg).1.1)
    j (sheets.regular z j) Subset.rfl (fun _ m => (sheets.inside m).1),sheets.regular z j⟩

/-- A regular patch of X of full dimension must agree with Y somewhere
nearby. Connectedness then propagates all the equations of X. -/
lemma reverse (a : ∀ q ∈ V, EquationsAt q X) (m : p ∈ V)
    (dim : LocalDimension X p k) (b : Subvariety V Y)
    (pureY : PureDimension Y k) (conn : IsConnected (Reg Y)) (sub : Below p X Y) :
    Y ⊆ X := by
  have res : Subvariety V (X ∩ V) := by
    refine ⟨b.1,inter_subset_right,fun q j => ?_⟩
    exact LocalElimination.changeSet (a q j)
      ((b.1.eventually_mem j).mono fun _ t => (and_iff_left t).symm)
  obtain ⟨q,⟨j,u⟩,chart⟩ := mem_closure_iff_nhds.mp
    (show p ∈ closure {q | GraphAt X q k} from dim.2.1) _
    ((b.1.eventually_mem m).and (show ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ Y from sub).eventually_nhds)
  have bound : ∀ᶠ z in 𝓝 q, ∀ l, GraphAt Y z l → l ≤ k :=
    .of_forall fun z l g => chart_dimension_le g (pureY z ⟨l,g⟩)
  obtain ⟨x,⟨hit,same⟩,v⟩ := ((SingularDimension.agreement
    (b.2.2 q j) chart u bound).and_eventually (b.1.eventually_mem j)).exists
  obtain ⟨T,h,o,w⟩ := _root_.mem_nhds_iff.mp (same.and (b.1.eventually_mem v))
  have incl : Y ∩ T ⊆ X ∩ V := fun _ i => ⟨Eq.mpr (h i.2).1 i.1,(h i.2).2⟩
  exact (propagate_patch b res conn o ⟨x,Eq.mp same.self_of_nhds hit,w⟩ incl).trans inter_subset_left

end PureEnvelope

/-- Local step for p. 194. Every irreducible analytic germ at a member
has an arbitrarily small pure representative with connected regular locus. -/
lemma irreducibleRepresentative {n : ℕ} {X W : Set (Space n)} {p : Space n}
    (a : EquationsAt p X) (m : p ∈ X) (irr : ¬ ReducibleGerm X p) (near : W ∈ 𝓝 p) :
    ∃ k V Y, LocalDimension X p k ∧ p ∈ V ∧ V ⊆ W ∧ Subvariety V Y ∧
      PureDimension Y k ∧ IsConnected (Reg Y) ∧ Y =ᶠ[𝓝 p] X := by
  obtain ⟨k,Z,dim,h,sub⟩ := pureEnvelopeOfGerm a m
  obtain ⟨V,Y,i,v,b,pureY,conn,u,_⟩ := PureEnvelope.selectPiece a m irr h sub
    (inter_mem near (LocalElimination.around a))
  have incl := PureEnvelope.reverse (fun _ j => (v j).2) i dim b pureY conn u
  refine ⟨k,V,Y,dim,i,v.trans inter_subset_left,b,pureY,conn,?_⟩
  exact (show ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ Y from u).mono fun _ e => propext ⟨fun j => incl j,e⟩

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
