import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.VectorSheets
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ConnectedSheets

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace VectorSheets
namespace Frame
variable {n k : ℕ} {X : Set (Space n)} {p : Space n} (A : Frame X p k) {x : Space k}

structure RegularBase (g : Space k → ℂ) : Prop where
  hol : DifferentiableOn ℂ g A.U
  nonzero : ¬ EqOn g 0 A.U
  numbers : ∃ r, A.Counts (regularSet A.U g) r

variable {g : Space k → ℂ}

lemma goodBase (h : A.RegularBase g) :
    Chapter00.Domain (regularSet A.U g) ∧ A.U ⊆ closure (regularSet A.U g) :=
  p178_l08 A.domain h.hol h.nonzero

def component (g : Space k → ℂ) (q : Space n) :=
  connectedComponentIn (A.over (regularSet A.U g)) q

structure ComponentData (g : Space k → ℂ) (C : Set (Space n)) (m : ℕ) : Prop where
  positive : 0 < m
  connected : IsConnected C
  inside : C ⊆ A.over (regularSet A.U g)
  regular : ∀ z ∈ C, GraphAt X z k
  count : ∀ x ∈ regularSet A.U g, (A.fiber C x).ncard = m
  labels : ∀ x ∈ regularSet A.U g, ∃ V, Chapter00.Domain V ∧ x ∈ V ∧
    V ⊆ regularSet A.U g ∧ A.Ordered C V m

lemma sheets (h : A.RegularBase g) {q} (member : q ∈ A.over (regularSet A.U g)) :
    ∃ m, A.ComponentData g (A.component g q) m := by
  obtain ⟨r,count⟩ := h.numbers
  let B := regularSet A.U g
  let C := A.component g q
  have dom := (A.goodBase h).1
  have loc {x} (i : x ∈ B) := A.localOrder dom.1 inter_subset_left count q i
  let num := fun x => (A.fiber C x).ncard
  have cont : ContinuousOn num B := by
    intro x hx
    obtain ⟨V,v,a,_,ord,_⟩ := loc hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr (continuousAt_const (y := num x))
    filter_upwards [v.1.mem_nhds a] with y hy using (A.card ord hy).symm
  have same (x) (hx : x ∈ B) : num x = num (A.π q) :=
    (exercise_1_6_5 A.domain (of_joint A.domain.1 h.hol)).constant cont hx member.2.1
  have conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr member
  refine ⟨num (A.π q),?_,conn,connectedComponentIn_subset _ _,?_,same,?_⟩
  · obtain ⟨_,_,i,_,⟨_,_,eq⟩,_⟩ := loc (show A.π q ∈ B from member.2.1)
    have m : q ∈ A.fiber C (A.π q) := ⟨mem_connectedComponentIn member,rfl⟩
    unfold C component at m
    rw [(eq _ i).2] at m
    obtain ⟨l,_⟩ := m
    exact Nat.zero_lt_of_lt l.isLt
  · intro z j
    obtain ⟨V,_,i,_,_,reg⟩ := loc (show A.π z ∈ B from
      (connectedComponentIn_subset _ _ j).2.1)
    exact reg _ j i
  intro x i
  obtain ⟨V,v,b,sub,ord,_⟩ := loc i
  rw [← same x i]
  exact ⟨V,v,b,sub,ord⟩

lemma finiteFiber (i : x ∈ regularSet A.U g) :
    (A.fiber (A.over (regularSet A.U g)) x).Finite := by
  apply ((A.data.finite x i.1).image (fun t => A.decode (x,t))).subset
  rintro z ⟨⟨m,t⟩,rfl⟩
  exact ⟨(A.encode z).2,⟨t.2,show A.decode (A.encode z) ∈ X by rwa [A.left]⟩,A.left z⟩

/-- Every component meets a fixed fiber of the regular base because its
locally constant number of points per fiber is positive somewhere. -/
lemma components (h : A.RegularBase g) :
    ((connectedComponentIn (A.over (regularSet A.U g))) ''
      A.over (regularSet A.U g)).Finite := by
  let B := regularSet A.U g
  obtain ⟨x,i⟩ := (A.goodBase h).1.2.nonempty
  apply ((A.finiteFiber i).image (connectedComponentIn (A.over B))).subset
  rintro _ ⟨q,j,rfl⟩
  obtain ⟨m,d⟩ := A.sheets h j
  obtain ⟨z,f⟩ := Set.nonempty_of_ncard_ne_zero
    (show (A.fiber (A.component g q) x).ncard ≠ 0 by rw [d.count x i];exact d.positive.ne')
  exact ⟨z,⟨d.inside f.1,f.2⟩,(connectedComponentIn_eq f.1).symm⟩

def pieces (g : Space k → ℂ) := (connectedComponentIn (A.over (regularSet A.U g))) ''
  A.over (regularSet A.U g)

def piece (C : Set (Space n)) := A.region A.U ∩ closure C

/-- A component is locally open in the variety at its regular points.
Hence the connected component remains a dense subset of the regular
locus of its relative closure. -/
lemma relative (h : A.RegularBase g) {C} (mem : C ∈ A.pieces g) :
    A.piece C ⊆ A.over A.U ∧ (∃ m, A.ComponentData g C m) ∧
    p186_l44 (A.piece C) k ∧ IsConnected (Reg (A.piece C)) := by
  obtain ⟨q,j,rfl⟩ := mem
  obtain ⟨m,d⟩ := A.sheets h j
  have inRegion : A.component g q ⊆ A.over A.U := fun z i =>
    ⟨(d.inside i).1,(d.inside i).2.1.1,(d.inside i).2.2⟩
  have incl : A.component g q ⊆ A.piece (A.component g q) :=
    fun z i => ⟨(inRegion i).2,subset_closure i⟩
  have sub : A.piece (A.component g q) ⊆ A.over A.U :=
    fun z i => p183_l15 A.variety ⟨i.1,closure_mono inRegion i.2⟩
  refine ⟨sub,⟨m,d⟩,ConnectedSheets.connectedClosure d.connected ?_ inter_subset_right⟩
  intro z l
  exact ConnectedSheets.localComponent (A.regionOpen (A.goodBase h).1.1) l
    (d.regular z l) incl (sub.trans inter_subset_left)

lemma full (h : A.RegularBase g) : A.over A.U = ⋃ C ∈ A.pieces g, A.piece C := by
  have cover : A.over (regularSet A.U g) ⊆ ⋃ C ∈ A.pieces g, C :=
    fun z i => mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ i,mem_connectedComponentIn i⟩
  apply Subset.antisymm _ (iUnion₂_subset fun C j => (A.relative h j).1)
  rintro z ⟨m,j⟩
  have inClosure : z ∈ closure (A.over (regularSet A.U g)) := by
    refine closure_mono ?_ (A.dense _ (A.goodBase h).2 z m j)
    exact fun y l => ⟨l.1.1,l.2.1.2,l.2.2⟩
  have e := closure_mono cover inClosure
  rw [show closure (⋃ C ∈ A.pieces g, C) = ⋃ C ∈ A.pieces g, closure C from
    (A.components h).closure_biUnion id] at e
  obtain ⟨C,i,l⟩ := mem_iUnion₂.mp e
  exact mem_iUnion₂.mpr ⟨C,i,j,l⟩

end Frame
end VectorSheets

/-- The regular sheets in the higher-codimension assertion on p. 189.
The analyticity of each relative closure is a separate assertion. -/
theorem p189_l31_sheets {n k : ℕ} {p : Space n} {X : Set (Space n)}
    (h : PureGerm p X k) (m : p ∈ X) :
    ∃ (A : VectorSheets.Frame X p k) (g : Space k → ℂ), A.RegularBase g ∧
      (A.pieces g).Finite ∧ A.over A.U = ⋃ C ∈ A.pieces g, A.piece C ∧
      ∀ C ∈ A.pieces g, (∃ r, A.ComponentData g C r) ∧
        p186_l44 (A.piece C) k ∧ IsConnected (Reg (A.piece C)) := by
  obtain ⟨A⟩ := VectorSheets.prepare h m
  obtain ⟨g,r,hol,ne,count⟩ := A.common
  have reg : A.RegularBase g := ⟨hol,ne,r,count⟩
  exact ⟨A,g,reg,A.components reg,A.full reg,fun _ i => (A.relative reg i).2⟩

abbrev FiniteConnectedRegularSheets := @p189_l31_sheets

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
