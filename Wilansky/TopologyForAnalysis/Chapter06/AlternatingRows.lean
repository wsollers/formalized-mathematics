import Wilansky.TopologyForAnalysis.Chapter06.Graphs

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology TopologicalSpace Filter

inductive RowPoint
  | start
  | finish
  | center (row : ℕ)
  | leaf (row column : ℕ)
open RowPoint

private def tailSet (outer : Bool) (x : RowPoint) (k : ℕ) : Set RowPoint :=
  {y | y = x ∨ match outer, x, y with
    | true, start, RowPoint.center n => k ≤ n
    | true, finish, leaf n _ => k ≤ n
    | false, RowPoint.center n, leaf i j => n = i ∧ k ≤ j
    | _, _, _ => False}

private theorem smallerTail {a b : ℕ} (larger : a ≤ b) (outer : Bool) (x : RowPoint) :
    tailSet outer x b ⊆ tailSet outer x a := by
  intro y
  cases outer <;> cases x <;> cases y <;> simp [tailSet] <;> omega

def rowTopology (outer : Bool) : TopologicalSpace RowPoint where
  IsOpen U := ∀ x ∈ U, ∃ k, tailSet outer x k ⊆ U
  isOpen_univ x _ := ⟨0,subset_univ _⟩
  isOpen_inter _ _ first second x member := by
    obtain ⟨a,left⟩ := first x member.1
    obtain ⟨b,right⟩ := second x member.2
    exact ⟨max a b,subset_inter ((smallerTail (le_max_left _ _) _ _).trans left)
      ((smallerTail (le_max_right _ _) _ _).trans right)⟩
  isOpen_sUnion _ opens x member := by
    obtain ⟨U,belongs,inside⟩ := member
    obtain ⟨k,included⟩ := opens U belongs x inside
    exact ⟨k,included.trans (subset_sUnion_of_mem belongs)⟩

private theorem tailOpen (outer : Bool) (x : RowPoint) (k : ℕ) :
    IsOpen[rowTopology outer] (tailSet outer x k) := by
  intro y member
  refine ⟨k,?_⟩
  rcases member with rfl | other
  · exact Subset.rfl
  intro z next
  rcases next with rfl | further
  · exact .inr other
  cases outer <;> cases x <;> cases y <;> simp_all <;> cases z <;> simp_all

private def size : RowPoint → ℕ
  | start | finish => 0
  | RowPoint.center n => n
  | leaf i j => i+j

private theorem rowSeparation (outer inner : Bool) {x y : RowPoint} (different : x ≠ y) :
    ∃ U V, IsOpen[rowTopology outer] U ∧ IsOpen[rowTopology inner] V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  let k := size x + size y + 1
  refine ⟨_,_,tailOpen outer x k,tailOpen inner y k,.inl rfl,.inl rfl,?_⟩
  rw [Set.disjoint_left]
  intro z left right
  rcases left with same | left
  · subst z
    cases inner <;> cases x <;> cases y <;> simp_all [tailSet,k,size] <;> omega
  rcases right with same | right
  · subst z
    cases outer <;> cases x <;> cases y <;> simp_all [k,size] <;> omega
  cases outer <;> cases x <;> cases z <;> simp_all [k,size] <;>
    cases inner <;> cases y <;> simp_all [k,size] <;> omega

private theorem rowHausdorff (outer : Bool) : @T2Space RowPoint (rowTopology outer) := by
  letI := rowTopology outer
  constructor
  intro x y different
  exact rowSeparation outer outer different

private abbrev commonRows := rowTopology true ⊔ rowTopology false
private theorem leafInside {U : Set RowPoint} (opened : IsOpen[commonRows] U)
    (contains : start ∈ U) (minimum : ℕ) : ∃ i j, minimum ≤ i ∧ leaf i j ∈ U := by
  obtain ⟨a,above⟩ := (isOpen_sup.mp opened).1 start contains
  have next : RowPoint.center (max a minimum) ∈ U := above (.inr (le_max_left _ _))
  obtain ⟨b,inside⟩ := (isOpen_sup.mp opened).2 _ next
  exact ⟨max a minimum,b,le_max_right _ _,inside (.inr ⟨rfl,le_rfl⟩)⟩

private theorem commonNotHausdorff : ¬ @T2Space RowPoint commonRows := by
  letI := commonRows
  intro separated
  obtain ⟨U,V,openU,openV,first,last,apart⟩ :=
    t2_separation (show start ≠ finish by intro same; cases same)
  obtain ⟨a,above⟩ := (isOpen_sup.mp openV).1 finish last
  obtain ⟨i,j,large,inside⟩ := leafInside openU first a
  exact Set.disjoint_left.mp apart inside (above (.inr large))

theorem problem_6_2_201 :
    (∀ (F : Filter RowPoint) [F.NeBot] (x y : RowPoint),
      F ≤ @nhds _ (rowTopology true) x → F ≤ @nhds _ (rowTopology false) y → x = y) ∧
      ¬ @T2Space RowPoint commonRows := by
  refine ⟨?_,commonNotHausdorff⟩
  intro F proper x y first second
  by_contra different
  obtain ⟨U,V,left,right,hx,hy,apart⟩ := rowSeparation true false different
  obtain ⟨_,both⟩ := Filter.nonempty_of_mem (inter_mem
    (first (@IsOpen.mem_nhds _ (rowTopology true) x U left hx))
    (second (@IsOpen.mem_nhds _ (rowTopology false) y V right hy)))
  exact Set.disjoint_left.mp apart both.1 both.2
abbrev MixedUniqueLimitsDoNotSeparateInf := problem_6_2_201

theorem problem_6_7_204_a :
    @ClosedGraph RowPoint RowPoint (rowTopology true) (rowTopology false) id ∧
      ¬ @T2Space RowPoint commonRows := by
  letI := @instTopologicalSpaceProd RowPoint RowPoint (rowTopology true) (rowTopology false)
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_),commonNotHausdorff⟩
  rintro ⟨x,y⟩ outside
  obtain ⟨U,V,left,right,hx,hy,apart⟩ :=
    rowSeparation true false (show x ≠ y from fun same => outside same.symm)
  refine ⟨_,?_,@IsOpen.prod RowPoint RowPoint (rowTopology true) (rowTopology false) U V left right,hx,hy⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩ (same : b = a)
  exact Set.disjoint_left.mp apart ha (same ▸ hb)
abbrev ClosedIdentityGraphWithoutHausdorffInf := problem_6_7_204_a

def rowSample : Set RowPoint := insert start (range fun p : ℕ × ℕ => leaf p.1 p.2)
theorem problem_6_2_204 :
    (∀ outer, @T2Space RowPoint (rowTopology outer) ∧
      @IsDiscrete _ (rowTopology outer) rowSample) ∧ ¬ @IsDiscrete _ commonRows rowSample := by
  constructor
  · intro outer
    letI := rowTopology outer
    refine ⟨rowHausdorff outer,isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_⟩
    intro x member
    refine ⟨_,tailOpen outer x 0,Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨.inl rfl,member⟩)⟩
    rintro y ⟨same | extra,inside⟩
    · exact same
    rcases member with rfl | ⟨⟨i,j⟩,rfl⟩ <;> rcases inside with rfl | ⟨⟨m,n⟩,rfl⟩ <;>
      cases outer <;> contradiction
  letI := commonRows
  intro discrete
  obtain ⟨U,opened,same⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp discrete start (.inl rfl)
  obtain ⟨i,j,_,member⟩ := leafInside opened
    (show start ∈ U ∩ rowSample by rw [same]; exact rfl).1 0
  have impossible : leaf i j ∈ U ∩ rowSample := ⟨member,.inr ⟨(i,j),rfl⟩⟩
  rw [same] at impossible
  cases impossible
abbrev DiscreteRestrictionsLostUnderHausdorffInf := problem_6_2_204
theorem problem_6_7_107 : (∀ outer, @IsDiscrete _ (rowTopology outer) rowSample) ∧
    ¬ @IsDiscrete _ commonRows rowSample :=
  ⟨fun outer => (problem_6_2_204.1 outer).2,problem_6_2_204.2⟩
abbrev CommonOpensNeedNotRestrictDiscretely := problem_6_7_107

end Wilansky.TopologyForAnalysis.Chapter06
