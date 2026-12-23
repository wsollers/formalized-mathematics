import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Sum
local instance : TopologicalSpace Grid := gridTopology

def rowEnds (s : Set ℕ) : Set Grid := (fun n => inl (inl n)) '' s
def rowBand (s : Set ℕ) : Set Grid := rowEnds s ∪ {p | ∃ q : ℕ × ℝ, q.1 ∈ s ∧ inr q = p}

theorem closedRowEnds (s : Set ℕ) : IsClosed (rowEnds s) := by
  apply isOpen_compl_iff.mp
  exact fun _ _ => Eventually.of_forall fun _ _ ⟨_,_,impossible⟩ => by cases impossible

theorem openRowBand (s : Set ℕ) : IsOpen (rowBand s) := by
  intro a member
  rcases member with ⟨n,inside,equal⟩ | ⟨q,_,impossible⟩
  · change inl (inl n) = inl a at equal
    rw [← Sum.inl.inj equal]
    exact Eventually.of_forall fun p adjacent => .inr ⟨p,(show p.1 = n from adjacent).symm ▸ inside,rfl⟩
  · cases impossible

theorem rowBandDisjoint (s : Set ℕ) : Disjoint (rowBand s) (rowBand sᶜ) := by
  apply disjoint_left.2
  rintro _ (⟨n,inside,rfl⟩ | ⟨q,inside,rfl⟩) (⟨m,outside,equal⟩ | ⟨p,outside,equal⟩)
  · exact outside (Sum.inl.inj (Sum.inl.inj equal) ▸ inside)
  · cases equal
  · cases equal
  · exact outside (Sum.inr.inj equal ▸ inside)

-- The row conditions discard only countably many columns in total.
theorem problem_4_3_202 : T35Space Grid ∧ ∃ A B : Set Grid, IsClosed A ∧ IsClosed B ∧
    Disjoint A B ∧ SeparatedNhds A B ∧ ¬ CompletelySeparated A B := by
  let even : Set ℕ := {n | n % 2 = 0}
  have included (s : Set ℕ) : rowEnds s ⊆ rowBand s := subset_union_left
  refine ⟨p081_l31_t35.1,rowEnds even,rowEnds evenᶜ,closedRowEnds _,closedRowEnds _,
    (rowBandDisjoint even).mono (included _) (included _),
    ⟨_,_,openRowBand _,openRowBand _,included _,included _,rowBandDisjoint even⟩,?_⟩
  rintro ⟨f,zero,one,_⟩
  let U (n : ℕ) : Set Grid := {z | dist (f z) (f (inl (inl n))) < 1/4}
  have opened (n : ℕ) : IsOpen (U n) :=
    isOpen_lt (f.continuous.dist continuous_const) continuous_const
  let misses (n : ℕ) := {q : ℕ × ℝ | ¬ (q ∈ incident (inl n) → inr q ∈ U n)}
  have small (n : ℕ) : (misses n).Finite := opened n (inl n) (by simp [U])
  let missedColumns := Prod.snd '' ⋃ n, misses n
  have countable : missedColumns.Countable :=
    (countable_iUnion fun n => (small n).countable).image Prod.snd
  obtain ⟨r,outside⟩ := (ne_univ_iff_exists_notMem missedColumns).mp
    (fun full => not_countable_univ (α := ℝ) (full ▸ countable))
  have rowBound (n : ℕ) : dist (f (inr (n,r))) (f (inl (inl n))) < 1/4 := by
    by_contra absent
    exact outside ⟨(n,r),mem_iUnion.2 ⟨n,fun present => absent (present rfl)⟩,rfl⟩
  let V := {z | dist (f z) (f (inl (inr r))) < 1/4}
  have near : IsOpen V := isOpen_lt (f.continuous.dist continuous_const) continuous_const
  have few : {q : ℕ × ℝ | ¬ (q ∈ incident (inr r) → inr q ∈ V)}.Finite :=
    near (inr r) (by simp [V])
  obtain ⟨k,missing⟩ := (few.image (fun q => q.1 / 2)).exists_notMem
  have bound (n : ℕ) (index : n / 2 = k) : dist (f (inl (inl n))) (f (inl (inr r))) < 1/2 := by
    have member : inr (n,r) ∈ V := by
      by_contra absent
      exact missing ⟨(n,r),fun present => absent (present rfl),index⟩
    refine (dist_triangle_left _ _ (f (inr (n,r)))).trans_lt ?_
    change dist (f (inr (n,r))) (f (inl (inr r))) < 1/4 at member
    linarith [rowBound n]
  have first := bound (2*k) (by omega)
  have second := bound (2*k+1) (by omega)
  have left : f (inl (inl (2*k))) = 0 := zero ⟨_,by change 2*k % 2 = 0; omega,rfl⟩
  have right : f (inl (inl (2*k+1))) = 1 := one ⟨_,by change ¬ (2*k+1) % 2 = 0; omega,rfl⟩
  rw [left,Real.dist_eq,abs_lt] at first
  rw [right,Real.dist_eq,abs_lt] at second
  linarith [first.1,second.2]
abbrev OpenSeparationWithoutFunctionalSeparation := problem_4_3_202

end Wilansky.TopologyForAnalysis.Chapter04
