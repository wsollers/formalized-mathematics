import Wilansky.TopologyForAnalysis.Chapter03.Chains
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Filter Set Topology

abbrev p058_l24 := {u : Sequence ℝ // ∀ᶠ n in atTop, u n = 0}
abbrev EventuallyZeroSequences := p058_l24
def p058_l25 (u v : EventuallyZeroSequences) := u = v ∨
  ∃ n, v.val n < u.val n ∧ ∀ m > n, u.val m = v.val m
abbrev LastDifferenceOrder := p058_l25

theorem problem_3_3_109 : TotalOrderLaw LastDifferenceOrder := by
  refine ⟨fun _ => Or.inl rfl,?_,?_,?_⟩
  · rintro u v w (rfl | ⟨i,first,tail⟩) (rfl | ⟨j,second,later⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j,second,later⟩
    · exact Or.inr ⟨i,first,tail⟩
    right
    rcases lt_trichotomy i j with earlier | rfl | after
    · exact ⟨j,by rw [tail _ earlier]; exact second,
        fun m h => (tail _ (earlier.trans h)).trans (later m h)⟩
    · exact ⟨i,second.trans first,fun m h => (tail m h).trans (later m h)⟩
    · exact ⟨i,by rw [← later _ after]; exact first,
        fun m h => (tail m h).trans (later _ (after.trans h))⟩
  · rintro u v (equal | ⟨i,first,tail⟩) reverse
    · exact equal
    rcases reverse with equal | ⟨j,second,later⟩
    · exact equal.symm
    rcases lt_trichotomy i j with earlier | rfl | after
    · exact (second.ne (tail _ earlier)).elim
    · exact (first.not_ge second.le).elim
    · exact (first.ne (later _ after)).elim
  · intro u v
    by_cases equal : u = v
    · exact Or.inl (Or.inl equal)
    let differences := {n | u.val n ≠ v.val n}
    have inhabited : differences.Nonempty := by
      by_contra missing
      exact equal (Subtype.ext (funext fun n => Classical.byContradiction fun h => missing ⟨n,h⟩))
    obtain ⟨start,tail⟩ := eventually_atTop.1 (u.property.and v.property)
    have finite : differences.Finite := (finite_Iio start).subset fun n h =>
      lt_of_not_ge fun late => h ((tail n late).1.trans (tail n late).2.symm)
    obtain ⟨i,different,largest⟩ := Set.exists_max_image differences id finite inhabited
    have same (m : ℕ) (later : m > i) : u.val m = v.val m :=
      Classical.byContradiction fun h => later.not_ge (largest _ h)
    rcases lt_or_gt_of_ne (show u.val i ≠ v.val i from different) with lower | higher
    · exact Or.inr (Or.inr ⟨i,lower,fun m late => (same m late).symm⟩)
    · exact Or.inl (Or.inr ⟨i,higher,same⟩)
abbrev LastDifferenceTotalOrder := problem_3_3_109

variable {P : Type*} [PartialOrder P]
def p058_l38 (A : Set P) := ∀ S ⊆ A, ∃ a ∈ A, IsGLB S a
abbrev ClosedUnderInfima := @p058_l38

def p058_l39 (A : Set P) (x y : P) := IsLeast (A ∩ Ici x) y
abbrev HullValue := @p058_l39

theorem p058_l39_exists {A : Set P} (complete : ClosedUnderInfima A) (x : P) :
    ∃! y, HullValue A x y := by
  obtain ⟨y,member,lower,greatest⟩ := complete _ (inter_subset_left (s := A) (t := Ici x))
  have least : IsLeast (A ∩ Ici x) y := ⟨⟨member,greatest (fun _ h => h.2)⟩,lower⟩
  exact ⟨y,least,fun _ other => IsLeast.unique other least⟩
abbrev InfimumYieldsLeastMajorant := @p058_l39_exists

theorem problem_3_3_201_hint {X : Type*} [TopologicalSpace X] (S : Set X) :
    HullValue {A : Set X | IsClosed A} S (closure S) :=
  ⟨⟨isClosed_closure,subset_closure⟩,fun _ h => closure_minimal h.2 h.1⟩
abbrev ClosureAsLeastClosedMajorant := @problem_3_3_201_hint

theorem problem_3_3_201_a {A B : Set P} (first : ClosedUnderInfima A) (second : ClosedUnderInfima B)
    (stable : ∀ a ∈ A, ∀ b, HullValue B a b → b ∈ A) (x : P) :
    ∃ a b, HullValue A x a ∧ HullValue B a b ∧ HullValue (A ∩ B) x b := by
  obtain ⟨a,left,_⟩ := p058_l39_exists first x
  obtain ⟨b,right,_⟩ := p058_l39_exists second a
  exact ⟨a,b,left,right,⟨⟨stable _ left.1.1 _ right,right.1.1⟩,le_trans left.1.2 right.1.2⟩,
    fun y h => right.2 ⟨h.1.2,left.2 ⟨h.1.1,h.2⟩⟩⟩
abbrev StableHullComposition := @problem_3_3_201_a

theorem twoPointInfima {a m : P} (top : ∀ x, x ≤ m) : ClosedUnderInfima {a,m} := by
  intro S inside
  by_cases member : a ∈ S
  · refine ⟨a,Or.inl rfl,?_,fun _ lower => lower member⟩
    intro y h
    rcases inside h with rfl | rfl
    · exact le_rfl
    · exact top _
  · refine ⟨m,Or.inr rfl,?_,fun _ _ => top _⟩
    intro y h
    rcases inside h with rfl | rfl
    · exact (member h).elim
    · exact le_rfl

theorem problem_3_3_201_b :
    let A := ({1,2} : Set (Fin 3))
    let B := ({0,2} : Set (Fin 3))
    ClosedUnderInfima A ∧ ClosedUnderInfima B ∧ (∀ a ∈ A, ∀ b, HullValue B a b → b ∈ A) ∧
      HullValue B 0 0 ∧ HullValue A 0 1 ∧ ¬ HullValue (A ∩ B) 0 1 := by
  have top (x : Fin 3) : x ≤ 2 := by omega
  refine ⟨twoPointInfima top,twoPointInfima top,?_,?_,?_,?_⟩
  · intro a member b hull
    have belongs : b = 0 ∨ b = 2 := hull.1.1
    have above : a ≤ b := hull.1.2
    rcases member with rfl | rfl <;> rcases belongs with rfl | rfl <;> simp_all
  · exact ⟨⟨Or.inl rfl,self_mem_Ici⟩,fun _ h => h.2⟩
  · refine ⟨⟨Or.inl rfl,by decide⟩,?_⟩
    rintro y ⟨(rfl | rfl),_⟩ <;> decide
  · intro hull
    exact (by decide : (1 : Fin 3) ∉ ({0,2} : Set (Fin 3))) hull.1.1.2
abbrev ReversingHullOrderCanFail := problem_3_3_201_b

end Wilansky.TopologyForAnalysis.Chapter03
