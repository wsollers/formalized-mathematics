import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Exercises01

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

def exercise_1_20_weak_cut_predicate (s : Set ℚ) : Prop :=
  s.Nonempty ∧ s ≠ Set.univ ∧ ∀ p ∈ s, ∀ q : ℚ, q < p → q ∈ s
abbrev CutConditionsWithoutNoGreatestMember := @exercise_1_20_weak_cut_predicate

@[reducible] def exercise_1_20_weak_cut := {s : Set ℚ // exercise_1_20_weak_cut_predicate s}
abbrev WeakRationalCut := @exercise_1_20_weak_cut

theorem helper_weak_member_lt_nonmember (a : exercise_1_20_weak_cut) {p q : ℚ}
    (hp : p ∈ a.val) (hq : q ∉ a.val) : p < q := by
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with h | h
  · exact hq (a.property.2.2 p hp q h)
  · exact hq (h ▸ hp)
abbrev WeakCutMemberBelowNonmember := @helper_weak_member_lt_nonmember

theorem exercise_1_20_order_total (a b : exercise_1_20_weak_cut) : a ≤ b ∨ b ≤ a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · obtain ⟨p,hp,hpb⟩ := Set.not_subset.mp h
    right
    intro q hq
    exact a.property.2.2 p hp q (helper_weak_member_lt_nonmember b hq hpb)
abbrev WeakCutsAreTotallyOrdered := @exercise_1_20_order_total

theorem exercise_1_20_lub : LeastUpperBoundProperty exercise_1_20_weak_cut := by
  intro A hne hb
  obtain ⟨b,hb⟩ := hb
  let s : Set ℚ := {p | ∃ a ∈ A, p ∈ a.val}
  have hs : exercise_1_20_weak_cut_predicate s := by
    obtain ⟨a,ha⟩ := hne
    obtain ⟨p,hp⟩ := a.property.1
    refine ⟨⟨p,a,ha,hp⟩,?_,?_⟩
    · intro he
      apply b.property.2.1
      apply Set.eq_univ_of_forall
      intro q
      have hq : q ∈ s := he.symm ▸ Set.mem_univ q
      obtain ⟨c,hc,hq⟩ := hq
      exact hb hc hq
    · rintro p ⟨a,ha,hp⟩ q hqp
      exact ⟨a,ha,a.property.2.2 p hp q hqp⟩
  refine ⟨⟨s,hs⟩,?_,?_⟩
  · intro a ha p hp; exact ⟨a,ha,hp⟩
  · intro c hc p hp
    obtain ⟨a,ha,hp⟩ := hp
    exact hc ha hp
abbrev WeakCutsHaveLeastUpperBounds := @exercise_1_20_lub

def exercise_1_20_sum_set (a b : exercise_1_20_weak_cut) : Set ℚ :=
  {p | ∃ r ∈ a.val, ∃ s ∈ b.val, p=r+s}
abbrev WeakCutSumSet := @exercise_1_20_sum_set

theorem exercise_1_20_sum_closed (a b : exercise_1_20_weak_cut) :
    exercise_1_20_weak_cut_predicate (exercise_1_20_sum_set a b) := by
  obtain ⟨r,hr⟩ := a.property.1
  obtain ⟨s,hs⟩ := b.property.1
  obtain ⟨u,hu⟩ := (Set.ne_univ_iff_exists_notMem a.val).mp a.property.2.1
  obtain ⟨v,hv⟩ := (Set.ne_univ_iff_exists_notMem b.val).mp b.property.2.1
  refine ⟨⟨r+s,r,hr,s,hs,rfl⟩,?_,?_⟩
  · intro he
    have hm : u+v ∈ exercise_1_20_sum_set a b := he.symm ▸ Set.mem_univ _
    obtain ⟨p,hp,q,hq,heq⟩ := hm
    have := helper_weak_member_lt_nonmember a hp hu
    have := helper_weak_member_lt_nonmember b hq hv
    linarith
  · rintro p ⟨r,hr,s,hs,rfl⟩ q hq
    exact ⟨q-s,a.property.2.2 r hr (q-s) (by linarith),s,hs,by ring⟩
abbrev WeakCutAdditionClosure := @exercise_1_20_sum_closed

def exercise_1_20_add (a b : exercise_1_20_weak_cut) : exercise_1_20_weak_cut :=
  ⟨exercise_1_20_sum_set a b,exercise_1_20_sum_closed a b⟩
abbrev WeakCutAddition := @exercise_1_20_add

def exercise_1_20_zero : exercise_1_20_weak_cut := by
  refine ⟨Set.Iic (0 : ℚ), ⟨⟨0, by simp⟩, ?_, ?_⟩⟩
  swap
  · intro p hp q hq
    exact hq.le.trans hp
  intro h
  have hm : (1 : ℚ) ∈ Set.Iic 0 := h.symm ▸ Set.mem_univ 1
  norm_num at hm
abbrev WeakCutAdditiveIdentity := @exercise_1_20_zero

theorem exercise_1_20_add_comm (a b : exercise_1_20_weak_cut) :
    exercise_1_20_add a b = exercise_1_20_add b a := by
  apply Subtype.ext; ext p
  constructor <;> rintro ⟨r,hr,s,hs,he⟩
  · exact ⟨s,hs,r,hr,he.trans (add_comm _ _)⟩
  · exact ⟨s,hs,r,hr,he.trans (add_comm _ _)⟩
abbrev WeakCutAdditionCommutative := @exercise_1_20_add_comm

theorem exercise_1_20_add_assoc (a b c : exercise_1_20_weak_cut) :
    exercise_1_20_add (exercise_1_20_add a b) c = exercise_1_20_add a (exercise_1_20_add b c) := by
  apply Subtype.ext; ext p
  constructor
  · rintro ⟨r,⟨u,hu,v,hv,rfl⟩,s,hs,rfl⟩
    exact ⟨u,hu,v+s,⟨v,hv,s,hs,rfl⟩,add_assoc _ _ _⟩
  · rintro ⟨r,hr,s,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨r+u,⟨r,hr,u,hu,rfl⟩,v,hv,(add_assoc _ _ _).symm⟩
abbrev WeakCutAdditionAssociative := @exercise_1_20_add_assoc

theorem exercise_1_20_add_zero (a : exercise_1_20_weak_cut) :
    exercise_1_20_add a exercise_1_20_zero = a := by
  apply Subtype.ext; ext p
  constructor
  · rintro ⟨r,hr,s,hs,rfl⟩
    change s ≤ 0 at hs
    rcases hs.eq_or_lt with rfl | hs
    · simpa using hr
    · exact a.property.2.2 r hr (r+s) (by linarith)
  · intro hp; exact ⟨p,hp,0,by change (0 : ℚ) ≤ 0; exact le_rfl,by ring⟩
abbrev WeakCutAdditionIdentity := @exercise_1_20_add_zero

def helper_weak_open_zero : exercise_1_20_weak_cut :=
  ⟨Set.Iio 0,⟨(helper_rational_lower_ray_cut 0).1,
    (helper_rational_lower_ray_cut 0).2.1,(helper_rational_lower_ray_cut 0).2.2.1⟩⟩
abbrev OpenZeroAsWeakCut := @helper_weak_open_zero

theorem exercise_1_20_no_inverse :
    ¬ ∃ b : exercise_1_20_weak_cut, exercise_1_20_add helper_weak_open_zero b = exercise_1_20_zero := by
  rintro ⟨b,hb⟩
  have hzero : (0:ℚ) ∈ (exercise_1_20_add helper_weak_open_zero b).val := by
    rw [hb]; change (0 : ℚ) ≤ 0; exact le_rfl
  obtain ⟨p,hp,q,hq,hpq⟩ := hzero
  change p < 0 at hp
  have hpos : 0 < p/2+q := by linarith
  have hm : p/2+q ∈ (exercise_1_20_add helper_weak_open_zero b).val :=
    ⟨p/2,(show p/2<0 by linarith),q,hq,rfl⟩
  rw [hb] at hm
  exact (not_le_of_gt hpos) hm
abbrev WeakCutsFailAdditiveInverseAxiom := @exercise_1_20_no_inverse

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
