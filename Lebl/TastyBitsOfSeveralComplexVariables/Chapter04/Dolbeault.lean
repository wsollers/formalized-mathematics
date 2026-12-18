import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Exhaustion

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Filter Metric
open scoped ContDiff Topology
variable {n q : ℕ} {a : Space n} {U V : Set (Space n)} {c d : Column n}

lemma glue {X : Type*} {Y : Type*} [Inhabited Y] {ι : Type*} (W : ι → Set X) (f : ι → X → Y)
    (h : ∀ i j, EqOn (f i) (f j) (W i ∩ W j)) : ∃ F, ∀ i, EqOn F (f i) (W i) := by
  classical
  let F (x) := if e : ∃ i, x ∈ W i then f e.choose x else default
  refine ⟨F,fun i x hx => ?_⟩
  have e : ∃ j, x ∈ W j := ⟨i,hx⟩
  rw [show F x = f e.choose x from dif_pos e]
  exact h _ _ ⟨e.choose_spec,hx⟩

lemma db_local {x : Space n} (e : ∀ S, c S =ᶠ[𝓝 x] d S) (S) : db c S x = db d S x :=
  Finset.sum_congr rfl fun i _ => congrArg _ (bar_local (e _) i)

def primitive (U : Set (Space n)) (q : ℕ) (c d : Column n) :=
  degree U q d ∧ ∀ S, EqOn (db d S) (c S) U

lemma restrict_primitive (h : primitive U q c d) (s : V ⊆ U) : primitive V q c d :=
  ⟨graded_restrict h.1 s,fun S => (h.2 S).mono s⟩

theorem p144_l22 {r s t : Radius n} (h : ∀ i, s.val i < t.val i)
    (k : ∀ i, t.val i < r.val i) (o : IsOpen U) (sub : definition_1_1_1 a r ⊆ U)
    {w : Column n} (v : primitive (definition_1_1_1 a r) (q+1) c w)
    (b : primitive U (q+1) c d) : ∃ u, primitive U (q+1) c u ∧
      ∀ S, EqOn (u S) (w S) (definition_1_1_1 a s) := by
  have a₁ := restrict_primitive b sub
  have cl : Cycle (definition_1_1_1 a r) (q+1) (w-d) := by
    refine ⟨graded_sub v.1 a₁.1,fun S x hx => ?_⟩
    rw [db_sub (box_open _ _) v.1 a₁.1 S hx,v.2 S hx,a₁.2 S hx,sub_self]; rfl
  obtain ⟨θ,reg,eq⟩ := lemma_4_4_7 k cl
  obtain ⟨φ,dφ,_,sv,one⟩ := exercise_4_3_1 (box_open _ _) (compact_box a s) (inside_box a h)
  let e : Column n := fun S x => φ x * θ S x
  have dg : degree U q e := by
    refine ⟨fun S => (cutoff_product (box_open a t) (reg.1 S) dφ sv).contDiffOn,
      fun S bad x _ => ?_⟩
    by_cases z : φ x = 0
    · simp [e,z]
    simp [e,reg.2 S bad (sv (subset_closure (show x ∈ support φ from z)))]
  have p := p138_l40 o dg
  refine ⟨d + db e,⟨grade_add b.1 p,fun S x hx => ?_⟩,fun S x hx => ?_⟩
  · rw [db_add o b.1 p S hx,b.2 S hx,exercise_4_4_2 o dg.1 S hx,add_zero]
  have eq' (T) : e T =ᶠ[𝓝 x] θ T := by
    filter_upwards [one x (subset_closure hx)] with y hy
    simp [e,hy]
  change d S x + db e S x = _
  rw [db_local eq',eq S (inside_box a h (subset_closure hx))]
  simp
abbrev MatchPrimitiveByCutoff := @p144_l22

theorem p144_l27 {W : ℕ → Set (Space n)} (o : ∀ k, IsOpen (W k)) (m : Monotone W)
    {u : ℕ → Column n} (d : ∀ k, primitive (W k) q c (u k))
    (agree : ∀ k S, EqOn (u (k+1) S) (u k S) (W k)) :
    Boundary (⋃ k, W k) (q+1) c := by
  have eq (S) {i j : ℕ} (h : i ≤ j) : EqOn (u j S) (u i S) (W i) := by
    induction j, h using Nat.le_induction with
    | base => exact EqOn.refl _ _
    | succ j t ih => exact ((agree j S).mono (m t)).trans ih
  have comp (S i j) : EqOn (u i S) (u j S) (W i ∩ W j) := by
    rcases le_total i j with t|t
    · exact (eq S t).symm.mono inter_subset_left
    exact (eq S t).mono inter_subset_right
  choose F e using fun S => glue W (fun k => u k S) (comp S)
  refine ⟨F,⟨fun S x hx => ?_,fun S bad x hx => ?_⟩,fun S x hx => ?_⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have a := (o k).mem_nhds hk
    exact (((d k).1.1 S).contDiffAt a |>.congr_of_eventuallyEq
      ((e S k).eventuallyEq_of_mem a)).contDiffWithinAt
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact (e S k hk).trans ((d k).1.2 S bad hk)
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  exact (db_local (fun T => (e T k).eventuallyEq_of_mem ((o k).mem_nhds hk)) S).trans
    ((d k).2 _ hk)
abbrev StabilizedPrimitive := @p144_l27

theorem theorem_4_4_5_higher (h : p022_l06 a U) (d : Cycle U (q+2) c) : Boundary U (q+2) c := by
  obtain ⟨r,l,rfl⟩ := p144_l12 h
  let W (k) := definition_1_1_1 a (r k)
  have o (k) : IsOpen (W k) := box_open _ _
  have m : Monotone W := monotone_nat_of_le_succ fun k => subset_closure.trans (inside_box a (l k))
  have init (k) : ∃ v, primitive (W k) (q+1) c v :=
    lemma_4_4_7 (l k) (cycle_restrict d (subset_iUnion W _))
  let P (k) := primitive (W (k+2)) (q+1) c
  let R (k) (v b : Column n) := ∀ S, EqOn (b S) (v S) (W k)
  have step (k) (v) (hv : P k v) : ∃ b, P (k+1) b ∧ R k v b := by
    obtain ⟨b,t⟩ := init (k+3)
    exact p144_l22 (l k) (l (k+1)) (o _) (m (Nat.le_succ _)) hv t
  obtain ⟨f,t,b⟩ := iterate_sections (P := P) (R := R) (init 2) step
  exact p144_l27 o m (fun k => restrict_primitive (t k) (m (Nat.le_add_right k 2))) b
abbrev HigherProductPrimitives := @theorem_4_4_5_higher

theorem theorem_4_4_5 (h : p022_l06 a U) (p : ℕ) (hq : 1 ≤ q) :
    ∃ o : IsOpen U, Subsingleton (Dolbeault o p q) := by
  have o : IsOpen U := by
    obtain ⟨r,_,rfl⟩ := p144_l12 h
    exact isOpen_iUnion fun k => box_open _ _
  refine ⟨o,(exercise_4_4_6 o).mp ?_ p⟩
  match q with
  | 0 => omega
  | 1 => exact (first_iff o).mpr (theorem_4_4_5_one h)
  | k+2 => exact (p139_l07 o).mpr fun _ t => theorem_4_4_5_higher h t
abbrev DolbeaultVanishingOnPolydiscs := @theorem_4_4_5

theorem p139_l44 (o : IsOpen U) (e : U.Nonempty) {p : ℕ} (hp : p ≤ n) :
    ¬ Subsingleton (Dolbeault o p 0) := by
  let c : Column n := fun S => if S = ∅ then 1 else 0
  have h : degree U 0 c := by
    refine ⟨fun S => ?_,fun S bad => ?_⟩
    · unfold c; split <;> exact contDiffOn_const
    simp [c,show S ≠ ∅ by simpa using bad,EqOn]
  have d := (p139_l13 o h).mpr (by simp [c]; exact differentiableOn_const _)
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Block n))
    (n := p) (by simpa using hp)
  let z : exercise_4_4_4_closed o 0 := ⟨c,d⟩
  intro t
  have eq := t.elim (fun _ => (Submodule.Quotient.mk z : _ ⧸ coboundaries o 0)) 0
  have m : z ∈ coboundaries o 0 :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrFun eq (⟨S,hs⟩ : Slot n p))
  obtain ⟨x,hx⟩ := e
  have no := (p138_l61 o h).mp m.2 ∅ hx
  simp [c] at no
abbrev ConstantClassInDegreeZero := @p139_l44

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
