import Tao.Analysis1.Chapter08.Orders

namespace Tao.Analysis1.Chapter08
open Set Function
variable {X Y : Type*}

-- 224:38-39 Insert one point at a time, comparing it with the previous two endpoints.
theorem exercise_8_5_8_hint [PartialOrder X] {s : Set X} (fin : s.Finite)
    (h : TotalSubset s) (ne : s.Nonempty) : (∃ x, IsLeast s x) ∧ ∃ y, IsGreatest s y := by
  classical
  induction s, fin using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty ne).elim
  | @insert a s ha _ ih =>
    by_cases n : s.Nonempty
    · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := ih (IsChain.mono (subset_insert a s) h) n
      have m : a ∈ insert a s := mem_insert _ _
      have l : x ∈ insert a s := mem_insert_of_mem _ hx.1
      have u : y ∈ insert a s := mem_insert_of_mem _ hy.1
      constructor
      · rcases h.total m l with e | e
        · exact ⟨a,m,fun z hz => (mem_insert_iff.mp hz).elim (fun k => k.ge)
            fun k => e.trans (hx.2 k)⟩
        · exact ⟨x,l,fun z hz => (mem_insert_iff.mp hz).elim (fun k => e.trans k.ge) (fun k => hx.2 k)⟩
      · rcases h.total u m with e | e
        · exact ⟨a,m,fun z hz => (mem_insert_iff.mp hz).elim (fun k => k.le)
            fun k => (hy.2 k).trans e⟩
        · exact ⟨y,u,fun z hz => (mem_insert_iff.mp hz).elim (fun k => k.le.trans e) (fun k => hy.2 k)⟩
    · rw [not_nonempty_iff_eq_empty.mp n,insert_empty_eq]
      exact ⟨⟨a,isLeast_singleton⟩,⟨a,isGreatest_singleton⟩⟩
abbrev EndpointsByInsertion := @exercise_8_5_8_hint

-- 224:38-39 Nonempty finite subsets of a linear order have both endpoints.
theorem exercise_8_5_8 [LinearOrder X] {s : Set X} (fin : s.Finite) (ne : s.Nonempty) :
    (∃ x, IsLeast s x) ∧ ∃ y, IsGreatest s y :=
  exercise_8_5_8_hint fin (IsChain.mono (subset_univ _) (linearChain X)) ne
abbrev FiniteChainEndpoints := @exercise_8_5_8

-- 224:39-40 Finite chains are well ordered, including the empty one.
theorem exercise_8_5_8_well [PartialOrder X] {s : Set X} (fin : s.Finite) (h : TotalSubset s) :
    WellChain s := ⟨h,fun _ k n => (exercise_8_5_8_hint (fin.subset k) (IsChain.mono k h) n).1⟩
abbrev FiniteChainWellOrdered := @exercise_8_5_8_well

-- 221:10-11 Every finite totally ordered carrier is well ordered.
theorem examples_8_5_9_finite (X : Type*) [LinearOrder X] [Finite X] : WellChain (univ : Set X) :=
  exercise_8_5_8_well finite_univ (linearChain _)
abbrev FiniteLinearWellOrder := examples_8_5_9_finite

-- 225:5-8 Repeatedly take the minimum left after deleting the previous minima.
theorem exercise_8_5_9_hint [LinearOrder X] [Infinite X]
    (h : ∀ s : Set X, s.Nonempty → ∃ x, IsLeast s x) :
    ∃ a : ℕ → X, IsLeast univ (a 0) ∧ StrictMono a := by
  classical
  let R := {s : Set X // s.Infinite}
  let pick := fun s : R => (h s.val s.property.nonempty).choose
  have least (s : R) : IsLeast s.val (pick s) := (h s.val s.property.nonempty).choose_spec
  let nextSet := fun s : R => (⟨s.val \ {pick s},s.property.sdiff (finite_singleton _)⟩ : R)
  let rest : ℕ → R := Nat.rec ⟨univ,infinite_univ⟩ (fun _ s => nextSet s)
  refine ⟨fun n => pick (rest n),least (rest 0),strictMono_nat_of_lt_succ fun n => ?_⟩
  have k := (least (nextSet (rest n))).1
  exact lt_of_le_of_ne ((least (rest n)).2 k.1) fun e => k.2 e.symm
abbrev RepeatedMinimumSequence := @exercise_8_5_9_hint

-- 225:4-8 The range of a strictly increasing sequence would lack a maximum.
theorem exercise_8_5_9 [LinearOrder X]
    (h : ∀ s : Set X, s.Nonempty → (∃ x, IsLeast s x) ∧ ∃ y, IsGreatest s y) : Finite X := by
  by_contra f
  letI := not_finite_iff_infinite.mp f
  obtain ⟨a,_,ha⟩ := exercise_8_5_9_hint (X := X) fun s n => (h s n).1
  obtain ⟨y,⟨k,rfl⟩,b⟩ := (h _ (range_nonempty a)).2
  exact (ha (Nat.lt_succ_self k)).not_ge (b (mem_range_self (k+1)))
abbrev BothEndpointsForceFinite := @exercise_8_5_9

variable [PartialOrder X] {s t : Set X}

-- 225:10-12 An earliest point above a failure would have to lie strictly after that failure.
theorem exercise_8_5_10_hint (h : WellChain s) (P : X → Prop)
    (step : ∀ n ∈ s, (∀ m ∈ s, m < n → P m) → P n) :
    ¬ {n ∈ s | ∃ m ∈ s, m ≤ n ∧ ¬ P m}.Nonempty := by
  intro ne
  obtain ⟨n,hn⟩ := h.2 _ (fun _ k => k.1) ne
  obtain ⟨m,hm,le,fail⟩ := hn.1.2
  apply fail
  apply step m hm
  intro k hk lt
  by_contra bad
  exact (lt.trans_le le).not_ge (hn.2 ⟨hk,k,hk,le_rfl,bad⟩)
abbrev NoEarliestFailureCone := @exercise_8_5_10_hint

-- 225:9-12 No choice of a family of witnesses is needed for induction.
theorem exercise_8_5_10 (h : WellChain s) (P : X → Prop)
    (step : ∀ n ∈ s, (∀ m ∈ s, m < n → P m) → P n) : ∀ n ∈ s, P n := by
  intro n hn
  by_contra bad
  exact exercise_8_5_10_hint h P step ⟨n,hn,n,hn,le_rfl,bad⟩
abbrev InductionByFirstFailure := @exercise_8_5_10

-- 221:15-20 Strong induction on a well-ordered set.
theorem proposition_8_5_10 (h : WellChain s) (P : X → Prop)
    (step : ∀ n ∈ s, (∀ m ∈ s, m < n → P m) → P n) : ∀ n ∈ s, P n :=
  exercise_8_5_10 h P step
abbrev WellChainInduction := @proposition_8_5_10

-- 221:21-27 At a least point the predecessor hypothesis is vacuous.
theorem remark_8_5_11 (P : X → Prop) (step : ∀ n ∈ s, (∀ m ∈ s, m < n → P m) → P n)
    {x : X} (l : IsLeast s x) : P x :=
  step x l.1 fun _ k lt => (lt.not_ge (l.2 k)).elim
abbrev AutomaticBaseCase := @remark_8_5_11

-- 225:13-15 Compare the least elements of the two nonempty intersections, if both exist.
theorem exercise_8_5_11 (a : WellChain s) (b : WellChain t) :
    WellChain (s ∪ t) ↔ TotalSubset (s ∪ t) := by
  refine ⟨And.left,fun c => ⟨c,?_⟩⟩
  intro u sub ne
  by_cases h : (u ∩ s).Nonempty
  · obtain ⟨x,hx⟩ := a.2 _ inter_subset_right h
    by_cases k : (u ∩ t).Nonempty
    · obtain ⟨y,hy⟩ := b.2 _ inter_subset_right k
      rcases c.total (sub hx.1.1) (sub hy.1.1) with e | e
      · exact ⟨x,hx.1.1,fun z hz => (sub hz).elim (fun m => hx.2 ⟨hz,m⟩)
          fun m => e.trans (hy.2 ⟨hz,m⟩)⟩
      · exact ⟨y,hy.1.1,fun z hz => (sub hz).elim (fun m => e.trans (hx.2 ⟨hz,m⟩))
          fun m => hy.2 ⟨hz,m⟩⟩
    · exact a.2 u (fun z hz => (sub hz).resolve_right fun m => k ⟨z,hz,m⟩) ne
  · exact b.2 u (fun z hz => (sub hz).resolve_left fun m => h ⟨z,hz,m⟩) ne
abbrev WellOrderedUnionCriterion := @exercise_8_5_11

-- 225:16-23 The lexicographic relation compares second coordinates only in a tie.
theorem exercise_8_5_12_iff [PartialOrder Y] (p q : X × Y) :
    toLex p ≤ toLex q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 := Prod.Lex.le_iff
abbrev LexicographicComparison := @exercise_8_5_12_iff

-- 225:23-24 Lexicographic comparison is a partial order.
theorem exercise_8_5_12_partial (X Y : Type*) [PartialOrder X] [PartialOrder Y] :
    PosetLaws (X ×ₗ Y) (· ≤ ·) := inferInstance
abbrev LexicographicPartialOrder := exercise_8_5_12_partial

-- 225:24-25 Total factors give a total lexicographic product.
theorem exercise_8_5_12_total (X Y : Type*) [LinearOrder X] [LinearOrder Y] :
    TotalSubset (univ : Set (X ×ₗ Y)) := linearChain _
abbrev LexicographicChain := exercise_8_5_12_total

-- 225:25 Minimize the first projection and then the fiber over its least coordinate.
theorem exercise_8_5_12_well [PartialOrder Y] (a : WellChain (univ : Set X))
    (b : WellChain (univ : Set Y)) : WellChain (univ : Set (X ×ₗ Y)) := by
  constructor
  · intro p _ q _ _
    rcases a.1.total (mem_univ (ofLex p).1) (mem_univ (ofLex q).1) with e | e
    · rcases e.eq_or_lt with k | k
      · rcases b.1.total (mem_univ (ofLex p).2) (mem_univ (ofLex q).2) with l | l
        · exact .inl (Prod.Lex.le_iff.mpr (.inr ⟨k,l⟩))
        · exact .inr (Prod.Lex.le_iff.mpr (.inr ⟨k.symm,l⟩))
      · exact .inl (Prod.Lex.le_iff.mpr (.inl k))
    · rcases e.eq_or_lt with k | k
      · rcases b.1.total (mem_univ (ofLex p).2) (mem_univ (ofLex q).2) with l | l
        · exact .inl (Prod.Lex.le_iff.mpr (.inr ⟨k.symm,l⟩))
        · exact .inr (Prod.Lex.le_iff.mpr (.inr ⟨k,l⟩))
      · exact .inr (Prod.Lex.le_iff.mpr (.inl k))
  · intro u _ ne
    obtain ⟨x,hx⟩ := a.2 _ (subset_univ _) (ne.image fun p => (ofLex p).1)
    obtain ⟨p,hp,rfl⟩ := hx.1
    let v := {y : Y | toLex ((ofLex p).1,y) ∈ u}
    obtain ⟨y,hy⟩ := b.2 v (subset_univ _) ⟨(ofLex p).2,hp⟩
    refine ⟨toLex ((ofLex p).1,y),hy.1,fun q hq => Prod.Lex.le_iff.mpr ?_⟩
    rcases (hx.2 ⟨q,hq,rfl⟩).eq_or_lt with k | k
    · change (ofLex p).1 = (ofLex q).1 at k
      exact .inr ⟨k,hy.2 (show toLex ((ofLex p).1,(ofLex q).2) ∈ u by rw [k]; exact hq)⟩
    · exact .inl k
abbrev LexicographicWellOrder := @exercise_8_5_12_well

end Tao.Analysis1.Chapter08
