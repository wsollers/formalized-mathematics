import Halmos.NaiveSetTheory.Section19.Arithmetic

namespace Halmos.NaiveSetTheory.Section20
universe u v

theorem theorem_P086L007 (A : ZFSet.{u}) (h : A.IsOrdinal) : A.IsTransitive := h.isTransitive
abbrev OrdinalIsTransitive := @theorem_P086L007

theorem theorem_P086L013 (A x : ZFSet.{u}) (h : A.IsOrdinal) (hx : x ∈ A) :
    x.IsOrdinal ∧ ∀ y ∈ x, ZFSet.sep (fun z => z ∈ y) x = ZFSet.sep (fun z => z ∈ y) A := by
  refine ⟨h.mem hx,fun y hy => ?_⟩
  rw [Section19.MembershipSegment x y ((h.mem hx).subset_of_mem hy),
    Section19.MembershipSegment A y (h.subset_of_mem (h.mem_trans hy hx))]
abbrev MemberOfOrdinalIsOrdinal := @theorem_P086L013

theorem theorem_P086L017 (A x : ZFSet.{u}) (h : A.IsOrdinal) (hx : x ∈ A) :
    (ZFSet.sep (fun y => y ∈ x) A).IsOrdinal := by
  rw [Section19.MembershipSegment A x (h.subset_of_mem hx)]
  exact h.mem hx
abbrev OrdinalInitialSegmentIsOrdinal := @theorem_P086L017

abbrev OrdinalSimilarity (A B : ZFSet.{u}) :=
  Subrel (· ∈ ·) (· ∈ A) ≃r Subrel (· ∈ ·) (· ∈ B)

theorem theorem_P086L021 (A B : ZFSet.{u}) (hA : A.IsOrdinal) (hB : B.IsOrdinal)
    (e : OrdinalSimilarity A B) : ∀ x, (e x).val = x.val := by
  have h : ∀ x : ZFSet.{u}, ∀ hx : x ∈ A, (e ⟨x,hx⟩).val = x := by
    intro x
    apply ZFSet.mem_wf.induction x
    intro x ih hx
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzB := hB.mem_trans hz (e ⟨x,hx⟩).property
      let y := e.symm ⟨z,hzB⟩
      have he : (e y).val = z := congrArg (fun t : {t : ZFSet.{u} // t ∈ B} => t.val) (e.apply_symm_apply ⟨z,hzB⟩)
      have hy : Subrel (· ∈ ·) (· ∈ A) y ⟨x,hx⟩ := e.map_rel_iff.mp (by change (e y).val ∈ (e ⟨x,hx⟩).val; rw [he]; exact hz)
      have hiy := ih y.val hy y.property
      exact (he.symm.trans hiy) ▸ hy
    · intro hz
      have hzA := hA.mem_trans hz hx
      have hrel := e.map_rel_iff.mpr (show Subrel (· ∈ ·) (· ∈ A) ⟨z,hzA⟩ ⟨x,hx⟩ from hz)
      change (e ⟨z,hzA⟩).val ∈ (e ⟨x,hx⟩).val at hrel
      rw [ih z hz hzA] at hrel
      exact hrel
  exact fun x => h x.val x.property
abbrev OrdinalSimilarityIsPointwiseIdentity := @theorem_P086L021

theorem prose_candidate_P086L019 (A B : ZFSet.{u}) (hA : A.IsOrdinal) (hB : B.IsOrdinal)
    (e : OrdinalSimilarity A B) : A = B := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    have he := OrdinalSimilarityIsPointwiseIdentity A B hA hB e ⟨x,hx⟩
    have hm := (e ⟨x,hx⟩).property
    simpa only [he] using hm
  · intro hx
    have he := OrdinalSimilarityIsPointwiseIdentity B A hB hA e.symm ⟨x,hx⟩
    have hm := (e.symm ⟨x,hx⟩).property
    simpa only [he] using hm
abbrev SimilarOrdinalsEqual := @prose_candidate_P086L019

open scoped InitialSeg
theorem theorem_P087L009 (A B : ZFSet.{u}) (hA : A.IsOrdinal) (hB : B.IsOrdinal) :
    B ∈ A ↔ Nonempty (Subrel (· ∈ ·) (· ∈ B) ≺i Subrel (· ∈ ·) (· ∈ A)) := by
  constructor
  · intro h
    exact ⟨{
      toFun := fun x => ⟨x.val,hA.mem_trans x.property h⟩
      inj' := fun _ _ he => Subtype.ext (congrArg (fun z : {z : ZFSet.{u} // z ∈ A} => z.val) he)
      map_rel_iff' := Iff.rfl
      top := ⟨B,h⟩
      mem_range_iff_rel' := fun x => ⟨fun ⟨y,hy⟩ => by cases hy; exact y.property,
        fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩⟩ }⟩
  · rintro ⟨p⟩
    let f : Subrel (· ∈ ·) (· ∈ B) ↪r Subrel (· ∈ ·) (· ∈ p.top.val) := {
      toFun := fun x => ⟨(p x).val,p.lt_top x⟩
      inj' := fun x y h => p.injective (Subtype.ext (congrArg (fun z : {z : ZFSet.{u} // z ∈ p.top.val} => z.val) h))
      map_rel_iff' := p.map_rel_iff }
    have hf : Function.Surjective f := by
      intro y
      have hyA := hA.mem_trans y.property p.top.property
      obtain ⟨x,hx⟩ := p.mem_range_of_rel_top (show Subrel (· ∈ ·) (· ∈ A) ⟨y.val,hyA⟩ p.top from y.property)
      exact ⟨x,Subtype.ext (congrArg (fun z : {z : ZFSet.{u} // z ∈ A} => z.val) hx)⟩
    have he := SimilarOrdinalsEqual B p.top.val hB (hA.mem p.top.property) (RelIso.ofSurjective f hf)
    exact he.symm ▸ p.top.property
abbrev OrdinalMembershipIffContinuation := @theorem_P087L009

theorem theorem_P087L012 (A B : ZFSet.{u}) (hA : A.IsOrdinal) (hB : B.IsOrdinal) :
    B ∈ A ↔ B ⊂ A := by
  constructor
  · intro h
    exact ⟨hA.subset_of_mem h,fun hs => ZFSet.mem_irrefl B (hs h)⟩
  · intro h
    rcases (hB.subset_iff_eq_or_mem hA).mp h.1 with he | hm
    · exact False.elim (h.2 (he ▸ (fun _ hx => hx)))
    · exact hm
abbrev OrdinalMembershipIffProperInclusion := @theorem_P087L012

abbrev definition_P087L017 (a b : Ordinal.{u}) := a < b
abbrev OrdinalLess := @definition_P087L017

theorem OrdinalLessBridge (a b : Ordinal.{u}) : OrdinalLess a b ↔ a.toZFSet ∈ b.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.symm

theorem theorem_P087L020 (A B : ZFSet.{u}) (hA : A.IsOrdinal) (hB : B.IsOrdinal) :
    (A = B ∧ A ∉ B ∧ B ∉ A) ∨ (A ∈ B ∧ A ≠ B ∧ B ∉ A) ∨
      (B ∈ A ∧ A ≠ B ∧ A ∉ B) := by
  rcases hA.mem_trichotomous hB with h | h | h
  · exact Or.inr (Or.inl ⟨h,fun he => ZFSet.mem_irrefl B (he ▸ h),fun hb => ZFSet.mem_asymm h hb⟩)
  · subst B
    exact Or.inl ⟨rfl,ZFSet.mem_irrefl A,ZFSet.mem_irrefl A⟩
  · exact Or.inr (Or.inr ⟨h,fun he => ZFSet.mem_irrefl B (he ▸ h),fun ha => ZFSet.mem_asymm h ha⟩)
abbrev OrdinalTrichotomy := @theorem_P087L020

theorem theorem_P087L024 (E : ZFSet.{u}) (h : ∀ x ∈ E, ZFSet.IsOrdinal x) :
    ∀ x ∈ E, ∀ y ∈ E, (x ∈ y ∨ x = y) ∨ (y ∈ x ∨ y = x) := by
  intro x hx y hy
  rcases (h x hx).mem_trichotomous (h y hy) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
abbrev SetOfOrdinalsTotallyOrdered := @theorem_P087L024

theorem theorem_P087L025 (E : ZFSet.{u}) (h : ∀ x ∈ E, ZFSet.IsOrdinal x) :
    IsWellOrder {x : ZFSet.{u} // x ∈ E} (Subrel (· ∈ ·) (· ∈ E)) := {
  wf := (Subrel.relEmbedding (· ∈ ·) (· ∈ E)).wellFounded ZFSet.mem_wf
  trichotomous := fun x y hxy hyx => by
    rcases (h x x.property).mem_trichotomous (h y y.property) with he | he | he
    · exact False.elim (hxy he)
    · exact Subtype.ext he
    · exact False.elim (hyx he) }
abbrev SetOfOrdinalsWellOrdered := @theorem_P087L025




open scoped Ordinal

theorem theorem_P087L032 (A : ZFSet.{u}) (hA : A.IsOrdinal) :
    (A : Set ZFSet.{u}).Finite ↔ ∃ n : ℕ, A = Section11.FiniteNumeralNotation n := by
  have hf : (A : Set ZFSet.{u}).Finite ↔ A.rank < ω := by
    change Finite A ↔ _
    rw [← Cardinal.mk_lt_aleph0_iff,ZFSet.cardinalMk_coe_sort,Cardinal.lift_lt_aleph0]
    rw [← hA.toZFSet_rank_eq,Ordinal.card_toZFSet,Ordinal.rank_toZFSet,Ordinal.card_lt_aleph0]
  rw [hf,Ordinal.lt_omega0]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [← hA.toZFSet_rank_eq,hn]⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,Ordinal.rank_toZFSet _⟩
abbrev FiniteOrdinalsAreNaturals := @theorem_P087L032

abbrev prose_candidate_P087L033 (a : Ordinal.{u}) := ω ≤ a
abbrev TransfiniteOrdinal := @prose_candidate_P087L033

theorem TransfiniteOrdinalBridge (a : Ordinal.{u}) :
    TransfiniteOrdinal a ↔ ¬ ∃ n : ℕ, a = n := by rw [← Ordinal.lt_omega0,not_lt]

theorem theorem_P087L034 : IsLeast {a : Ordinal.{u} | TransfiniteOrdinal a} ω :=
  ⟨(show (ω : Ordinal.{u}) ≤ ω from le_rfl),fun _ ha => ha⟩
abbrev OmegaLeastTransfiniteOrdinal := @theorem_P087L034

theorem theorem_P087L035 (a : Ordinal.{u}) (ha : a < ω) (hne : a ≠ 0) :
    ∃ b, b ⋖ a := by
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from fun h => hne (by simp [h]))
  refine ⟨(m : Ordinal),?_⟩
  simpa only [Nat.cast_succ,Order.succ_eq_add_one] using Order.covBy_succ (m : Ordinal)
abbrev NonzeroFiniteOrdinalHasImmediatePredecessor := @theorem_P087L035

theorem theorem_P087L036 (a b : Ordinal.{u}) : b ⋖ a ↔ a = Order.succ b :=
  Order.succ_eq_iff_covBy.symm.trans eq_comm
abbrev OrdinalImmediatePredecessorIsSuccessor := @theorem_P087L036

abbrev prose_candidate_P087L037 (a : Ordinal.{u}) := Order.IsSuccLimit a
abbrev LimitOrdinal := @prose_candidate_P087L037

theorem LimitOrdinalBridge (a : Ordinal.{u}) :
    LimitOrdinal a ↔ TransfiniteOrdinal a ∧ ¬ ∃ b, b ⋖ a := by
  constructor
  · intro h
    exact ⟨Ordinal.omega0_le_of_isSuccLimit h,fun ⟨b,hb⟩ => h.isSuccPrelimit b hb⟩
  · rintro ⟨ha,h⟩
    apply Ordinal.isSuccLimit_iff.mpr
    refine ⟨ne_of_gt (Ordinal.omega0_pos.trans_le ha),?_⟩
    exact fun b hb => h ⟨b,hb⟩

theorem theorem_P087L037O02 : TransfiniteOrdinal (ω : Ordinal.{u}) ∧ ¬ ∃ b, b ⋖ (ω : Ordinal.{u}) :=
  (LimitOrdinalBridge _).mp Ordinal.isSuccLimit_omega0
abbrev TransfiniteOrdinalMayLackPredecessor := @theorem_P087L037O02

theorem prose_candidate_P087L043 (C : ZFSet.{u}) (h : ∀ A ∈ C, ZFSet.IsOrdinal A) :
    (ZFSet.sUnion C).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro x hx y hy
    obtain ⟨A,hA,hx⟩ := ZFSet.mem_sUnion.mp hx
    exact ZFSet.mem_sUnion.mpr ⟨A,hA,(h A hA).mem_trans hy hx⟩
  · intro x hx
    obtain ⟨A,hA,hx⟩ := ZFSet.mem_sUnion.mp hx
    exact (h A hA).mem hx
abbrev UnionOfOrdinalsIsOrdinal := @prose_candidate_P087L043

theorem theorem_P087L044 (C : ZFSet.{u}) (h : ∀ A ∈ C, ZFSet.IsOrdinal A) :
    (ZFSet.sUnion C).IsOrdinal ∧ ∀ A ∈ C, A ⊆ ZFSet.sUnion C :=
  ⟨UnionOfOrdinalsIsOrdinal C h,fun A hA _ hx => ZFSet.mem_sUnion.mpr ⟨A,hA,hx⟩⟩
abbrev OrdinalUnionUpperBound := @theorem_P087L044

theorem theorem_P088L008 (C : ZFSet.{u}) (h : ∀ A ∈ C, ZFSet.IsOrdinal A) :
    (ZFSet.sUnion C).IsOrdinal ∧
    (∀ A ∈ C, A ⊆ ZFSet.sUnion C) ∧
    (∀ B : ZFSet.{u}, B.IsOrdinal → (∀ A ∈ C, A ⊆ B) → ZFSet.sUnion C ⊆ B) ∧
    ZFSet.sUnion (∅ : ZFSet.{u}) = ∅ := by
  refine ⟨UnionOfOrdinalsIsOrdinal C h,(OrdinalUnionUpperBound C h).2,?_,?_⟩
  · intro B _ hB x hx
    obtain ⟨A,hA,hx⟩ := ZFSet.mem_sUnion.mp hx
    exact hB A hA hx
  · ext x
    simp
abbrev OrdinalUnionIsSupremum := @theorem_P088L008

theorem prose_candidate_P088L014 (A : ZFSet.{u}) (h : A.IsOrdinal) :
    (Section11.Successor A).IsOrdinal ∧ A ∈ Section11.Successor A ∧ A ∉ A := by
  refine ⟨ZFSet.isOrdinal_succ h,ZFSet.mem_insert_iff.mpr (Or.inl rfl),?_⟩
  intro hAA
  exact h.isWellOrder.wf.irrefl.irrefl ⟨A,hAA⟩ hAA
abbrev OrdinalSuccessorStrictlyGreater := @prose_candidate_P088L014

theorem theorem_P088L011 : ¬ ∃ C : ZFSet.{u}, ∀ A, A ∈ C ↔ ZFSet.IsOrdinal A := by
  rintro ⟨C,hC⟩
  have h : ∀ A ∈ C, ZFSet.IsOrdinal A := fun A ha => (hC A).mp ha
  let U := ZFSet.sUnion C
  have hu := UnionOfOrdinalsIsOrdinal C h
  have hs := OrdinalSuccessorStrictlyGreater U hu
  have hin := (hC (Section11.Successor U)).mpr hs.1
  exact hs.2.2 ((OrdinalUnionUpperBound C h).2 _ hin hs.2.1)
abbrev NoSetOfAllOrdinals := @theorem_P088L011


end Halmos.NaiveSetTheory.Section20
