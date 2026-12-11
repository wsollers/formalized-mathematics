import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.ChainCoverDecomposition

/-! Finite-subset and endpoint tools for the induction in Exercise 16. -/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

def minimalPoint (P : PartialOrderData α) (a : α) : Prop := ∀ b, P.le b a → b = a
def maximalPoint (P : PartialOrderData α) (a : α) : Prop := ∀ b, P.le a b → b = a

theorem listMinimalBelow (P : PartialOrderData α) (a : α) (xs : List α) :
    ∃ m, (m = a ∨ m ∈ xs) ∧ P.le m a ∧
      ∀ x, (x = a ∨ x ∈ xs) → P.le x m → x = m := by
  classical
  induction xs with
  | nil =>
    refine ⟨a, Or.inl rfl, P.refl a, ?_⟩
    intro x hx _
    simpa using hx
  | cons b bs ih =>
    obtain ⟨m, hm, hma, hmin⟩ := ih
    by_cases hb : P.le b m
    · refine ⟨b, Or.inr (by simp), P.trans hb hma, ?_⟩
      intro x hx hxb
      rcases hx with hxa | hx
      · have he := hmin x (Or.inl hxa) (P.trans hxb hb)
        exact P.antisymm hxb (he.symm ▸ hb)
      · rcases List.mem_cons.mp hx with he | hx
        · exact he
        · have he := hmin x (Or.inr hx) (P.trans hxb hb)
          exact P.antisymm hxb (he.symm ▸ hb)
    · refine ⟨m, hm.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem b h)), hma, ?_⟩
      intro x hx hxm
      rcases hx with hxa | hx
      · exact hmin x (Or.inl hxa) hxm
      · rcases List.mem_cons.mp hx with he | hx
        · exact False.elim (hb (he ▸ hxm))
        · exact hmin x (Or.inr hx) hxm

theorem finiteComparableEndpoints (P : PartialOrderData α) (xs : List α)
    (hall : ∀ x, x ∈ xs) (a : α) :
    ∃ b t, minimalPoint P b ∧ maximalPoint P t ∧ P.le b t := by
  obtain ⟨b, _, hba, hb⟩ := listMinimalBelow P a xs
  obtain ⟨t, _, hbt, ht⟩ := listMinimalBelow (dualOrder P) b xs
  exact ⟨b, t, (fun x hx => hb x (Or.inr (hall x)) hx),
    (fun x hx => ht x (Or.inr (hall x)) hx), hbt⟩

noncomputable def subtypeEnumeration (S : SetOf α) (xs : List α) : List {x : α // S x} := by
  classical
  exact match xs with
  | [] => []
  | a :: xs => if h : S a then ⟨a, h⟩ :: subtypeEnumeration S xs else subtypeEnumeration S xs

theorem subtypeEnumerationMem (S : SetOf α) (xs : List α) (x : {x : α // S x}) :
    x ∈ subtypeEnumeration S xs ↔ x.val ∈ xs := by
  classical
  induction xs with
  | nil => simp [subtypeEnumeration]
  | cons a xs ih =>
    by_cases ha : S a
    · simp only [subtypeEnumeration, dif_pos ha, List.mem_cons, ih]
      constructor
      · exact Or.imp (congrArg Subtype.val) id
      · exact Or.imp (fun h => Subtype.ext h) id
    · simp only [subtypeEnumeration, dif_neg ha, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (he | hx)
        · exact False.elim (ha (he ▸ x.property))
        · exact hx

theorem subtypeEnumerationLength (S : SetOf α) (xs : List α) :
    (subtypeEnumeration S xs).length ≤ xs.length := by
  classical
  induction xs with
  | nil => simp [subtypeEnumeration]
  | cons a xs ih =>
    by_cases ha : S a <;> simp only [subtypeEnumeration, ha, dite_true, dite_false, List.length_cons] <;> omega

theorem subtypeEnumerationShorter (S : SetOf α) (xs : List α)
    (hproper : ∃ a, a ∈ xs ∧ ¬ S a) : (subtypeEnumeration S xs).length < xs.length := by
  classical
  induction xs with
  | nil => simp at hproper
  | cons a xs ih =>
    by_cases ha : S a
    · have hp : ∃ b, b ∈ xs ∧ ¬ S b := by
        obtain ⟨b, hb, hnb⟩ := hproper
        rcases List.mem_cons.mp hb with he | hb
        · exact False.elim (hnb (he.symm ▸ ha))
        · exact ⟨b, hb, hnb⟩
      have h := ih hp
      simp only [subtypeEnumeration, dif_pos ha, List.length_cons]
      omega
    · have h := subtypeEnumerationLength S xs
      simp only [subtypeEnumeration, dif_neg ha, List.length_cons]
      omega

theorem subtypeAntichainMap (P : PartialOrderData α) (S : SetOf α)
    (xs : List {x : α // S x}) (hx : antichainList (inducedPartialOrder P S) xs) :
    antichainList P (xs.map Subtype.val) := List.Pairwise.map Subtype.val (fun _ _ h => h) hx

theorem padChainCover (P : PartialOrderData α) {m n : Nat} (hmn : m ≤ n)
    (C : Fin m → SetOf α) (hC : chainCover P C) :
    ∃ D : Fin n → SetOf α, chainCover P D := by
  let D : Fin n → SetOf α := fun i x => ∃ h : i.val < m, C ⟨i.val, h⟩ x
  refine ⟨D, ?_, ?_⟩
  · intro i a b
    obtain ⟨ha, hca⟩ := a.property
    obtain ⟨hb, hcb⟩ := b.property
    exact hC.1 ⟨i.val, ha⟩ ⟨a.val, hca⟩ ⟨b.val, hcb⟩
  · intro x
    obtain ⟨i, hi⟩ := hC.2 x
    exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩, i.isLt, hi⟩

theorem appendComplementChain (P : PartialOrderData α) (S : SetOf α)
    (hS : subchain P S) {m : Nat}
    (C : Fin m → SetOf {x : α // ¬ S x}) (hC : chainCover (inducedPartialOrder P (fun x => ¬ S x)) C) :
    ∃ D : Fin (m + 1) → SetOf α, chainCover P D := by
  let D : Fin (m + 1) → SetOf α := Fin.cases S
    (fun i x => ∃ h : ¬ S x, C i ⟨x, h⟩)
  refine ⟨D, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hS
    · intro a b
      obtain ⟨ha, hca⟩ := a.property
      obtain ⟨hb, hcb⟩ := b.property
      exact hC.1 j ⟨⟨a.val, ha⟩, hca⟩ ⟨⟨b.val, hb⟩, hcb⟩
  · intro x
    by_cases hx : S x
    · exact ⟨0, hx⟩
    · obtain ⟨i, hi⟩ := hC.2 ⟨x, hx⟩
      exact ⟨i.succ, hx, hi⟩

def liftSubsetFamily (S : SetOf α) {n : Nat} (C : Fin n → SetOf {x : α // S x}) :
    Fin n → SetOf α := fun i x => ∃ h : S x, C i ⟨x, h⟩

theorem liftSubsetCover (P : PartialOrderData α) (S : SetOf α) {n : Nat}
    (C : Fin n → SetOf {x : α // S x}) (hC : chainCover (inducedPartialOrder P S) C) :
    (∀ i, subchain P (liftSubsetFamily S C i)) ∧
    (∀ i x, liftSubsetFamily S C i x → S x) ∧
    (∀ x, S x → ∃ i, liftSubsetFamily S C i x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a b
    obtain ⟨ha, hca⟩ := a.property
    obtain ⟨hb, hcb⟩ := b.property
    exact hC.1 i ⟨⟨a.val, ha⟩, hca⟩ ⟨⟨b.val, hb⟩, hcb⟩
  · intro i x hx
    exact hx.choose
  · intro x hx
    obtain ⟨i, hi⟩ := hC.2 ⟨x, hx⟩
    exact ⟨i, hx, hi⟩

theorem combineHullSubtypeCovers (P : PartialOrderData α) (xs : List α)
    (hx : antichainList P xs)
    (hmax : ∀ ys, antichainList P ys → ys.length ≤ xs.length)
    (hL : ∃ C : Fin xs.length → SetOf {x : α // antichainLowerHull P (fun a => a ∈ xs) x},
      chainCover (inducedPartialOrder P (antichainLowerHull P (fun a => a ∈ xs))) C)
    (hU : ∃ C : Fin xs.length → SetOf {x : α // antichainUpperHull P (fun a => a ∈ xs) x},
      chainCover (inducedPartialOrder P (antichainUpperHull P (fun a => a ∈ xs))) C) :
    ∃ C : Fin xs.length → SetOf α, chainCover P C := by
  let A : SetOf α := fun a => a ∈ xs
  let SL := antichainLowerHull P A
  let SU := antichainUpperHull P A
  let a : Fin xs.length → α := fun i => xs[i.val]
  have ha : ∀ i, A (a i) := fun i => List.getElem_mem i.isLt
  have hn : xs.Nodup := hx.imp (by intro a b h he; subst b; exact h.1 (P.refl a))
  have hanti : ∀ i j, P.le (a i) (a j) → i = j := by
    intro i j h
    apply Fin.ext
    exact (List.getElem_inj hn).mp (antichainListLeEq P xs hx _ _ (ha i) (ha j) h)
  let aL : Fin xs.length → {x : α // SL x} := fun i => ⟨a i, a i, ha i, P.refl _⟩
  let aU : Fin xs.length → {x : α // SU x} := fun i => ⟨a i, a i, ha i, P.refl _⟩
  obtain ⟨CL, hCL⟩ := hL
  obtain ⟨CU, hCU⟩ := hU
  obtain ⟨DL, hDL, hDLa⟩ := chainCoverAnchoredReindex (inducedPartialOrder P SL) CL hCL aL hanti
  obtain ⟨DU, hDU, hDUa⟩ := chainCoverAnchoredReindex (inducedPartialOrder P SU) CU hCU aU hanti
  have hLiftL := liftSubsetCover P SL DL hDL
  have hLiftU := liftSubsetCover P SU DU hDU
  refine ⟨fun i x => liftSubsetFamily SL DL i x ∨ liftSubsetFamily SU DU i x, ?_⟩
  exact joinAntichainHullCovers P A (antichainListSubset P xs hx) a ha
    (liftSubsetFamily SL DL) (liftSubsetFamily SU DU) hLiftL.1 hLiftU.1
    (fun i => ⟨(aL i).property, hDLa i⟩) (fun i => ⟨(aU i).property, hDUa i⟩)
    hLiftL.2.1 hLiftU.2.1 hLiftL.2.2 hLiftU.2.2 (maximumAntichainHullsCover P xs hx hmax)

theorem boundaryAntichainRemoval (P : PartialOrderData α) (n : Nat)
    (hwidth : ∀ xs, antichainList P xs → xs.length ≤ n)
    (hboundary : ∀ xs, antichainList P xs → xs.length = n →
      (∀ x, antichainLowerHull P (fun a => a ∈ xs) x) ∨
      (∀ x, antichainUpperHull P (fun a => a ∈ xs) x))
    (b t : α) (hb : minimalPoint P b) (ht : maximalPoint P t) :
    ∀ xs : List {x : α // ¬ (x = b ∨ x = t)},
      antichainList (inducedPartialOrder P (fun x => ¬ (x = b ∨ x = t))) xs →
      xs.length < n := by
  intro xs hxs
  have hm := subtypeAntichainMap P (fun x => ¬ (x = b ∨ x = t)) xs hxs
  have hlen := hwidth (xs.map Subtype.val) hm
  have hne : (xs.map Subtype.val).length ≠ n := by
    intro he
    rcases hboundary (xs.map Subtype.val) hm he with hL | hU
    · obtain ⟨a, ha, hta⟩ := hL t
      have hat := ht a hta
      obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
      exact x.property (Or.inr (hx.trans hat))
    · obtain ⟨a, ha, hab⟩ := hU b
      have hab' := hb a hab
      obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
      exact x.property (Or.inl (hx.trans hab'))
  simp only [List.length_map] at hlen hne
  omega

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
