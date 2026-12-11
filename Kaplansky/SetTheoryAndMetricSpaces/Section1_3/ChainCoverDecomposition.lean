import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.ChainCoverBounds

/-! Decomposition lemmas for Section 1.3 Exercise 16.
A maximum antichain separates the carrier into its lower and upper hulls.
Matching chains can be joined through their common antichain anchor.
The induction establishing the required covers is not assumed here.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

theorem antichainListLeEq (P : PartialOrderData α) (xs : List α)
    (hxs : antichainList P xs) : ∀ a b, a ∈ xs → b ∈ xs → P.le a b → a = b := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.pairwise_cons.mp hxs
    intro a b ha hb hab
    rcases List.mem_cons.mp ha with hea | hat
    · rcases List.mem_cons.mp hb with heb | hbt
      · exact hea.trans heb.symm
      · exact False.elim ((ht b hbt).1 (hea ▸ hab))
    · rcases List.mem_cons.mp hb with heb | hbt
      · exact False.elim ((ht a hat).2 (heb ▸ hab))
      · exact ih hts a b hat hbt hab

theorem antichainListSubset (P : PartialOrderData α) (xs : List α)
    (hxs : antichainList P xs) : antichainSubset P (fun x => x ∈ xs) := by
  intro a b
  constructor
  · intro hab
    exact Subtype.ext (antichainListLeEq P xs hxs a.val b.val a.property b.property hab)
  · intro he
    subst b
    exact P.refl a.val

def antichainLowerHull (P : PartialOrderData α) (A : SetOf α) : SetOf α :=
  fun x => ∃ a, A a ∧ P.le x a

def antichainUpperHull (P : PartialOrderData α) (A : SetOf α) : SetOf α :=
  fun x => ∃ a, A a ∧ P.le a x

theorem antichainHullsIntersection (P : PartialOrderData α) (A : SetOf α)
    (hA : antichainSubset P A) (x : α) :
    (antichainLowerHull P A x ∧ antichainUpperHull P A x) ↔ A x := by
  constructor
  · rintro ⟨⟨a, ha, hxa⟩, b, hb, hbx⟩
    have he := (hA ⟨b, hb⟩ ⟨a, ha⟩).mp (P.trans hbx hxa)
    have hba : b = a := congrArg Subtype.val he
    subst b
    have hxa' := P.antisymm hxa hbx
    exact hxa' ▸ ha
  · intro hx
    exact ⟨⟨x, hx, P.refl x⟩, ⟨x, hx, P.refl x⟩⟩

theorem maximumAntichainHullsCover (P : PartialOrderData α) (xs : List α)
    (hxs : antichainList P xs)
    (hmax : ∀ ys, antichainList P ys → ys.length ≤ xs.length) :
    ∀ x, antichainLowerHull P (fun a => a ∈ xs) x ∨
      antichainUpperHull P (fun a => a ∈ xs) x := by
  classical
  intro x
  by_cases hl : antichainLowerHull P (fun a => a ∈ xs) x
  · exact Or.inl hl
  · right
    apply Classical.byContradiction
    intro hu
    have hnew : antichainList P (x :: xs) := List.pairwise_cons.mpr ⟨by
      intro a ha
      exact ⟨fun h => hl ⟨a, ha, h⟩, fun h => hu ⟨a, ha, h⟩⟩, hxs⟩
    have h := hmax (x :: xs) hnew
    simp only [List.length_cons] at h
    omega

theorem lowerHullChainAnchor (P : PartialOrderData α) (A C : SetOf α)
    (hA : antichainSubset P A) (hC : subchain P C) (a : α)
    (ha : A a) (hca : C a) (hlower : ∀ x, C x → antichainLowerHull P A x) :
    ∀ x, C x → P.le x a := by
  intro x hx
  rcases hC ⟨x, hx⟩ ⟨a, hca⟩ with h | h
  · exact h
  · obtain ⟨b, hb, hxb⟩ := hlower x hx
    have he := (hA ⟨a, ha⟩ ⟨b, hb⟩).mp (P.trans h hxb)
    have hab : a = b := congrArg Subtype.val he
    exact hab.symm ▸ hxb

theorem upperHullChainAnchor (P : PartialOrderData α) (A C : SetOf α)
    (hA : antichainSubset P A) (hC : subchain P C) (a : α)
    (ha : A a) (hca : C a) (hupper : ∀ x, C x → antichainUpperHull P A x) :
    ∀ x, C x → P.le a x := by
  intro x hx
  rcases hC ⟨a, hca⟩ ⟨x, hx⟩ with h | h
  · exact h
  · obtain ⟨b, hb, hbx⟩ := hupper x hx
    have he := (hA ⟨b, hb⟩ ⟨a, ha⟩).mp (P.trans hbx h)
    have hba : b = a := congrArg Subtype.val he
    exact hba ▸ hbx

theorem joinAnchoredChains (P : PartialOrderData α) (L U : SetOf α) (a : α)
    (hL : subchain P L) (hU : subchain P U)
    (hlower : ∀ x, L x → P.le x a) (hupper : ∀ x, U x → P.le a x) :
    subchain P (fun x => L x ∨ U x) := by
  intro x y
  rcases x.property with hx | hx <;> rcases y.property with hy | hy
  · exact hL ⟨x.val, hx⟩ ⟨y.val, hy⟩
  · exact Or.inl (P.trans (hlower x.val hx) (hupper y.val hy))
  · exact Or.inr (P.trans (hlower y.val hy) (hupper x.val hx))
  · exact hU ⟨x.val, hx⟩ ⟨y.val, hy⟩

theorem joinAntichainHullCovers (P : PartialOrderData α) (A : SetOf α)
    (hA : antichainSubset P A) {n : Nat} (a : Fin n → α)
    (ha : ∀ i, A (a i)) (L U : Fin n → SetOf α)
    (hL : ∀ i, subchain P (L i)) (hU : ∀ i, subchain P (U i))
    (hLa : ∀ i, L i (a i)) (hUa : ∀ i, U i (a i))
    (hLower : ∀ i x, L i x → antichainLowerHull P A x)
    (hUpper : ∀ i x, U i x → antichainUpperHull P A x)
    (hcoverL : ∀ x, antichainLowerHull P A x → ∃ i, L i x)
    (hcoverU : ∀ x, antichainUpperHull P A x → ∃ i, U i x)
    (hsplit : ∀ x, antichainLowerHull P A x ∨ antichainUpperHull P A x) :
    chainCover P (fun i x => L i x ∨ U i x) := by
  constructor
  · intro i
    exact joinAnchoredChains P (L i) (U i) (a i) (hL i) (hU i)
      (lowerHullChainAnchor P A (L i) hA (hL i) (a i) (ha i) (hLa i) (hLower i))
      (upperHullChainAnchor P A (U i) hA (hU i) (a i) (ha i) (hUa i) (hUpper i))
  · intro x
    rcases hsplit x with h | h
    · obtain ⟨i, hi⟩ := hcoverL x h
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := hcoverU x h
      exact ⟨i, Or.inr hi⟩

theorem finInjectionSurjective (n : Nat) (f : Fin n → Fin n)
    (hinj : ∀ i j, f i = f j → i = j) : ∀ b, ∃ a, f a = b := by
  classical
  have hn0 : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    have hval := congrArg Fin.val he
    simp only [List.getElem_finRange, Fin.val_cast] at hval
    exact (Nat.ne_of_lt hij) hval
  let ys := (List.finRange n).map f
  have hn : ys.Nodup := List.Pairwise.map f
    (fun i j h he => h (hinj i j he)) hn0
  intro b
  apply Classical.byContradiction
  intro hb
  have hlen := nodupListLengthBound ys ((List.finRange n).erase b) hn (by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    apply (List.mem_erase_of_ne (fun he => hb ⟨i, he⟩)).mpr
    exact List.mem_finRange _)
  rw [List.length_erase_of_mem (List.mem_finRange b)] at hlen
  have hylen : ys.length = n := by simp [ys]
  have hnlen : (List.finRange n).length = n := List.length_finRange
  have hpos := b.isLt
  omega

theorem chainCoverAnchoredReindex (P : PartialOrderData α) {n : Nat}
    (C : Fin n → SetOf α) (hC : chainCover P C) (a : Fin n → α)
    (hanti : ∀ i j, P.le (a i) (a j) → i = j) :
    ∃ D : Fin n → SetOf α, chainCover P D ∧ ∀ i, D i (a i) := by
  classical
  let c : Fin n → Fin n := fun i => Classical.choose (hC.2 (a i))
  have hc : ∀ i, C (c i) (a i) := fun i => Classical.choose_spec (hC.2 (a i))
  have hci : ∀ i j, c i = c j → i = j := by
    intro i j he
    have hj : C (c i) (a j) := he.symm ▸ hc j
    rcases (hC.1 (c i)) ⟨a i, hc i⟩ ⟨a j, hj⟩ with h | h
    · exact hanti i j h
    · exact (hanti j i h).symm
  have hcs := finInjectionSurjective n c hci
  refine ⟨fun i => C (c i), ⟨fun i => hC.1 (c i), ?_⟩, hc⟩
  intro x
  obtain ⟨j, hj⟩ := hC.2 x
  obtain ⟨i, hi⟩ := hcs j
  exact ⟨i, by change C (c i) x; rw [hi]; exact hj⟩

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
