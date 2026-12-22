import Manin.ACourseInLogicForMathematicians.Chapter05.PositiveComputability
import Mathlib.Computability.Primrec.List

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter07

open Manin.ACourseInLogicForMathematicians.Chapter05

def item_7_1_2 {S : Type} (N : S → ℕ) := Function.Injective N ∧ ComputablePred (fun n => n ∈ Set.range N)
abbrev Numbering := @item_7_1_2

def item_7_1_2_trans {S : Type} (N M : S → ℕ) := ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, f (N x) = M x
abbrev CodeTranslation := @item_7_1_2_trans

def item_7_1_2_eq {S : Type} (N M : S → ℕ) := item_7_1_2_trans N M ∧ item_7_1_2_trans M N
abbrev MutualTranslation := @item_7_1_2_eq

private theorem translate_trans {S : Type} {N M K : S → ℕ}
    (h : item_7_1_2_trans N M) (k : item_7_1_2_trans M K) : item_7_1_2_trans N K := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨fun n => g (f n), hg.comp hf, fun x => by rw [ef, eg]⟩

theorem item_7_1_3_a (S : Type) : Equivalence (item_7_1_2_eq (S := S)) := by
  constructor
  · intro N
    have h : item_7_1_2_trans N N := ⟨id, Computable.id, fun _ => rfl⟩
    exact ⟨h, h⟩
  · intro N M h
    exact ⟨h.2, h.1⟩
  · intro N M K h k
    exact ⟨translate_trans h.1 k.1, translate_trans k.2 h.2⟩
abbrev MutualTranslationEquivalence := @item_7_1_3_a

def item_7_1_4_dec {S : Type} (N : S → ℕ) (T : Set S) := ComputablePred (fun n => n ∈ N '' T)
abbrev DecidableInNumbering := @item_7_1_4_dec

def item_7_1_4_re {S : Type} (N : S → ℕ) (T : Set S) := REPred (fun n => n ∈ N '' T)
abbrev EnumerableInNumbering := @item_7_1_4_re

abbrev item_7_1_8 (A : Type) := List A
abbrev Expression := @item_7_1_8

theorem item_7_1_8_length {A : Type} [Primcodable A] : Primrec (@List.length A) := Primrec.list_length
abbrev ExpressionLength := @item_7_1_8_length

theorem item_7_1_8_get {A : Type} [Primcodable A] : Primrec₂ (fun (x : List A) (i : ℕ) => x[i]?) :=
  Primrec.list_getElem?
abbrev ExpressionCoordinate := @item_7_1_8_get

theorem item_7_1_8_append {A : Type} [Primcodable A] : Primrec₂ (fun (x y : List A) => x ++ y) := Primrec.list_append
abbrev Juxtaposition := @item_7_1_8_append

def item_7_2_2 (D T : ℕ → Prop) := ∀ n, D n → T n
abbrev SoundDeductions := @item_7_2_2

theorem item_7_2_5 {D T : ℕ → Prop} (sound : item_7_2_2 D T) (ded : REPred D) (truth : ¬REPred T) :
    ∃ n, T n ∧ ¬D n := by
  by_contra none
  exact truth (ded.of_eq fun n => ⟨sound n, fun ht => Classical.byContradiction
    (fun hn => none ⟨n, ht, hn⟩)⟩)
abbrev GeneralIncompleteness := @item_7_2_5

theorem item_7_3_3_b {E N : ℕ → Prop} (he : REPred E) (hu : ¬ComputablePred E)
    (hn : ∀ n, N n ↔ ¬E n) : ¬REPred N := fun h =>
  hu (ComputablePred.computable_iff_re_compl_re'.mpr ⟨he, h.of_eq hn⟩)
abbrev NegatedInstances := @item_7_3_3_b

theorem item_7_3_4 {S T : ℕ → Prop} (h : ¬REPred S) {tr : ℕ → ℕ} (hc : Computable tr)
    (ht : ∀ n, T (tr n) ↔ S n) : ¬REPred T := by
  intro he
  have pre : REPred (fun n => T (tr n)) := Partrec.comp he hc
  exact h (pre.of_eq ht)
abbrev TruthTranslation := @item_7_3_4

theorem item_7_3_3_cor {E T : ℕ → Prop} (he : REPred E) (hu : ¬ComputablePred E)
    {f : ℕ → ℕ} (hf : Computable f) (ht : ∀ n, T (f n) ↔ ¬E n) : ¬REPred T :=
  item_7_3_4 (item_7_3_3_b he hu (N := fun n => ¬E n) (fun _ => Iff.rfl)) hf ht
abbrev TruthNotEnumerable := @item_7_3_3_cor

theorem item_7_7_4_tarski {T P : ℕ → Prop} {q : ℕ} (diag : T q ↔ ¬P q) : ¬∀ n, P n ↔ T n := by
  intro agrees
  have hn : ¬P q := fun hp => diag.mp ((agrees q).mp hp) hp
  exact hn ((agrees q).mpr (diag.mpr hn))
abbrev TruthDiagonalContradiction := @item_7_7_4_tarski

theorem item_7_7_4_godel {T D : ℕ → Prop} (sound : item_7_2_2 D T) {q : ℕ} (diag : T q ↔ ¬D q) :
    T q ∧ ¬D q := by
  have hn : ¬D q := fun h => diag.mp (sound q h) h
  exact ⟨diag.mpr hn, hn⟩
abbrev ProvabilityDiagonal := @item_7_7_4_godel

def item_7_7_5 (E : ℕ → Set ℕ) (F : Set ℕ) := item_5_5_7_versal E ∧
  ∃ f : ℕ → Part ℕ, Partrec f ∧ ∀ k, E k ⊆ F → ∃ n ∈ f k, n ∈ F ∧ n ∉ E k
abbrev Productive := @item_7_7_5

theorem item_7_7_5_nonre {E : ℕ → Set ℕ} {F : Set ℕ} (hp : item_7_7_5 E F) : ¬REPred (fun n => n ∈ F) := by
  intro h
  obtain ⟨k, hk⟩ := hp.1.2 F h
  obtain ⟨f, _, hf⟩ := hp.2
  obtain ⟨n, _, hn, he⟩ := hf k (le_of_eq hk)
  exact he (hk.symm ▸ hn)
abbrev ProductiveNotEnumerable := @item_7_7_5_nonre

theorem item_7_8_4_a {D : ℕ → Prop} {fits : ℕ → ℕ → Prop} (hu : ¬ComputablePred D)
    (hc : ComputablePred (fun p : ℕ × ℕ => fits p.1 p.2))
    (hs : ∀ p, D p ↔ ∃ b, fits p b) (hm : ∀ p, Monotone (fits p))
    {r : ℕ → ℕ} (hr : Computable r) (m : ℕ) : ∃ p > m, D p ∧ ¬fits p (r p) := by
  have bounded : ∀ k : ℕ, ∃ b, ∀ p ≤ k, D p → fits p b := by
    intro k
    have one : ∀ p, ∃ b, D p → fits p b := by
      intro p
      by_cases h : D p
      · obtain ⟨b, hb⟩ := (hs p).mp h
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun hp => (h hp).elim⟩
    induction k with
    | zero =>
      obtain ⟨b, hb⟩ := one 0
      exact ⟨b, fun p hp => by obtain rfl := Nat.eq_zero_of_le_zero hp; exact hb⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := one (k+1)
      refine ⟨max a b, ?_⟩
      intro p hp hd
      by_cases he : p = k + 1
      · subst p
        exact hm _ (le_max_right _ _) (hb hd)
      · exact hm _ (le_max_left _ _) (ha p (by omega) hd)
  obtain ⟨b, hb⟩ := bounded m
  by_contra no
  obtain ⟨f, hf, ef⟩ := ComputablePred.computable_iff.mp hc
  have hg : Computable (fun p => max b (r p)) :=
    Primrec.nat_max.to_comp.comp (Computable.pair (Computable.const b) hr)
  apply hu
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun p => f (p, max b (r p)), hf.comp (Computable.pair Computable.id hg), ?_⟩
  funext p
  have he := congrFun ef (p, max b (r p))
  change fits p (max b (r p)) = (f (p, max b (r p)) = true) at he
  rw [← he]
  apply propext
  refine ⟨fun hd => ?_, fun h => (hs p).mpr ⟨_, h⟩⟩
  rcases le_or_gt p m with h | h
  · exact hm _ (le_max_left _ _) (hb p h hd)
  · exact hm _ (le_max_right _ _) (Classical.byContradiction fun hn => no ⟨p, h, hd, hn⟩)
abbrev UnboundedProofLengths := @item_7_8_4_a

end Manin.ACourseInLogicForMathematicians.Chapter07
