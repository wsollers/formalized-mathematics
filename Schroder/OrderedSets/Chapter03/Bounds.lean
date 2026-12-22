import Mathlib.Order.Preorder.Finite
import Schroder.OrderedSets.Chapter02.Chains
import Mathlib.Order.CompleteLattice.Basic

namespace Schroder.OrderedSets.Chapter03

open Set Chapter01
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem proposition_3_2 (e : P ≃o Q) {m : P} (h : IsMax m) : IsMax (e m) := by
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  exact e.monotone (h (e.le_iff_le.mp hy))
abbrev MaximalImage := @proposition_3_2

def definition_3_4 (A : Set P) : Prop := ∃ m, IsMax m ∧ A = Iic m
abbrev MaximalPrincipalIdeal := @definition_3_4

noncomputable def definition_3_8 (P : Type*) [PartialOrder P] := Nat.card {x : P // IsMax x}
noncomputable abbrev MaximalPointCount := @definition_3_8

abbrev definition_3_18_1 (A : Set P) (u : P) := IsLUB A u
abbrev Supremum := @definition_3_18_1

abbrev definition_3_18_2 (A : Set P) (l : P) := IsGLB A l
abbrev Infimum := @definition_3_18_2

theorem proposition_3_19 {A : Set P} {u v : P} (h : IsLUB A u) (k : IsLUB A v) : u = v := h.unique k
abbrev UniqueSupremum := @proposition_3_19

theorem proposition_3_20 {A B : Set P} {a b u : P} (ha : IsLUB A a) (hb : IsLUB B b)
    (hu : IsLUB {a, b} u) : IsLUB (A ∪ B) u := by
  constructor
  · rintro x (hx | hx)
    · exact (ha.1 hx).trans (hu.1 (by simp))
    · exact (hb.1 hx).trans (hu.1 (by simp))
  · intro v hv
    apply hu.2
    intro x hx
    rcases show x = a ∨ x = b from hx with rfl | rfl
    · exact ha.2 (fun _ h => hv (Or.inl h))
    · exact hb.2 (fun _ h => hv (Or.inr h))
abbrev JoinOfSuprema := @proposition_3_20

abbrev definition_3_22 (A : Set P) := (upperBounds A, lowerBounds A)
abbrev CommonBounds := @definition_3_22

theorem lemma_3_23_1 {A : Set P} {x : P} : IsLUB A x ↔ IsGLB (upperBounds A) x := by
  constructor
  · exact fun h => ⟨h.2, fun _ h' => h' h.1⟩
  · exact fun h => ⟨fun _ ha => h.2 (fun _ hu => hu ha), h.1⟩
abbrev SupremumAsInfimum := @lemma_3_23_1

theorem lemma_3_23_2 {A : Set P} {x : P} (h : IsGLB A x) : lowerBounds A = Iic x := by
  ext y
  exact ⟨fun hy => h.2 hy, fun hy _ ha => le_trans hy (h.1 ha)⟩
abbrev LowerBoundsOfInfimum := @lemma_3_23_2

theorem lemma_3_23_3 {A : Set P} {x : P} (h : IsLUB A x) : lowerBounds (upperBounds A) = Iic x :=
  lemma_3_23_2 (lemma_3_23_1.mp h)
abbrev CutOfSupremum := @lemma_3_23_3

theorem proposition_3_24 : Function.Injective (Iic : P → Set P) ∧ ∀ a b : P, Iic a ⊆ Iic b ↔ a ≤ b := by
  have h : ∀ a b : P, Iic a ⊆ Iic b ↔ a ≤ b := fun _ _ => Iic_subset_Iic
  exact ⟨exercise_1_24 Iic (fun a b => (h a b).symm), h⟩
abbrev PrincipalIdealEmbedding := @proposition_3_24

theorem proposition_3_25 {A : Set P} {x : P} (h : IsGLB A x) : (⋂ a ∈ A, Iic a) = Iic x := by
  rw [← lemma_3_23_2 h]
  ext y
  simp only [mem_iInter, mem_Iic]
  exact ⟨fun hy _ ha => hy _ ha, fun hy _ ha => hy ha⟩
abbrev IntersectPrincipalIdeals := @proposition_3_25

def definition_3_26 (P : Type*) [PartialOrder P] : Prop :=
  ∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → (∃ u, IsLUB C u) ∧ ∃ l, IsGLB C l
abbrev ChainComplete := @definition_3_26

theorem example_3_27_1 (X : Type*) : definition_3_26 (Set X) :=
  fun C _ _ => ⟨⟨sSup C, isLUB_sSup C⟩, ⟨sInf C, isGLB_sInf C⟩⟩
abbrev PowersetChainComplete := example_3_27_1

theorem proposition_3_28 (h : definition_3_26 P) (p : P) :
    (∃ m : P, p ≤ m ∧ IsMax m) ∧ ∃ n : P, n ≤ p ∧ IsMin n := by
  constructor
  · apply zorn_le_nonempty_Ici₀ p _ p le_rfl
    intro C _ hc y hy
    obtain ⟨u, hu⟩ := (h C hc ⟨y, hy⟩).1
    exact ⟨u, fun _ hz => hu.1 hz⟩
  · apply zorn_le_nonempty_Ici₀ (OrderDual.toDual p) _ (OrderDual.toDual p) le_rfl
    intro C _ hc y hy
    have hd : IsChain (· ≤ ·) (C : Set P) := fun _ hx _ hz ne => (hc hx hz ne).symm
    obtain ⟨l, hl⟩ := (h C hd ⟨y, hy⟩).2
    exact ⟨l, fun _ hz => hl.1 hz⟩
abbrev ExtremalPointsAround := @proposition_3_28

-- Keep only postfixed points below every candidate fixed point.
theorem theorem_3_32 (h : definition_3_26 P) (f : P → P) (hf : Monotone f)
    (p : P) (hp : p ≤ f p) : ∃ m, IsLeast {x | p ≤ x ∧ f x = x} m := by
  let S := {x : P | p ≤ x ∧ x ≤ f x ∧ ∀ a, p ≤ a → f a = a → x ≤ a}
  have hs : p ∈ S := ⟨le_rfl, hp, fun _ ha _ => ha⟩
  have step : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ u ∈ S, ∀ z ∈ C, z ≤ u := by
    intro C sub hc y hy
    obtain ⟨u, hu⟩ := (h C hc ⟨y, hy⟩).1
    refine ⟨u, ⟨(sub hy).1.trans (hu.1 hy), hu.2 ?_, ?_⟩, fun _ hz => hu.1 hz⟩
    · exact fun _ hz => (sub hz).2.1.trans (hf (hu.1 hz))
    · exact fun a ha ea => hu.2 (fun _ hz => (sub hz).2.2 a ha ea)
  obtain ⟨m, pm, hm, maxm⟩ := zorn_le_nonempty₀ S step p hs
  have mem : f m ∈ S := by
    refine ⟨pm.trans hm.2.1, hf hm.2.1, fun a ha ea => ?_⟩
    exact (hf (hm.2.2 a ha ea)).trans ea.le
  exact ⟨m, ⟨pm, le_antisymm (maxm mem hm.2.1) hm.2.1⟩, fun a ha => hm.2.2 a ha.1 ha.2⟩
abbrev AbianBrown := @theorem_3_32

theorem corollary_3_33 (h : definition_3_26 P) (p : P) (hp : IsBot p) : definition_1_18 P := by
  intro f hf
  obtain ⟨m, hm⟩ := theorem_3_32 h f hf p (hp (f p))
  exact ⟨m, hm.1.2⟩
abbrev LeastPointGivesFixedPoint := @corollary_3_33

theorem lemma_3_15 [Finite P]
    (h : ∀ x y z : P, x ≤ z → y ≤ z → ∃ w, w ≤ x ∧ w ≤ y) (a : P) :
    ∃ m, IsLeast {y | Relation.ReflTransGen p019_l20 a y} m := by
  let C := {y | Relation.ReflTransGen p019_l20 a y}
  obtain ⟨m, hm, hmin⟩ := C.toFinite.exists_minimal ⟨a, .refl⟩
  have step (x y : P) (mx : m ≤ x) (yx : y ≤ x) : m ≤ y := by
    obtain ⟨w, wm, wy⟩ := h m y x mx yx
    have hw : w ∈ C := Relation.ReflTransGen.tail hm (Or.inr wm)
    exact (hmin hw wm).trans wy
  have ma : m ≤ a := by
    have aux : ∀ z ∈ C, m ≤ z → m ≤ a := by
      intro z hz
      change Relation.ReflTransGen p019_l20 a z at hz
      induction hz with
      | refl => exact id
      | tail _ e ih =>
        intro hy
        exact ih (Or.elim e (step _ _ hy) (fun yx => hy.trans yx))
    exact aux m hm le_rfl
  refine ⟨m, hm, ?_⟩
  intro z hz
  change Relation.ReflTransGen p019_l20 a z at hz
  induction hz with
  | refl => exact ma
  | tail _ e ih => exact Or.elim e (fun xy => ih.trans xy) (step _ _ ih)
abbrev CommonBoundsGiveComponentMinimum := @lemma_3_15

theorem proposition_3_34_invariance {G H : P → P} (hg : Monotone G) (hle : G ≤ H)
    {v w : P} (hv : v ≤ G v) (hw : H w = w) : MapsTo G (Icc v w) (Icc v w) :=
  fun _ hx => ⟨hv.trans (hg hx.1), (hg hx.2).trans ((hle w).trans hw.le)⟩
abbrev InvariantOrderInterval := @proposition_3_34_invariance

theorem exercise_3_1 [Finite P] {m : P} (h : ∀ y : P, IsMax y → y = m) : IsTop m := by
  intro x
  obtain ⟨y, xy, _, maximal⟩ := (univ : Set P).toFinite.exists_le_maximal (mem_univ x)
  exact xy.trans (h y (fun z yz => maximal (mem_univ z) yz)).le
abbrev SoleMaximalIsGreatest := @exercise_3_1

theorem exercise_3_18 {A B : Set P} (h : A ⊆ B) :
    upperBounds B ⊆ upperBounds A ∧ lowerBounds B ⊆ lowerBounds A :=
  ⟨upperBounds_mono_set h, lowerBounds_mono_set h⟩
abbrev BoundsReverseInclusion := @exercise_3_18

theorem exercise_3_19 (A : Set P) : upperBounds (lowerBounds (upperBounds A)) = upperBounds A := by
  ext x
  exact ⟨fun hx _ ha => hx (fun _ hu => hu ha), fun hx _ hl => hl hx⟩
abbrev TripleBoundReduction := @exercise_3_19

theorem exercise_3_22 {a b c : P} (h : IsLUB {a, b} c) :
    IsGLB {OrderDual.toDual a, OrderDual.toDual b} (OrderDual.toDual c) := h
abbrev DualOfJoin := @exercise_3_22

theorem exercise_3_26 : Monotone (fun x : ℝ => x + 1) ∧
    (∀ x : ℝ, x + 1 ≠ x) ∧ ¬definition_3_26 ℝ := by
  have strict (x : ℝ) : x < x + 1 := lt_add_of_pos_right _ zero_lt_one
  refine ⟨fun _ _ e => add_le_add e le_rfl, fun x => (strict x).ne.symm, ?_⟩
  intro h
  obtain ⟨u, hu⟩ := (h univ (fun x _ y _ _ => le_total x y) ⟨0, mem_univ _⟩).1
  exact (strict u).not_ge (hu.1 (mem_univ _))
abbrev TranslationFailsChainCompleteness := exercise_3_26

theorem exercise_3_27 {p q u v : P} {f : P → P} (pq : p ≤ q)
    (hu : IsLeast {x | p ≤ x ∧ f x = x} u) (hv : IsLeast {x | q ≤ x ∧ f x = x} v) : u ≤ v :=
  hu.2 ⟨pq.trans hv.1.1, hv.1.2⟩
abbrev LeastFixedPointMonotonicity := @exercise_3_27

noncomputable def definition_3_5 (P C : Type*) [PartialOrder P] [Finite P] [PartialOrder C] :=
  (Nat.card {x : P // Nonempty (Iic x ≃o C)},
   Nat.card {x : P // IsMax x ∧ Nonempty (Iic x ≃o C)})
noncomputable abbrev IdealDeckMultiplicities := @definition_3_5

universe u

def definition_3_10 (P C : Type u) [PartialOrder P] [Finite P] [PartialOrder C] : Prop :=
  0 < definition_1_33 P C ∧ ∀ (Q : Type u) [PartialOrder Q] [Finite Q],
    SameDeck P Q → ∃ m : Q, IsMax m ∧ Nonempty ({y : Q // y ≠ m} ≃o C)
abbrev MaximalCard := @definition_3_10

noncomputable def definition_3_12 (P C : Type*) [PartialOrder P] [Finite P] [PartialOrder C] :=
  Nat.card {x : P // IsMax x ∧ Nonempty ({y : P // y ≠ x} ≃o C)}
noncomputable abbrev MaximalDeck := @definition_3_12

theorem example_3_27_2 [Finite P] : definition_3_26 P := by
  intro C hc ne
  obtain ⟨u, hu, hm⟩ := C.toFinite.exists_maximal ne
  obtain ⟨l, hl, hn⟩ := C.toFinite.exists_minimal ne
  refine ⟨⟨u, ?_, fun _ h => h hu⟩, ⟨l, ?_, fun _ h => h hl⟩⟩
  · intro x hx
    exact (hc.total hx hu).elim id (hm hx)
  · intro x hx
    exact (hc.total hl hx).elim id (hn hx)
abbrev FiniteOrdersAreChainComplete := @example_3_27_2

end Schroder.OrderedSets.Chapter03
