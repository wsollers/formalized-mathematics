import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.RationalInterval

/-!
# Proper filters for Boolean representation

Supporting development for Section 1.3, printed 13 (PDF 27). Maximality is
an explicit hypothesis here; existence of maximal extensions is not assumed
as an axiom or counted as the source representation theorem.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u} {P : PartialOrderData α} {O : LatticeOperations P}

structure ProperLatticeFilter (P : PartialOrderData α) (O : LatticeOperations P)
    (zero : α) (F : SetOf α) : Prop where
  inhabited : ∃ a, F a
  upward : ∀ a b, F a → P.le a b → F b
  meet_mem : ∀ a b, F a → F b → F (O.meet a b)
  excludes_zero : ¬ F zero

def maximalProperLatticeFilter (P : PartialOrderData α) (O : LatticeOperations P)
    (zero : α) (F : SetOf α) : Prop :=
  ProperLatticeFilter P O zero F ∧ ∀ G, ProperLatticeFilter P O zero G →
    (∀ a, F a → G a) → ∀ a, G a → F a

theorem principalProperFilter (zero p : α) (hz : bottomElement P zero) (hp : p ≠ zero) :
    ProperLatticeFilter P O zero (fun a => P.le p a) where
  inhabited := ⟨p, P.refl p⟩
  upward := fun _ _ ha hab => P.trans ha hab
  meet_mem := fun a b ha hb => O.le_meet a b p ha hb
  excludes_zero := fun h => hp (P.antisymm h (hz p))

def filterAdjoin (O : LatticeOperations P) (F : SetOf α) (a : α) : SetOf α :=
  fun x => ∃ f, F f ∧ P.le (O.meet f a) x

theorem filterAdjoinContains (F : SetOf α) (a x : α) (hx : F x) :
    filterAdjoin O F a x := ⟨x, hx, O.meet_le_left x a⟩

theorem filterAdjoinContainsPoint (zero : α) (F : SetOf α)
    (hF : ProperLatticeFilter P O zero F) (a : α) : filterAdjoin O F a a := by
  obtain ⟨f, hf⟩ := hF.inhabited
  exact ⟨f, hf, O.meet_le_right f a⟩

theorem filterAdjoinProper (zero : α) (hz : bottomElement P zero) (F : SetOf α)
    (hF : ProperLatticeFilter P O zero F) (a : α)
    (havoid : ∀ f, F f → O.meet f a ≠ zero) :
    ProperLatticeFilter P O zero (filterAdjoin O F a) where
  inhabited := ⟨a, filterAdjoinContainsPoint zero F hF a⟩
  upward := by
    rintro x y ⟨f, hf, hfx⟩ hxy
    exact ⟨f, hf, P.trans hfx hxy⟩
  meet_mem := by
    rintro x y ⟨f, hf, hfx⟩ ⟨g, hg, hgy⟩
    refine ⟨O.meet f g, hF.meet_mem f g hf hg, O.le_meet x y _ ?_ ?_⟩
    · apply P.trans (b := O.meet f a) _ hfx
      exact O.le_meet f a _
        (P.trans (O.meet_le_left _ _) (O.meet_le_left f g)) (O.meet_le_right _ _)
    · apply P.trans (b := O.meet g a) _ hgy
      exact O.le_meet g a _
        (P.trans (O.meet_le_left _ _) (O.meet_le_right f g)) (O.meet_le_right _ _)
  excludes_zero := by
    rintro ⟨f, hf, hzero⟩
    exact havoid f hf (P.antisymm hzero (hz _))

theorem maximalFilterObstruction (zero : α) (hz : bottomElement P zero)
    (F : SetOf α) (hF : maximalProperLatticeFilter P O zero F) (a : α) (ha : ¬ F a) :
    ∃ f, F f ∧ O.meet f a = zero := by
  classical
  apply Classical.byContradiction
  intro h
  have hproper := filterAdjoinProper zero hz F hF.1 a
    (fun f hf he => h ⟨f, hf, he⟩)
  exact ha (hF.2 _ hproper (fun x hx => filterAdjoinContains F a x hx) a
    (filterAdjoinContainsPoint zero F hF.1 a))

theorem maximalFilterComplement (zero one : α) (hz : bottomElement P zero)
    (ho : topElement P one) (hd : distributiveLattice O) (F : SetOf α)
    (hF : maximalProperLatticeFilter P O zero F) (a c : α)
    (hc : complementOfElement O zero one a c) : F c ↔ ¬ F a := by
  constructor
  · intro hfc hfa
    exact hF.1.excludes_zero (hc.1 ▸ hF.1.meet_mem a c hfa hfc)
  · intro hna
    obtain ⟨f, hf, hfa⟩ := maximalFilterObstruction zero hz F hF a hna
    have he : f = O.meet f c := calc
      f = O.meet f one := (meetEqLeft O (ho f)).symm
      _ = O.meet f (O.join a c) := by rw [hc.2]
      _ = O.join (O.meet f a) (O.meet f c) := hd.1 f a c
      _ = O.meet f c := by rw [hfa]; exact joinEqRight O (hz _)
    exact hF.1.upward f c hf (he.symm ▸ O.meet_le_right f c)

theorem maximalFilterJoin (zero one : α) (hz : bottomElement P zero)
    (ho : topElement P one) (hd : distributiveLattice O)
    (hcomp : ∀ a, ∃ c, complementOfElement O zero one a c)
    (F : SetOf α) (hF : maximalProperLatticeFilter P O zero F) (a b : α) :
    F (O.join a b) ↔ F a ∨ F b := by
  classical
  constructor
  · intro hj
    by_cases ha : F a
    · exact Or.inl ha
    obtain ⟨c, hc⟩ := hcomp a
    have hfc := (maximalFilterComplement zero one hz ho hd F hF a c hc).mpr ha
    have hm := hF.1.meet_mem c (O.join a b) hfc hj
    have he : O.meet c (O.join a b) = O.meet c b := by
      rw [hd.1, meetComm O c a, hc.1]
      exact joinEqRight O (hz _)
    rw [he] at hm
    exact Or.inr (hF.1.upward _ b hm (O.meet_le_right c b))
  · intro h
    exact h.elim (fun ha => hF.1.upward a _ ha (O.le_join_left a b))
      (fun hb => hF.1.upward b _ hb (O.le_join_right a b))

theorem properFilterMeet (zero : α) (F : SetOf α)
    (hF : ProperLatticeFilter P O zero F) (a b : α) :
    F (O.meet a b) ↔ F a ∧ F b :=
  ⟨fun h => ⟨hF.upward _ a h (O.meet_le_left a b),
    hF.upward _ b h (O.meet_le_right a b)⟩, fun h => hF.meet_mem a b h.1 h.2⟩

theorem properFilterTop (zero one : α) (ho : topElement P one)
    (F : SetOf α) (hF : ProperLatticeFilter P O zero F) : F one := by
  obtain ⟨a, ha⟩ := hF.inhabited
  exact hF.upward a one ha (ho a)

/-- The union argument needed for maximal extensions; nonempty chains are explicit. -/
theorem properFilterChainUnion (zero : α) (C : SetOf (SetOf α))
    (hne : ∃ F, C F) (hproper : ∀ F, C F → ProperLatticeFilter P O zero F)
    (hchain : ∀ F G, C F → C G →
      (∀ a, F a → G a) ∨ (∀ a, G a → F a)) :
    ProperLatticeFilter P O zero (fun a => ∃ F, C F ∧ F a) where
  inhabited := by
    obtain ⟨F, hF⟩ := hne
    obtain ⟨a, ha⟩ := (hproper F hF).inhabited
    exact ⟨a, F, hF, ha⟩
  upward := by
    rintro a b ⟨F, hF, ha⟩ hab
    exact ⟨F, hF, (hproper F hF).upward a b ha hab⟩
  meet_mem := by
    rintro a b ⟨F, hF, ha⟩ ⟨G, hG, hb⟩
    rcases hchain F G hF hG with hFG | hGF
    · exact ⟨G, hG, (hproper G hG).meet_mem a b (hFG a ha) hb⟩
    · exact ⟨F, hF, (hproper F hF).meet_mem a b ha (hGF b hb)⟩
  excludes_zero := by
    rintro ⟨F, hF, hz⟩
    exact (hproper F hF).excludes_zero hz

/-- A nonzero principal filter separating a from b, with separation preserved by
any proper extension. This does not assert the existence of a maximal extension. -/
theorem booleanSeparationSeed (zero one : α) (hz : bottomElement P zero)
    (ho : topElement P one) (hd : distributiveLattice O) (a b c : α)
    (hc : complementOfElement O zero one b c) (hab : ¬ P.le a b) :
    ProperLatticeFilter P O zero (fun x => P.le (O.meet a c) x) ∧
    ∀ F, ProperLatticeFilter P O zero F →
      (∀ x, P.le (O.meet a c) x → F x) → F a ∧ ¬ F b := by
  refine ⟨principalProperFilter zero (O.meet a c) hz
    (nonzeroComplementMeet P O hd zero one a b c hz ho hc hab), ?_⟩
  intro F hF hext
  have hfc : F c := hext c (O.meet_le_right a c)
  refine ⟨hext a (O.meet_le_left a c), ?_⟩
  intro hfb
  exact hF.excludes_zero (hc.1 ▸ hF.meet_mem b c hfb hfc)

def BooleanFilterSpace (P : PartialOrderData α) (O : LatticeOperations P) (zero : α) :=
  {F : SetOf α // maximalProperLatticeFilter P O zero F}

def booleanFilterRepresentation (zero : α) (a : α) : SetOf (BooleanFilterSpace P O zero) :=
  fun F => F.val a

/-- All finite Boolean operations are represented as set operations. Injectivity
still needs the existence of maximal extensions of the separation seeds. -/
theorem booleanFilterRepresentationLaws (zero one : α) (hz : bottomElement P zero)
    (ho : topElement P one) (hd : distributiveLattice O)
    (hcomp : ∀ a, ∃ c, complementOfElement O zero one a c) :
    booleanFilterRepresentation (O := O) zero zero = (fun _ => False) ∧
    booleanFilterRepresentation (O := O) zero one = (fun _ => True) ∧
    (∀ a b, booleanFilterRepresentation (O := O) zero (O.meet a b) =
      (fun F => F.val a ∧ F.val b)) ∧
    (∀ a b, booleanFilterRepresentation (O := O) zero (O.join a b) =
      (fun F => F.val a ∨ F.val b)) ∧
    (∀ a c, complementOfElement O zero one a c →
      booleanFilterRepresentation (O := O) zero c = (fun F => ¬ F.val a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext F
    exact propext ⟨F.property.1.excludes_zero, False.elim⟩
  · funext F
    exact propext ⟨fun _ => trivial, fun _ => properFilterTop zero one ho F.val F.property.1⟩
  · intro a b
    funext F
    exact propext (properFilterMeet zero F.val F.property.1 a b)
  · intro a b
    funext F
    exact propext (maximalFilterJoin zero one hz ho hd hcomp F.val F.property a b)
  · intro a c hc
    funext F
    exact propext (maximalFilterComplement zero one hz ho hd F.val F.property a c hc)

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
