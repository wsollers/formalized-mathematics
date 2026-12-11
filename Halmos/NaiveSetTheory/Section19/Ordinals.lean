import Halmos.NaiveSetTheory.Section18.Matched

/-! Finite successor histories and the substitution principle for ZFSet. -/
namespace Halmos.NaiveSetTheory.Section19
universe u

def OmegaIterate (n : ℕ) : ZFSet.{u} :=
  Nat.rec ZFSet.omega (fun _ x => Section11.Successor x) n

def definition_P082L014 (n : ℕ) (f : Fin n → ZFSet.{u}) : Prop :=
  (∀ h : 0 < n, f ⟨0,h⟩ = ZFSet.omega) ∧
  ∀ i j : Fin n, j.val = i.val + 1 → f j = Section11.Successor (f i)
abbrev FiniteOmegaSuccessorFunction := @definition_P082L014

theorem prose_candidate_P082L017 (n : ℕ) :
    ∃! f : Fin n → ZFSet.{u}, FiniteOmegaSuccessorFunction n f := by
  refine ⟨fun i => OmegaIterate i.val, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro i j hij
    simp only [hij,OmegaIterate]
  · intro f hf
    funext i
    have h : ∀ k (hk : k < n), f ⟨k,hk⟩ = OmegaIterate k := by
      intro k
      induction k with
      | zero => exact hf.1
      | succ k ih =>
        intro hk
        rw [hf.2 ⟨k,Nat.lt_of_succ_lt hk⟩ ⟨k+1,hk⟩ rfl, ih]
        rfl
    exact h i.val i.isLt
abbrev FiniteOmegaSuccessorFunctionExistsUnique := @prose_candidate_P082L017

def prose_candidate_P082L019 (n : ℕ) (x : ZFSet.{u}) : Prop :=
  ∃ i : Fin n, OmegaIterate i.val = x
abbrev FiniteOmegaSuccessorRangeFormula := @prose_candidate_P082L019

theorem prose_candidate_P082L023 (n : ℕ) :
    ∃ B : ZFSet.{u}, ∀ x, x ∈ B ↔ FiniteOmegaSuccessorRangeFormula n x :=
  ⟨ZFSet.range (fun i : Fin n => OmegaIterate i.val), fun _ => ZFSet.mem_range⟩
abbrev FiniteOmegaSuccessorFiberExists := @prose_candidate_P082L023

theorem axiom_P083L014 (A : ZFSet.{u}) (S : ZFSet.{u} → ZFSet.{u} → Prop)
    (h : ∀ a ∈ A, ∃ B : ZFSet.{u}, ∀ b, b ∈ B ↔ S a b) :
    ∃ f : ZFSet.{u} → ZFSet.{u},
      (∀ a ∈ A, ∀ b, b ∈ f a ↔ S a b) ∧
      (∃ R : ZFSet.{u}, ∀ b, b ∈ R ↔ ∃ a ∈ A, f a = b) ∧
      (∃ F : ZFSet.{u}, ∀ p, p ∈ F ↔ ∃ a ∈ A, ZFSet.pair a (f a) = p) := by
  classical
  let f : ZFSet.{u} → ZFSet.{u} := fun a => if ha : a ∈ A then (h a ha).choose else ∅
  letI : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
  refine ⟨f, ?_, ⟨ZFSet.image f A, fun _ => ZFSet.mem_image⟩,
    ⟨ZFSet.map f A, fun _ => ZFSet.mem_map⟩⟩
  intro a ha b
  dsimp [f]
  rw [dif_pos ha]
  exact (h a ha).choose_spec b
abbrev Substitution := @axiom_P083L014

theorem prose_candidate_P083L020 (A : ZFSet.{u}) (S : ZFSet.{u} → ZFSet.{u} → Prop)
    (f g : ZFSet.{u} → ZFSet.{u})
    (hf : ∀ a ∈ A, ∀ b, b ∈ f a ↔ S a b)
    (hg : ∀ a ∈ A, ∀ b, b ∈ g a ↔ S a b) : Set.EqOn f g A := by
  intro a ha
  apply ZFSet.ext
  intro b
  exact (hf a ha b).trans (hg a ha b).symm
abbrev SubstitutionFunctionUnique := @prose_candidate_P083L020




theorem MembershipSegment (A x : ZFSet.{u}) (h : x ⊆ A) :
    ZFSet.sep (fun y => y ∈ x) A = x := by
  ext y
  exact ⟨fun hy => (ZFSet.mem_sep.mp hy).2, fun hy => ZFSet.mem_sep.mpr ⟨h hy,hy⟩⟩

theorem theorem_P083L026 (n : ℕ) :
    (∀ m : ℕ, m < n → ZFSet.sep (fun x => x ∈ Section11.FiniteNumeralNotation m)
      (Section11.FiniteNumeralNotation n : ZFSet.{u}) = Section11.FiniteNumeralNotation m) ∧
    ZFSet.sep (fun x => x ∈ Section11.FiniteNumeralNotation n)
      (ZFSet.omega : ZFSet.{u}) = Section11.FiniteNumeralNotation n := by
  refine ⟨fun m hm => MembershipSegment _ _ ?_, MembershipSegment _ _ ?_⟩
  · exact Ordinal.toZFSet_subset_toZFSet_iff.mpr (by exact_mod_cast hm.le)
  · exact Section12.OmegaIsTransitive _ ((Section11.OmegaMembershipBridge _).mpr ⟨n,rfl⟩)
abbrev NaturalInitialSegmentIsItself := @theorem_P083L026

abbrev prose_candidate_P083L030 (A : ZFSet.{u}) := A.IsOrdinal
abbrev OrdinalNumber := @prose_candidate_P083L030

def OrdinalPresentation (A : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  IsWellOrder {x : ZFSet.{u} // x ∈ A} (fun x y => r x.val y.val) ∧
    ∀ x ∈ A, ZFSet.sep (fun y => r y x) A = x

theorem OrdinalNumberBridge (A : ZFSet.{u}) :
    OrdinalNumber A ↔ ∃ r, OrdinalPresentation A r := by
  constructor
  · intro h
    exact ⟨(· ∈ ·),h.isWellOrder,fun x hx => MembershipSegment A x (h.subset_of_mem hx)⟩
  · rintro ⟨r,hr,hs⟩
    have he (x y : {x : ZFSet.{u} // x ∈ A}) : r x.val y.val ↔ x.val ∈ y.val := by
      constructor
      · intro h
        rw [← hs y y.property]
        exact ZFSet.mem_sep.mpr ⟨x.property,h⟩
      · intro h
        rw [← hs y y.property,ZFSet.mem_sep] at h
        exact h.2
    have hrel : (fun x y : {x : ZFSet.{u} // x ∈ A} => r x.val y.val) =
        Subrel (· ∈ ·) (· ∈ A) := by
      funext x y
      exact propext (he x y)
    apply ZFSet.isOrdinal_iff_isWellOrder.mpr
    refine ⟨?_,hrel ▸ hr⟩
    intro x hx y hy
    rw [← hs x hx,ZFSet.mem_sep] at hy
    exact hy.1

theorem theorem_P083L026O02 (n : ℕ) : OrdinalNumber (Section11.FiniteNumeralNotation n : ZFSet.{u}) :=
  ZFSet.isOrdinal_toZFSet n
abbrev EveryNaturalIsOrdinal := @theorem_P083L026O02

theorem OmegaOrdinalBridge : Ordinal.toZFSet (Ordinal.omega0 : Ordinal.{u}) = ZFSet.omega := by
  ext x
  rw [Ordinal.mem_toZFSet_iff,Section11.OmegaMembershipBridge]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨n,hx.symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,Ordinal.natCast_lt_omega0 n,rfl⟩

theorem prose_candidate_P083L033 : OrdinalNumber (ZFSet.omega : ZFSet.{u}) :=
  OmegaOrdinalBridge ▸ ZFSet.isOrdinal_toZFSet Ordinal.omega0
abbrev OmegaIsOrdinal := @prose_candidate_P083L033

theorem theorem_P083L035 : OrdinalNumber (Section11.Successor ZFSet.omega : ZFSet.{u}) :=
  ZFSet.isOrdinal_succ OmegaIsOrdinal
abbrev OmegaSuccessorIsOrdinal := @theorem_P083L035

theorem prose_candidate_P083L040 (A : ZFSet.{u}) (h : OrdinalNumber A) :
    OrdinalNumber (Section11.Successor A) ∧ A ∉ A :=
  ⟨ZFSet.isOrdinal_succ h,ZFSet.mem_irrefl A⟩
abbrev OrdinalSuccessorIsOrdinal := @prose_candidate_P083L040

theorem theorem_P084L009 : ∃! f : ℕ → ZFSet.{u},
    f 0 = ZFSet.omega ∧ ∀ n, f (n+1) = Section11.Successor (f n) := by
  refine ⟨OmegaIterate,⟨rfl,fun _ => rfl⟩,?_⟩
  intro f hf
  funext n
  induction n with
  | zero => exact hf.1
  | succ n ih => rw [hf.2,ih]; rfl
abbrev OmegaSuccessorSequence := @theorem_P084L009

theorem theorem_P084L010 : ∃ T : ZFSet.{u}, ∀ x,
    (x ∈ T ↔ ∃ n : ℕ, OmegaIterate n = x) ∧
    (x ∈ T ↔ ∃ n : ℕ, FiniteOmegaSuccessorRangeFormula n x) := by
  refine ⟨ZFSet.range OmegaIterate,fun x => ⟨ZFSet.mem_range,?_⟩⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,⟨⟨n,Nat.lt_succ_self n⟩,h⟩⟩
  · rintro ⟨n,i,h⟩
    exact ⟨i.val,h⟩
abbrev IteratedOmegaSuccessorsFormSet := @theorem_P084L010

noncomputable def prose_candidate_P084L014 : ZFSet.{u} :=
  ZFSet.omega ∪ ZFSet.range OmegaIterate
noncomputable abbrev OmegaTwice := @prose_candidate_P084L014

abbrev notation_P084L014O02 := @OmegaIterate
abbrev OmegaPlusNaturalNotation := @notation_P084L014O02


end Halmos.NaiveSetTheory.Section19
