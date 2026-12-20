import Lebl.BasicAnalysis1.Chapter01.Repeating
import Lebl.BasicAnalysis1.Chapter01.Intervals
import Lebl.BasicAnalysis1.Chapter00.PowerSets

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set Cardinal Function
open scoped Classical

abbrev ClosedUnit := Icc (0 : ℝ) 1
abbrev RightUnit := Ioc (0 : ℝ) 1

def alter (a : Fin 10) : Fin 10 := if a = 1 then 2 else 1
def diagonal (x : ℕ → RightUnit) : Decimal := fun i => alter (strictDigits (x i) 10 i)

theorem p046_l38 (x : ℕ → RightUnit) :
    Real.ofDigits (diagonal x) ∈ RightUnit ∧ Real.ofDigits (diagonal x) ∉ range (fun n => (x n).val) := by
  have hr : regular (diagonal x) := by
    intro n
    by_contra! h
    have he := (p046_l21 _ n).1.mp (le_antisymm h (res_mem _ _).1) n le_rfl
    unfold diagonal alter at he
    split_ifs at he <;> revert he <;> decide
  refine ⟨⟨by simpa [res_zero] using hr 0, Real.ofDigits_le_one _⟩, ?_⟩
  rintro ⟨n,he⟩
  have hs := strict_spec (by decide : 1 < 10) (x n).property
  have hh := congrFun (digit_ext (hs.1.trans he) (.inl ⟨hs.2, hr⟩)) n
  unfold diagonal alter at hh
  split_ifs at hh with h
  · rw [h] at hh; exact (by decide : (1 : Fin 10) ≠ 2) hh
  · exact h hh
abbrev MissingDiagonalReal := p046_l38

theorem theorem_1_5_2 : Uncountable RightUnit := by
  letI : Nonempty RightUnit := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  apply uncountable_iff_forall_not_surjective.mpr
  intro x hx
  obtain ⟨hy,hm⟩ := p046_l38 x
  obtain ⟨n,he⟩ := hx ⟨_,hy⟩
  exact hm ⟨n, congrArg Subtype.val he⟩
abbrev CantorDiagonalUncountability := theorem_1_5_2

theorem p047_l59 : ([1,9,1,5,4] : List (Fin 10)).map alter = [2,1,2,1,1] := by decide
abbrev FiveDiagonalDigits := p047_l59

variable {b : ℕ}

def weave (a c : ℕ → Fin b) (i : ℕ) := if i%2 = 0 then a (i/2) else c (i/2)
def evens (a : ℕ → Fin b) := fun i => a (2*i)
def odds (a : ℕ → Fin b) := fun i => a (2*i+1)

@[simp] theorem weave_even (a c : ℕ → Fin b) (i : ℕ) : weave a c (2*i) = a i := by
  simp [weave]

@[simp] theorem weave_odd (a c : ℕ → Fin b) (i : ℕ) : weave a c (2*i+1) = c i := by
  rw [weave, if_neg (by omega), show (2*i+1)/2 = i by omega]

theorem unweave (d : ℕ → Fin b) : weave (evens d) (odds d) = d := by
  funext i
  unfold weave evens odds
  split <;> congr 1 <;> omega

private theorem regular_weave (a c : ℕ → Fin b) (hc : regular c) : regular (weave a c) := by
  intro n
  by_contra! h
  let d := weave a c
  have zero (k : ℕ) (hk : n ≤ k) : residual d k = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact le_antisymm h (res_mem _ _).1
    | succ k _ ih =>
      have ht := res_step d k
      rw [ih, mul_zero] at ht
      linarith [(res_mem d (k+1)).1, Nat.cast_nonneg (α := ℝ) (d k).val]
  have hz (i : ℕ) : (c (i+n)).val = 0 := by
    let k := 2*(i+n)+1
    have ht := res_step d k
    rw [zero k (by unfold k; omega), zero (k+1) (by unfold k; omega), mul_zero, add_zero] at ht
    unfold d k at ht
    rw [weave_odd] at ht
    exact_mod_cast ht.symm
  have he : residual c n = 0 := by
    simp [residual, Real.ofDigits, Real.ofDigitsTerm, hz]
  exact (hc n).ne' he

def binary (A : Set ℕ) : ℕ → Fin 2 := fun i => if i ∈ A then 1 else 0

theorem p048_l42 :
    ({0} : Set ℕ) ≠ {i | i ≠ 0} ∧
    Real.ofDigits (binary {0}) = Real.ofDigits (binary {i | i ≠ 0}) := by
  constructor
  · intro h
    have h' : (0:ℕ) ∈ {i : ℕ | i ≠ 0} := h ▸ mem_singleton 0
    exact h' rfl
  · have h₀ : residual (binary {0}) 1 = 0 := by
      simp [residual, Real.ofDigits, Real.ofDigitsTerm, binary]
    have h₁ : residual (binary {i | i ≠ 0}) 1 = 1 := by
      have e : (fun i => binary {j | j ≠ 0} (i+1)) = fun _ => Fin.last 1 := by
        funext i; simp [binary]
      rw [residual, e, Real.ofDigits_const_last_eq_one]
    rw [splitDigits _ 1, splitDigits (binary {i | i ≠ 0}) 1, h₀, h₁]
    norm_num [p044_l27, Real.ofDigitsTerm, binary]
abbrev AmbiguousBinaryIndicator := p048_l42

def packBits (A : Set ℕ) : ClosedUnit :=
  ⟨Real.ofDigits (weave (binary A) (fun _ => 1)), Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

def recordBits (x : ClosedUnit) : Set ℕ := {i | strictDigits ((x.val+1)/2) 2 i = 1}

private theorem half_mem (x : ClosedUnit) : (x.val+1)/2 ∈ RightUnit :=
  ⟨by linarith [x.property.1], by linarith [x.property.2]⟩

theorem exercise_1_5_5 : Injective packBits ∧ Injective recordBits ∧ #ℝ = #(Set ℕ) ∧ Uncountable ℝ := by
  have hp : Injective packBits := by
    intro A B h
    have ht : regular (fun _ : ℕ => (1 : Fin 2)) :=
      fun _ => zero_lt_one.trans_eq (Real.ofDigits_const_last_eq_one 1).symm
    have he := digit_ext (d := weave (binary A) (fun _ => 1)) (e := weave (binary B) (fun _ => 1))
      (congrArg Subtype.val h) (.inl ⟨regular_weave _ _ ht, regular_weave _ _ ht⟩)
    ext i
    have hi := congrFun he (2*i)
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [binary]
  have hr : Injective recordBits := by
    intro x y h
    have he : strictDigits ((x.val+1)/2) 2 = strictDigits ((y.val+1)/2) 2 := by
      funext i
      have hi := Set.ext_iff.mp h i
      simp only [recordBits, mem_setOf_eq] at hi
      omega
    have hx := (strict_spec (by decide : 1 < 2) (half_mem x)).1
    rw [he, (strict_spec (by decide : 1 < 2) (half_mem y)).1] at hx
    exact Subtype.ext (by linarith)
  have eq : #ℝ = #(Set ℕ) := by
    rw [mk_real, ← mk_Icc_real (zero_lt_one : (0:ℝ) < 1)]
    exact le_antisymm (mk_le_of_injective hr) (mk_le_of_injective hp)
  exact ⟨hp,hr,eq, aleph0_lt_mk_iff.mp (by rw [eq, ← mk_nat]; exact (Chapter00.theorem_0_3_34 ℕ).1)⟩
abbrev ContinuumByBinaryInjections := exercise_1_5_5

def halfDigits (x : ClosedUnit) := strictDigits ((x.val+1)/2) 10

def packSquare (p : ClosedUnit × ClosedUnit) : ClosedUnit :=
  ⟨Real.ofDigits (weave (halfDigits p.1) (halfDigits p.2)), Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

def admissibleSide (d : Decimal) : Prop := regular d ∧ 1/2 ≤ Real.ofDigits d

private theorem half_spec (x : ClosedUnit) :
    Real.ofDigits (halfDigits x) = (x.val+1)/2 ∧ regular (halfDigits x) :=
  strict_spec (by decide) (half_mem x)

private theorem side_iff (d : Decimal) : admissibleSide d ↔ ∃ x, halfDigits x = d := by
  constructor
  · rintro ⟨hr,hl⟩
    let x : ClosedUnit := ⟨2*Real.ofDigits d-1, by linarith, by linarith [Real.ofDigits_le_one d]⟩
    have e : (x.val+1)/2 = Real.ofDigits d := by dsimp [x]; ring
    exact ⟨x, digit_ext ((half_spec x).1.trans e) (.inl ⟨(half_spec x).2, hr⟩)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(half_spec x).2, by linarith [(half_spec x).1, x.property.1]⟩

theorem exercise_1_5_6 : Injective packSquare ∧ ∀ y : ClosedUnit,
    y ∉ range packSquare ↔ y.val = 0 ∨
      ¬ admissibleSide (evens (strictDigits y.val 10)) ∨ ¬ admissibleSide (odds (strictDigits y.val 10)) := by
  have reg (p : ClosedUnit × ClosedUnit) :=
    regular_weave (halfDigits p.1) (halfDigits p.2) (half_spec p.2).2
  have inj : Injective halfDigits := by
    intro x y he
    have h := (half_spec x).1
    rw [he, (half_spec y).1] at h
    exact Subtype.ext (by linarith)
  constructor
  · intro p q hp
    have he := digit_ext (congrArg Subtype.val hp) (.inl ⟨reg p, reg q⟩)
    apply Prod.ext <;> apply inj <;> funext i
    · simpa using congrFun he (2*i)
    · simpa using congrFun he (2*i+1)
  · intro y
    constructor
    · intro h
      by_contra! h'
      obtain ⟨x,hx⟩ := (side_iff _).mp h'.2.1
      obtain ⟨z,hz⟩ := (side_iff _).mp h'.2.2
      apply h
      refine ⟨(x,z), Subtype.ext ?_⟩
      change Real.ofDigits (weave (halfDigits x) (halfDigits z)) = y.val
      rw [hx,hz,unweave]
      exact (strict_spec (by decide : 1 < 10) ⟨lt_of_le_of_ne y.property.1 h'.1.symm, y.property.2⟩).1
    · rintro h ⟨p,rfl⟩
      have hp : 0 < (packSquare p).val := by simpa only [res_zero, packSquare] using reg p 0
      have hs := strict_spec (by decide : 1 < 10) (show (packSquare p).val ∈ RightUnit from
        ⟨hp, (packSquare p).property.2⟩)
      rw [digit_ext hs.1 (.inl ⟨hs.2, reg p⟩)] at h
      rcases h with h | h | h
      · exact hp.ne' h
      · exact h ((side_iff _).mpr ⟨p.1, by funext i; simp [evens]⟩)
      · exact h ((side_iff _).mpr ⟨p.2, by funext i; simp [odds]⟩)
abbrev InterleaveAndIdentifyOmissions := exercise_1_5_6

theorem p048_l50 : Nonempty ((ClosedUnit × ClosedUnit) ≃ ClosedUnit) := by
  apply Cardinal.eq.mp
  exact le_antisymm (mk_le_of_injective exercise_1_5_6.1)
    (mk_le_of_injective (f := fun x : ClosedUnit => (x,x)) (fun _ _ h => congrArg Prod.fst h))
abbrev UnitSquareEquinumerosity := p048_l50

private def compress : ℝ ≃ Ioo (0:ℝ) 1 := (openToAngle.trans Real.tanOrderIso.toEquiv).symm

def codedReal (x : ℝ) : Decimal := weave sparse (strictDigits (compress x).val 10)

theorem exercise_1_5_9 : Injective (fun x => Real.ofDigits (codedReal x)) ∧
    ∀ x, Irrational (Real.ofDigits (codedReal x)) := by
  have hs (x : ℝ) := strict_spec (by decide : 1 < 10)
    (show (compress x).val ∈ RightUnit from ⟨(compress x).property.1, (compress x).property.2.le⟩)
  constructor
  · intro x y h
    have he := digit_ext (d := codedReal x) (e := codedReal y) h
      (.inl ⟨regular_weave _ _ (hs x).2, regular_weave _ _ (hs y).2⟩)
    have hh : strictDigits (compress x).val 10 = strictDigits (compress y).val 10 := by
      funext i
      simpa [codedReal] using congrFun he (2*i+1)
    exact compress.injective (Subtype.ext ((hs x).1.symm.trans ((congrArg Real.ofDigits hh).trans (hs y).1)))
  · intro x h
    obtain ⟨N,P,hp,hP⟩ := proposition_1_5_3 _ h
    apply example_1_5_4
    apply exercise_1_5_2
    refine ⟨N,P,hp, fun i hi => ?_⟩
    have he := (hP (2*i) (by omega)).trans (hP (2*i+P) (by omega))
    rw [show 2*i+P+P = 2*(i+P) by omega] at he
    simpa [codedReal] using he
abbrev EmbedRealsAmongIrrationals := exercise_1_5_9

end Lebl.BasicAnalysis1.Chapter01
