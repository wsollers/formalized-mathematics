import Zorich.MathematicalAnalysis1.Chapter02.CardinalityProblems
import Mathlib.Topology.Instances.CantorSet

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Cardinal
open scoped Cardinal

def thirds (S : Set ℝ) := (· / 3) '' S ∪ (fun t => (2+t)/3) '' S

def digitStage (greedy : Bool) (n : ℕ) : Set ℝ :=
  {x | ∃ d : ℕ → Fin 3, (greedy = true → regularCode d) ∧
    (∀ i < n, d i ≠ 1) ∧ Real.ofDigits d = x}

def prepend (a : Fin 3) (d : ℕ → Fin 3) : ℕ → Fin 3
  | 0 => a
  | i+1 => d i

lemma firstPlace (d : ℕ → Fin 3) :
    Real.ofDigits d = ((d 0).val+Real.ofDigits (fun i => d (i+1)))/3 := by
  rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
  simp only [Finset.range_one,Finset.sum_singleton,Real.ofDigitsTerm,Nat.cast_ofNat,zero_add,pow_one]
  ring

lemma consRegular {d : ℕ → Fin 3} (a : Fin 3) (h : regularCode d) : regularCode (prepend a d) := by
  intro k
  obtain ⟨i,m,l⟩ := h k
  exact ⟨i+1,by omega,l⟩

lemma stageSucc (g : Bool) (n : ℕ) : digitStage g (n+1) = thirds (digitStage g n) := by
  ext x
  constructor
  · rintro ⟨d,t,p,rfl⟩
    have r : Real.ofDigits (fun i => d (i+1)) ∈ digitStage g n := by
      refine ⟨_,?_,fun i hi => p (i+1) (by omega),rfl⟩
      intro hg k
      obtain ⟨i,m,j⟩ := t hg (k+1)
      exact ⟨i-1,by omega,by dsimp; rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
    have e : d 0 = 0 ∨ d 0 = 2 := by
      have v := p 0 (by omega)
      omega
    rcases e with e|e
    · exact Or.inl ⟨_,r,by rw [firstPlace d,e] <;> norm_num⟩
    · exact Or.inr ⟨_,r,by rw [firstPlace d,e] <;> norm_num⟩
  · have put (a : Fin 3) (ha : a ≠ 1) (y : ℝ) (hy : y ∈ digitStage g n) :
        (a.val+y)/3 ∈ digitStage g (n+1) := by
      obtain ⟨d,r,p,rfl⟩ := hy
      refine ⟨prepend a d,fun t => consRegular a (r t),?_,firstPlace _⟩
      rintro (_|i) hi
      · exact ha
      · exact p i (by omega)
    rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · simpa using put 0 (by decide) y hy
    · simpa using put 2 (by decide) y hy

lemma stageZero : digitStage false 0 = Icc 0 1 ∧ digitStage true 0 = Ico 0 1 := by
  constructor
  · ext x
    constructor
    · rintro ⟨d,_,_,rfl⟩
      exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩
    · intro h
      obtain ⟨d,_,e⟩ := Real.ofDigits_SurjOn (by decide : 1 < 3) h
      exact ⟨d,by simp,by simp,e⟩
  · rw [← (p085_l62 (by decide : 1 < 3)).image_eq]
    ext x
    simp [digitStage]

lemma thirdsClosed {a b : ℝ} : thirds (Icc a b) =
    Icc (a/3) (b/3) ∪ Icc ((2+a)/3) ((2+b)/3) := by
  ext x
  constructor
  · rintro (⟨y,⟨l,u⟩,rfl⟩|⟨y,⟨l,u⟩,rfl⟩)
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨l,u⟩|⟨l,u⟩)
    · exact Or.inl ⟨3*x,⟨by linarith,by linarith⟩,by ring⟩
    · exact Or.inr ⟨3*x-2,⟨by linarith,by linarith⟩,by ring⟩

lemma thirdsHalfOpen {a b : ℝ} : thirds (Ico a b) =
    Ico (a/3) (b/3) ∪ Ico ((2+a)/3) ((2+b)/3) := by
  ext x
  constructor
  · rintro (⟨y,⟨l,u⟩,rfl⟩|⟨y,⟨l,u⟩,rfl⟩)
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨l,u⟩|⟨l,u⟩)
    · exact Or.inl ⟨3*x,⟨by linarith,by linarith⟩,by ring⟩
    · exact Or.inr ⟨3*x-2,⟨by linarith,by linarith⟩,by ring⟩

-- 99:26-28 exercise OuterThirds | The two outer thirds, closed for some expansion and right-open for the regular expansion.
theorem exercise_2_4_7_a :
    digitStage false 1 = Icc 0 (1/3) ∪ Icc (2/3) 1 ∧
    digitStage true 1 = Ico 0 (1/3) ∪ Ico (2/3) 1 := by
  rw [stageSucc false 0,stageSucc true 0,stageZero.1,stageZero.2,thirdsClosed,thirdsHalfOpen]
  norm_num

lemma thirdsUnion (S T : Set ℝ) : thirds (S ∪ T) = thirds S ∪ thirds T := by
  simp only [thirds,image_union]
  ext x
  simp only [mem_union]; tauto

-- 99:29-29 exercise OuterNinths | Positions 0, 2, 6 and 8 of the nine subdivisions, with both endpoint conventions.
theorem exercise_2_4_7_b :
    digitStage false 2 = (Icc 0 (1/9) ∪ Icc (6/9) (7/9)) ∪ (Icc (2/9) (3/9) ∪ Icc (8/9) 1) ∧
    digitStage true 2 = (Ico 0 (1/9) ∪ Ico (6/9) (7/9)) ∪ (Ico (2/9) (3/9) ∪ Ico (8/9) 1) := by
  rw [stageSucc false 1,stageSucc true 1,exercise_2_4_7_a.1,exercise_2_4_7_a.2]
  simp only [thirdsUnion,thirdsClosed,thirdsHalfOpen]
  norm_num

-- 99:30-30 exercise CantorIntersection | Allowing either expansion recovers exactly the nested closed construction.
theorem exercise_2_4_7_c :
    {x | ∃ d : ℕ → Fin 3, (∀ i, d i ≠ 1) ∧ Real.ofDigits d = x} =
      (⋂ n, digitStage false n) ∧ (⋂ n, digitStage false n) = cantorSet := by
  have t (n) : digitStage false n = preCantorSet n := by
    induction n with
    | zero => exact stageZero.1
    | succ n ih => rw [stageSucc,ih]; rfl
  simp_rw [t]
  exact ⟨cantorSet_eq_zero_two_ofDigits.symm,rfl⟩

def regularCantor := Real.ofDigits '' {d : ℕ → Fin 3 | regularCode d ∧ ∀ i, d i ≠ 1}

-- 99:26-30 counterexample CantorEndpoints | One third and one are in the closed set but absent under the no-final-twos convention.
theorem p099_l30_obstruction : (1/3 : ℝ) ∈ cantorSet ∧ (1 : ℝ) ∈ cantorSet ∧
    (1/3 : ℝ) ∉ regularCantor ∧ (1 : ℝ) ∉ regularCantor := by
  have e : Real.ofDigits (fun _ => (2 : Fin 3)) = 1 :=
    Real.ofDigits_const_last_eq_one' (by decide : 1 < 3)
  have sub : regularCantor ⊆ digitStage true 1 := by
    rintro _ ⟨d,⟨r,t⟩,rfl⟩
    exact ⟨d,fun _ => r,fun i _ => t i,rfl⟩
  rw [exercise_2_4_7_a.2] at sub
  rw [cantorSet_eq_zero_two_ofDigits]
  refine ⟨⟨prepend 0 (fun _ => 2),by rintro (_|i) <;> simp [prepend],?_⟩,
    ⟨fun _ => 2,fun _ => by change (2 : Fin 3) ≠ 1; decide,e⟩,fun h => ?_,fun h => ?_⟩
  · rw [firstPlace]
    change ((0 : Fin 3).val+Real.ofDigits (fun _ => (2 : Fin 3)))/3 = _
    rw [e]; norm_num
  · have := sub h; norm_num at this
  · have := sub h; norm_num at this

def spaced (s : ℕ → Bool) (n : ℕ) : Fin 3 := if n%2 = 0 ∧ s (n/2) then 2 else 0

-- 99:30-34 claim RegularCantorCardinality | Inserting zeros at odd positions embeds all bit strings into the regular ternary subset.
theorem p099_l30_corrected : #regularCantor = 𝔠 := by
  have d (s : ℕ → Bool) : regularCode (spaced s) ∧ ∀ i, spaced s i ≠ 1 := by
    constructor
    · intro k
      exact ⟨2*k+1,by omega,by simp [spaced,show (2*k+1)%2 ≠ 0 by omega]⟩
    · intro i; unfold spaced; split <;> decide
  let f : (ℕ → Bool) → regularCantor := fun s => ⟨_,spaced s,d s,rfl⟩
  have i : Function.Injective f := by
    intro s t e
    have u := ofDigits_zero_two_sequence_unique (d s).2 (d t).2 (congrArg Subtype.val e)
    funext n
    have v := congrFun u (2*n)
    cases a : s n <;> cases b : t n <;> simp [spaced,a,b] at v ⊢
  have h := mk_le_of_injective i
  rw [← power_def,mk_bool,mk_nat,two_power_aleph0] at h
  exact ((mk_set_le _).trans_eq mk_real).antisymm h

-- 99:31-34 exercise CantorBinaryCardinality | Compare sets of values, not a purported one-to-one map from arbitrary binary expansions to values.
theorem exercise_2_4_8_a :
    #cantorSet = #(range (@Real.ofDigits 2)) ∧
    #regularCantor = #(Real.ofDigits '' {d : ℕ → Fin 2 | regularCode d}) := by
  have e : range (@Real.ofDigits 2) = Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩
    · intro h
      obtain ⟨a,_,k⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) h
      exact ⟨a,k⟩
  rw [e,(p085_l62 (by decide : 1 < 2)).image_eq,mk_congr cantorSetEquivNatToBool,
    ← power_def,mk_bool,mk_nat,two_power_aleph0,mk_Ico_real zero_lt_one,
    mk_Icc_real zero_lt_one,p099_l30_corrected]
  exact ⟨rfl,rfl⟩

-- 99:35-35 exercise CantorContinuum | Both readings of digit avoidance have as many points as the closed unit interval.
theorem exercise_2_4_8_b : #cantorSet = #(Icc (0 : ℝ) 1) ∧
    #regularCantor = #(Icc (0 : ℝ) 1) := by
  rw [mk_Icc_real zero_lt_one,p099_l30_corrected,mk_congr cantorSetEquivNatToBool,
    ← power_def,mk_bool,mk_nat,two_power_aleph0]
  exact ⟨rfl,rfl⟩

abbrev OuterThirds := @exercise_2_4_7_a
abbrev OuterNinths := @exercise_2_4_7_b
abbrev CantorIntersection := @exercise_2_4_7_c
abbrev CantorEndpoints := @p099_l30_obstruction
abbrev RegularCantorCardinality := @p099_l30_corrected
abbrev CantorBinaryCardinality := @exercise_2_4_8_a
abbrev CantorContinuum := @exercise_2_4_8_b

end
end Zorich.MathematicalAnalysis1.Chapter02
