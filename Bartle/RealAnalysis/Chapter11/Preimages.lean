import Bartle.RealAnalysis.Chapter11.Continuous
import Bartle.RealAnalysis.Chapter05.DenseBranches

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Real Chapter05
open scoped Classical
variable {a b : ℝ} {f g : ℝ → ℝ}

theorem exercise_11_3_1_a (h : a < b) :
    (b ≤ 0 → (fun x : ℝ => x^2) ⁻¹' Ioo a b = ∅) ∧
    (a < 0 → 0 < b → (fun x : ℝ => x^2) ⁻¹' Ioo a b = Ioo (-√b) (√b)) ∧
    (0 ≤ a → (fun x : ℝ => x^2) ⁻¹' Ioo a b =
      Ioo (-√b) (-√a) ∪ Ioo (√a) (√b)) := by
  have E (x : ℝ) : x^2 < b ↔ -√b < x ∧ x < √b := by
    rw [← abs_lt,lt_sqrt (abs_nonneg _),sq_abs]
  refine ⟨fun p => ?_,fun l _ => ?_,fun l => ?_⟩
  · exact eq_empty_of_forall_notMem fun x hx => by nlinarith [hx.2,sq_nonneg x]
  · ext x
    simp only [mem_preimage,mem_Ioo,E,show a < x^2 by nlinarith [sq_nonneg x],true_and]
  · ext x
    have L : a < x^2 ↔ x < -√a ∨ √a < x := by
      rw [← sq_abs x,← sqrt_lt l (abs_nonneg _),abs_eq_max_neg_self,lt_max_iff]
      constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
    simp only [mem_preimage,mem_Ioo,mem_union,L,E]
    have := sqrt_nonneg a
    have := sqrt_nonneg b
    grind

theorem exercise_11_3_1_b {I : Set ℝ} (h : 0 ∈ I) :
    ¬ IsOpen ((fun x : ℝ => x^2) '' I) := by
  intro o
  obtain ⟨r,p,s⟩ := p325_l12.mp o 0 ⟨0,h,by norm_num⟩
  obtain ⟨x,_,e⟩ := s (show -r/2 ∈ Ioo (0-r) (0+r) by constructor <;> linarith)
  nlinarith [sq_nonneg x]

abbrev bell (x : ℝ) := 1/(1+x^2)

theorem exercise_11_3_2_a : IsOpen (Ioo (-1:ℝ) 1) ∧ ¬ IsOpen (bell '' Ioo (-1) 1) := by
  refine ⟨isOpen_Ioo,fun o => ?_⟩
  obtain ⟨r,p,s⟩ := p325_l12.mp o 1 ⟨0,by norm_num,by norm_num [bell]⟩
  obtain ⟨x,_,e⟩ := s (show 1+r/2 ∈ Ioo (1-r) (1+r) by constructor <;> linarith)
  have : bell x ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+x^2)).mpr
    (by nlinarith [sq_nonneg x])
  linarith

theorem exercise_11_3_2_b : IsClosed (Ici (0:ℝ)) ∧ bell '' Ici 0 = Ioc 0 1 ∧
    ¬ IsClosed (bell '' Ici 0) := by
  have E : bell '' Ici 0 = Ioc 0 1 := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      unfold bell
      exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg x])⟩
    · rintro ⟨l,r⟩
      have p : 0 ≤ 1/y-1 := sub_nonneg.mpr ((le_div_iff₀ l).mpr (by linarith))
      refine ⟨√(1/y-1),sqrt_nonneg _,?_⟩
      rw [bell,sq_sqrt p,show 1+(1/y-1) = 1/y by ring,one_div,one_div,inv_inv]
  exact ⟨isClosed_Ici,E,by rw [E]; exact example_11_1_6_b.2.2⟩

theorem exercise_11_3_3 {ε : ℝ} (h : 0 < ε) :
    IsOpen (Ioo (0:ℝ) (1+ε^2)) ∧
    (fun x => √(x-1)) ⁻¹' Ioo (-ε) ε ∩ Ici 1 =
      (fun x => √(x-1)) ⁻¹' Ico 0 ε ∩ Ici 1 ∧
    (fun x => √(x-1)) ⁻¹' Ioo (-ε) ε ∩ Ici 1 = Ico 1 (1+ε^2) ∧
    Ioo 0 (1+ε^2) ∩ Ici 1 = Ico 1 (1+ε^2) := by
  refine ⟨isOpen_Ioo,?_,?_,?_⟩
  · ext x
    have l := sqrt_nonneg (x-1)
    simp only [mem_inter_iff,mem_preimage,mem_Ioo,mem_Ico,(neg_neg_of_pos h).trans_le l,l]
  · ext x
    simp only [mem_inter_iff,mem_preimage,mem_Ioo,mem_Ici,mem_Ico,sqrt_lt' h]
    have := sqrt_nonneg (x-1)
    constructor
    · rintro ⟨⟨_,u⟩,l⟩; exact ⟨l,by linarith⟩
    · rintro ⟨l,u⟩; exact ⟨⟨by linarith,by linarith⟩,l⟩
  · ext x; simp only [mem_inter_iff,mem_Ioo,mem_Ici,mem_Ico]; grind

abbrev pulse (x : ℝ) : ℝ := if x ∈ Icc (0:ℝ) 1 then 1 else 0

theorem exercise_11_3_4_open : IsOpen (Ioo (1/2:ℝ) (3/2)) ∧
    pulse ⁻¹' Ioo (1/2) (3/2) = Icc 0 1 ∧ ¬ IsOpen (pulse ⁻¹' Ioo (1/2) (3/2)) := by
  have E : pulse ⁻¹' Ioo (1/2) (3/2) = Icc 0 1 := by
    ext x; by_cases p : x ∈ Icc (0:ℝ) 1 <;> norm_num [mem_preimage,pulse,if_pos,if_neg,p]
  exact ⟨isOpen_Ioo,E,by rw [E]; exact example_11_1_3_d.1⟩

theorem exercise_11_3_4_closed : IsClosed (Icc (-1/2:ℝ) (1/2)) ∧
    pulse ⁻¹' Icc (-1/2) (1/2) = (Icc 0 1)ᶜ ∧ ¬ IsClosed (pulse ⁻¹' Icc (-1/2) (1/2)) := by
  have E : pulse ⁻¹' Icc (-1/2) (1/2) = (Icc 0 1)ᶜ := by
    ext x; by_cases p : x ∈ Icc (0:ℝ) 1 <;> norm_num [mem_preimage,pulse,if_pos,if_neg,p]
  exact ⟨isClosed_Icc,E,by rw [E,isClosed_compl_iff]; exact example_11_1_3_d.1⟩

theorem exercise_11_3_5 (h : Continuous f) (α : ℝ) : IsOpen {x | f x < α} :=
  isOpen_lt h continuous_const

theorem exercise_11_3_6 (h : Continuous f) (α : ℝ) : IsClosed {x | f x ≤ α} :=
  isClosed_le h continuous_const

theorem exercise_11_3_7 (h : Continuous f) (k : ℝ) : IsClosed {x | f x = k} :=
  isClosed_eq h continuous_const

theorem exercise_11_3_8 :
    let f := splitRat (fun _ => 1) (fun _ => 0)
    {x | f x = 1} = rationals ∧ ¬ IsOpen {x | f x = 1} ∧ ¬ IsClosed {x | f x = 1} := by
  intro f
  have e : {x | f x = 1} = rationals := by
    ext x
    change (if Irrational x then (0:ℝ) else 1) = 1 ↔ x ∈ rationals
    by_cases p : Irrational x
    · rw [if_pos p]; exact iff_of_false zero_ne_one p
    · rw [if_neg p]; exact iff_of_true rfl (not_not.mp p)
  rw [e]
  exact ⟨rfl,exercise_11_1_7⟩

theorem hint_11_3_9 (f : ℝ → ℝ) (A : Set ℝ) : f ⁻¹' Aᶜ = (f ⁻¹' A)ᶜ := rfl

theorem exercise_11_3_9 : Continuous f ↔ ∀ F, IsClosed F → IsClosed (f ⁻¹' F) := by
  rw [corollary_11_3_3]
  constructor
  · intro h F c
    rw [definition_11_1_2_ii,← hint_11_3_9]
    exact h _ c.isOpen_compl
  · intro h G o
    have c := h _ o.isClosed_compl
    rwa [hint_11_3_9,isClosed_compl_iff] at c

theorem exercise_11_3_10 (h : ContinuousOn f (Icc a b)) (p : ContinuousOn g (Icc a b)) :
    IsClosed {x ∈ Icc a b | f x = g x} := by
  rw [show {x ∈ Icc a b | f x = g x} = Icc a b ∩ (fun x => f x-g x) ⁻¹' {0}
    by ext; simp [sub_eq_zero]]
  exact (h.sub p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

abbrev SquarePreimageCases := @exercise_11_3_1_a
abbrev SquareLosesOpenness := @exercise_11_3_1_b
abbrev ReciprocalBellOpenImageFailure := @exercise_11_3_2_a
abbrev ReciprocalBellClosedImageFailure := @exercise_11_3_2_b
abbrev RootRelativeNeighborhood := @exercise_11_3_3
abbrev PulseOpenPreimageFailure := @exercise_11_3_4_open
abbrev PulseClosedPreimageFailure := @exercise_11_3_4_closed
abbrev StrictSublevelOpen := @exercise_11_3_5
abbrev WeakSublevelClosed := @exercise_11_3_6
abbrev LevelClosed := @exercise_11_3_7
abbrev DirichletLevelNeither := @exercise_11_3_8
abbrev PreimageComplementIdentity := @hint_11_3_9
abbrev GlobalClosedPreimages := @exercise_11_3_9
abbrev SegmentCoincidenceClosed := @exercise_11_3_10

end
end Bartle.RealAnalysis.Chapter11
