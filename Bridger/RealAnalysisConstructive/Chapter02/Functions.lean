import Bridger.RealAnalysisConstructive.Chapter01.Interpretation
import Mathlib.Data.Set.Function

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Chapter01

abbrev notation_2_0_1_1 := @Set.Icc ℝ _
abbrev notation_2_0_1_2 := @Set.Ioo ℝ _
abbrev notation_2_0_1_3 := @Set.Ioc ℝ _
abbrev notation_2_0_1_4 := @Set.Ico ℝ _
abbrev notation_2_0_1_5 := @Set.Iic ℝ _
abbrev notation_2_0_1_6 := @Set.Iio ℝ _
abbrev notation_2_0_1_7 := @Set.Ici ℝ _
abbrev notation_2_0_1_8 := @Set.Ioi ℝ _

structure Rule where
  domain : Set ℝ
  run : (x : Number) → val x ∈ domain → Number
  respects : ∀ x y hx hy, x ≈ y → run x hx ≈ run y hy

def definedOn (f : Rule) (A B : ℝ) := Icc A B ⊆ f.domain

def affine (a b : Number) : Rule where
  domain := univ
  run x _ := a*x+b
  respects x y _ _ h := realEq.mpr (by simp [realEq.mp h])

theorem example_2_1_2_a (b x : Number) :
    (affine 1 0).run x (mem_univ _) ≈ x ∧ (affine 0 b).run x (mem_univ _) ≈ b := by
  simp [affine, realEq]

def fractional (a b c d : Number) : Rule where
  domain := {t | val c*t+val d ≠ 0}
  run x h := divR (a*x+b) (c*x+d) (realApart.mpr (by simpa using
    (show val c*val x+val d ≠ 0 from h)))
  respects x y _ _ h := realEq.mpr (by simp [realEq.mp h])

def repeated (x : Number) : ℕ → Number
  | 0 => 1
  | n+1 => repeated x n * x

@[simp] lemma repeated_val (x : Number) (n : ℕ) : val (repeated x n) = val x ^ n := by
  induction n <;> simp_all [repeated, pow_succ]

def naturalPower (n : ℕ) : Rule where
  domain := univ
  run x _ := repeated x n
  respects x y _ _ h := realEq.mpr (by simp [realEq.mp h])

theorem example_2_1_2_c (x : Number) : (naturalPower 2).run x (mem_univ _) ≈ x*x := by
  simp [naturalPower, realEq, pow_two]

def SectionOn (f g : ℝ → ℝ) (A B C D : ℝ) :=
  MapsTo g (Icc C D) (Icc A B) ∧ RightInvOn g f (Icc C D)

def Mutual (f g : ℝ → ℝ) (A B : ℝ) :=
  SectionOn f g A B (f A) (f B) ∧ MapsTo f (Icc A B) (Icc (f A) (f B)) ∧
    LeftInvOn g f (Icc A B)

abbrev definition_2_1_4 := @Set.MapsTo ℝ ℝ
abbrev definition_2_1_4_1 := @Set.SurjOn ℝ ℝ
abbrev definition_2_1_4_2 := @Set.InjOn ℝ ℝ

variable {f g : ℝ → ℝ} {A B C D : ℝ}

theorem proposition_2_1_5_1 (h : SectionOn f g A B C D) :
    SurjOn f (Icc A B) (Icc C D) ∧ InjOn g (Icc C D) := by
  refine ⟨fun z hz => ⟨g z,h.1 hz,h.2 hz⟩, ?_⟩
  intro x hx y hy e
  exact (h.2 hx).symm.trans ((congrArg f e).trans (h.2 hy))

theorem proposition_2_1_5_2 (h : Mutual f g A B) :
    BijOn f (Icc A B) (Icc (f A) (f B)) ∧ BijOn g (Icc (f A) (f B)) (Icc A B) := by
  obtain ⟨s,i⟩ := proposition_2_1_5_1 h.1
  obtain ⟨t,j⟩ := proposition_2_1_5_1 (f := g) (g := f) (A := f A) (B := f B)
    (C := A) (D := B) ⟨h.2.1,h.2.2⟩
  exact ⟨⟨h.2.1,j,s⟩,h.1.1,i,t⟩

def tent (x : ℝ) := 1 - |1-x|

theorem example_2_1_6 :
    tent 0 = 0 ∧ tent (3/2) = 1/2 ∧ SectionOn tent id 0 (3/2) 0 (1/2) ∧
    SurjOn tent (Icc 0 (3/2)) (Icc 0 (1/2)) ∧ ¬ InjOn tent (Icc 0 (3/2)) ∧
    InjOn id (Icc (0:ℝ) (1/2)) ∧ ¬ SurjOn id (Icc (0:ℝ) (1/2)) (Icc 0 (3/2)) ∧
    ¬ MapsTo tent (Icc 0 (3/2)) (Icc 0 (1/2)) := by
  have h : SectionOn tent id 0 (3/2) 0 (1/2) := by
    constructor
    · rintro z ⟨a,b⟩; exact ⟨a,by change z ≤ 3/2; linarith⟩
    · rintro z ⟨a,b⟩
      change 1 - |1-z| = z
      rw [abs_of_nonneg (by linarith)]; ring
  obtain ⟨s,i⟩ := proposition_2_1_5_1 h
  refine ⟨by norm_num [tent],by norm_num [tent],h,s,?_,i,?_,?_⟩
  · intro e
    have := e (show (1:ℝ)/2 ∈ Icc 0 (3/2) by norm_num)
      (show (3:ℝ)/2 ∈ Icc 0 (3/2) by norm_num) (by norm_num [tent])
    norm_num at this
  · intro e
    obtain ⟨x,hx,r⟩ := e (show (1:ℝ) ∈ Icc 0 (3/2) by norm_num)
    change x = 1 at r
    subst x
    norm_num at hx
  · intro e
    have := e (show (1:ℝ) ∈ Icc 0 (3/2) by norm_num)
    norm_num [tent] at this

theorem p089_l27 (a b c d x y : ℝ) (u : c*x+d ≠ 0) (v : -c*y+a ≠ 0) :
    (a*x+b)/(c*x+d) = y ↔ x = (d*y-b)/(-c*y+a) := by
  rw [div_eq_iff u,eq_div_iff v]; constructor <;> intro h <;> nlinarith

theorem p089_l33 (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    let f := fun x => (a*x+b)/(c*x+d)
    let g := fun y => (d*y-b)/(-c*y+a)
    (∀ x, c*x+d ≠ 0 → -c*f x+a ≠ 0 ∧ g (f x) = x) ∧
      (∀ y, -c*y+a ≠ 0 → c*g y+d ≠ 0 ∧ f (g y) = y) := by
  intro f g
  constructor
  · intro x u
    have e : (-c*f x+a)*(c*x+d) = a*d-b*c := by unfold f; field_simp <;> ring
    have v : -c*f x+a ≠ 0 := fun t => h (by rw [← e,t,zero_mul])
    exact ⟨v,((p089_l27 a b c d x (f x) u v).mp rfl).symm⟩
  · intro y v
    have e : (c*g y+d)*(-c*y+a) = a*d-b*c := by
      unfold g
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ v]
      ring
    have u : c*g y+d ≠ 0 := fun t => h (by rw [← e,t,zero_mul])
    exact ⟨u,(p089_l27 a b c d (g y) y u v).mpr rfl⟩

theorem p086_l05 :
    ∃ f : ℝ → ℝ, f 0 < f 1 ∧ MapsTo f (Icc 0 1) (Icc (f 0) (f 1)) ∧
      (1:ℝ)/2 ∈ Icc (f 0) (f 1) ∧ ∀ x, f x ≠ 1/2 := by
  refine ⟨fun x => if x < 1 then 0 else 1,by norm_num,?_,by norm_num,?_⟩
  · intro x _; dsimp only; split_ifs <;> norm_num at *
  · intro x; dsimp only; split <;> norm_num

abbrev RealClosedFinite := @notation_2_0_1_1
abbrev RealOpenFinite := @notation_2_0_1_2
abbrev RealLeftOpenFinite := @notation_2_0_1_3
abbrev RealRightOpenFinite := @notation_2_0_1_4
abbrev RealLeftInfiniteClosed := @notation_2_0_1_5
abbrev RealLeftInfiniteOpen := @notation_2_0_1_6
abbrev RealRightInfiniteClosed := @notation_2_0_1_7
abbrev RealRightInfiniteOpen := @notation_2_0_1_8
abbrev EndpointOrderInsufficient := @p086_l05
abbrev PresentationRule := @Rule
abbrev ContainsInterval := @definedOn
abbrev AffineRule := @affine
abbrev ConstantAndIdentity := @example_2_1_2_a
abbrev FractionalRule := @fractional
abbrev ProductRulePower := @naturalPower
abbrev SquareRule := @example_2_1_2_c
abbrev IntervalSection := @SectionOn
abbrev TwoWayInverse := @Mutual
abbrev IntoInterval := @definition_2_1_4
abbrev OntoInterval := @definition_2_1_4_1
abbrev OneToOne := @definition_2_1_4_2
abbrev SectionCancellation := @proposition_2_1_5_1
abbrev MutualBijections := @proposition_2_1_5_2
abbrev TentSection := @example_2_1_6
abbrev FractionalEquation := @p089_l27
abbrev FractionalRoundTrips := @p089_l33

end
end Bridger.RealAnalysisConstructive.Chapter02
