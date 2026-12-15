import Zorich.MathematicalAnalysis1.Chapter02.Archimedes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Tauto

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set

-- 88:27-30 exercise FractionRules | Addition, multiplication, guarded division and equality from field operations.
theorem exercise_2_2_12 (a b c d : ℚ) (hb : 0 < b) (hd : 0 < d) :
    a*b⁻¹ + c*d⁻¹ = (a*d+c*b)*(b*d)⁻¹ ∧
    a*b⁻¹ * (c*d⁻¹) = a*c*(b*d)⁻¹ ∧
    (c ≠ 0 → (a*b⁻¹)/(c*d⁻¹) = a*d*(b*c)⁻¹) ∧
    (a*b⁻¹ = c*d⁻¹ ↔ a*d = c*b) := by
  simp only [← div_eq_mul_inv]
  exact ⟨by rw [div_add_div _ _ hb.ne' hd.ne',mul_comm b c],div_mul_div_comm _ _ _ _,
    fun h => by field_simp,
    div_eq_div_iff hb.ne' hd.ne'⟩

-- 88:31-32 exercise RationalGap | The ordered field of rationals fails separation at the square root of two.
theorem exercise_2_2_13 : Nonempty (Field ℚ) ∧ Nonempty (LinearOrder ℚ) ∧
    IsStrictOrderedRing ℚ ∧ ¬ definition_2_1_1 ℚ := by
  refine ⟨⟨inferInstance⟩,⟨inferInstance⟩,inferInstance,fun h => ?_⟩
  let X := {q : ℚ | (q : ℝ) < √2}
  let Y := {q : ℚ | √2 < (q : ℝ)}
  have k : (0 : ℝ) < √2 := by positivity
  have p := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨q,l,u⟩ := h X Y ⟨0,by simpa [X]⟩ ⟨2,by simp [Y] <;> nlinarith⟩
    (fun a ha b hb => by exact_mod_cast (show (a : ℝ) ≤ b from (lt_trans ha hb).le))
  rcases lt_or_gt_of_ne (irrational_sqrt_two.ne_rat q) with e|e
  · obtain ⟨r,a,b⟩ := exists_rat_btwn e
    exact b.not_ge (by exact_mod_cast (show q ≤ r from u a))
  · obtain ⟨r,a,b⟩ := exists_rat_btwn e
    exact a.not_ge (by exact_mod_cast (show r ≤ q from l b))

-- 88:33-35 exercise LineArithmetic | Translation and reverse translation, then similar triangles on the two coordinate axes.
theorem exercise_2_2_14 (a b : ℝ) (hb : b ≠ 0) : ∃ s t p r : ℝ,
    s-a = b ∧ a-t = b ∧ p*1 = a*b ∧ r*b = a*1 ∧
    s = a+b ∧ t = a-b ∧ p = a*b ∧ r = a/b :=
  ⟨a+b,a-b,a*b,a/b,by ring,by ring,by ring,by simp [hb],rfl,rfl,rfl,rfl⟩

-- 88:36-36 exercise SeparatingRays | Ordered sets lie in closed rays meeting at one point.
theorem exercise_2_2_15_a (X Y : Set ℝ) (hx : X.Nonempty) (hy : Y.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y) : ∃ c, X ⊆ Iic c ∧ Y ⊆ Ici c :=
  completeness_2_1 X Y hx hy h

-- 88:37-38 exercise SeparationEquivalence | Equivalence of the two principles without ambient completeness.
theorem exercise_2_2_15_b (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    definition_2_1_1 K ↔ ∀ X : Set K, X.Nonempty → BddAbove X → ∃ c, IsLUB X c := by
  constructor
  · exact fun h X a b => h X (upperBounds X) a b fun _ hx _ hy => hy hx
  · intro h X Y a b e
    obtain ⟨y,hy⟩ := b
    obtain ⟨c,hc⟩ := h X a ⟨y,fun _ hx => e _ hx _ hy⟩
    exact ⟨c,hc.1,fun _ hy => hc.2 (fun _ hx => e _ hx _ hy)⟩

variable {A B : Set ℝ} {a b : ℝ}

-- 88:39-39 exercise NestedBounds | Compare existing bounds, without using a totalized supremum on an empty set.
theorem exercise_2_2_16_a (h : A ⊆ B) :
    (IsLUB A a → IsLUB B b → a ≤ b) ∧ (IsGLB A a → IsGLB B b → b ≤ a) :=
  ⟨fun x y => x.2 fun _ t => y.1 (h t), fun x y => x.2 fun _ t => y.1 (h t)⟩

-- 88:40-41 exercise SeparatedBounds | Separation bounds both sides and orders the exact bounds.
theorem exercise_2_2_16_b (u : A.Nonempty) (v : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) :
    BddAbove A ∧ BddBelow B ∧ sSup A ≤ sInf B := by
  obtain ⟨c,l,r⟩ := completeness_2_1 A B u v h
  exact ⟨⟨c,l⟩,⟨c,r⟩,(csSup_le u l).trans (le_csInf v r)⟩

-- 88:42-42 exercise NoCutGap | A midpoint in a purported gap belongs to neither side.
theorem exercise_2_2_16_c (u : A.Nonempty) (v : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) (e : A ∪ B = univ) : sSup A = sInf B := by
  obtain ⟨l,r,k⟩ := exercise_2_2_16_b u v h
  refine k.eq_or_lt.resolve_right fun t => ?_
  obtain ⟨z,a,b⟩ := exists_between t
  rcases (show z ∈ A ∪ B by rw [e]; trivial) with hz|hz
  · exact a.not_ge (le_csSup l hz)
  · exact b.not_ge (csInf_le r hz)

def endpoints (K : Type*) [LinearOrder K] := ∀ A B : Set K, A.Nonempty → B.Nonempty →
  (∀ x ∈ A, ∀ y ∈ B, x ≤ y) → A ∪ B = univ → (∃ x, IsGreatest A x) ∨ ∃ y, IsLeast B y

-- 88:45-46 exercise DedekindEquivalence | For the converse extend the upper side to all upper bounds and use their complement.
theorem exercise_2_2_16_e (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    endpoints K ↔ definition_2_1_1 K := by
  constructor
  · intro h
    apply (exercise_2_2_15_b K).mpr
    intro X u b
    obtain ⟨x,hx⟩ := u
    have a : (upperBounds X)ᶜ.Nonempty :=
      ⟨x-1,fun e => by have := e hx; linarith⟩
    rcases h _ _ a b (fun z hz y hy => le_of_not_gt fun e =>
      hz (fun _ t => (hy t).trans e.le)) (compl_union_self _) with ⟨z,hz,k⟩|e
    · obtain ⟨w,l,r⟩ : ∃ w ∈ X, z < w := by
        by_contra! e
        exact hz (fun _ t => e _ t)
      obtain ⟨v,m,n⟩ := exists_between r
      exact (m.not_ge (k (show v ∈ (upperBounds X)ᶜ from fun e => n.not_ge (e l)))).elim
    · exact e
  · intro h A B u v k e
    obtain ⟨x,l,r⟩ := h A B u v k
    rcases (show x ∈ A ∪ B by rw [e]; trivial) with t|t
    · exact Or.inl ⟨x,t,l⟩
    · exact Or.inr ⟨x,t,r⟩

-- 88:43-44 exercise DedekindEndpoint | A covering pair has a largest left or smallest right element.
theorem exercise_2_2_16_d : endpoints ℝ := (exercise_2_2_16_e ℝ).mpr completeness_2_1

-- 88:47-89:4 exercise SumSupremum | The Minkowski sum has the sum of the two existing least upper bounds.
theorem exercise_2_2_17_a (h : IsLUB A a) (k : IsLUB B b) :
    IsLUB (image2 (· + ·) A B) (a+b) := by
  constructor
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact add_le_add (h.1 hx) (k.1 hy)
  · intro z hz
    apply (le_sub_iff_add_le).mp
    apply h.2
    intro x hx
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    exact k.2 fun _ hy => by linarith [hz (mem_image2_of_mem hx hy)]

-- 89:5-5 exercise ProductSupremum | A negative singleton reverses the order and defeats the product formula.
theorem exercise_2_2_17_b :
    IsLUB ({-1,0} : Set ℝ) 0 ∧ IsLUB ({-1} : Set ℝ) (-1) ∧
    ¬ IsLUB (image2 (· * ·) ({-1,0} : Set ℝ) {-1}) (0*(-1)) := by
  refine ⟨IsGreatest.isLUB ⟨by simp,?_⟩,isLUB_singleton,fun h => ?_⟩
  · rintro x (rfl|h) <;> simp_all
  · have := h.1 (mem_image2_of_mem (show (-1 : ℝ) ∈ ({-1,0} : Set ℝ) by simp)
      (show (-1 : ℝ) ∈ ({-1} : Set ℝ) by simp))
    norm_num at this

-- 89:6-7 exercise NegativeSupremum | Reflecting lower bounds gives upper bounds.
theorem exercise_2_2_18 (h : IsGLB A a) : IsLUB ((fun x => -x) '' A) (-a) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact neg_le_neg (h.1 hx)
  · intro b hb
    have k : -b ≤ a := h.2 fun _ hx => by linarith [hb (mem_image_of_mem _ hx)]
    linarith

-- 89:8-10 exercise PositiveRoot | Construct the positive root by a real power.
theorem exercise_2_2_19_a (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    ∃ x : ℝ, 0 < x ∧ x^n = a :=
  ⟨a^((n : ℝ)⁻¹),Real.rpow_pos_of_pos ha _,Real.rpow_inv_natCast_pow ha.le hn.ne'⟩

-- 89:11-20 exercise MultiplicativeRoot | Product and iteration of roots.
theorem exercise_2_2_19_b (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (a*b)^((n : ℝ)⁻¹) = a^((n : ℝ)⁻¹)*b^((n : ℝ)⁻¹) ∧
    (a^((m : ℝ)⁻¹))^((n : ℝ)⁻¹) = a^(((n*m : ℕ) : ℝ)⁻¹) :=
  ⟨Real.mul_rpow ha.le hb.le,by rw [← Real.rpow_mul ha.le,Nat.cast_mul,mul_inv_rev]⟩

-- 89:21-25 exercise FractionalPower | Powers commute with roots; reciprocal exponents add in products.
theorem exercise_2_2_19_c (ha : 0 < a) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (a^((n : ℝ)⁻¹))^m = a^((m : ℝ)/n) ∧ (a^m)^((n : ℝ)⁻¹) = a^((m : ℝ)/n) ∧
    a^((n : ℝ)⁻¹)*a^((m : ℝ)⁻¹) = a^((n : ℝ)⁻¹+(m : ℝ)⁻¹) := by
  refine ⟨?_,?_,(Real.rpow_add ha _ _).symm⟩
  · rw [← Real.rpow_natCast,← Real.rpow_mul ha.le,mul_comm,div_eq_mul_inv]
  · rw [← Real.rpow_natCast,← Real.rpow_mul ha.le,div_eq_mul_inv]

-- 89:26-26 exercise NegativeExponent | Invert either the power or the base.
theorem exercise_2_2_19_d (ha : 0 < a) (r : ℚ) :
    (a^(r : ℝ))⁻¹ = (a⁻¹)^(r : ℝ) ∧ (a⁻¹)^(r : ℝ) = a^(-(r : ℝ)) := by
  rw [Real.inv_rpow ha.le,Real.rpow_neg ha.le]; exact ⟨rfl,rfl⟩

-- 89:27-31 exercise RationalExponents | Rational exponent sum and product laws.
theorem exercise_2_2_19_e (ha : 0 < a) (r s : ℚ) :
    a^(r : ℝ)*a^(s : ℝ) = a^((r+s : ℚ) : ℝ) ∧ (a^(r : ℝ))^(s : ℝ) = a^((r*s : ℚ) : ℝ) := by
  rw [Rat.cast_add,Rat.cast_mul,Real.rpow_add ha,Real.rpow_mul ha.le]; exact ⟨rfl,rfl⟩

-- 89:32-33 exercise NonlinearInclusion | Partial order, with two incomparable Boolean singletons.
theorem exercise_2_2_20_a (α : Type*) : Nonempty (PartialOrder (Set α)) ∧
    ¬ (({true} : Set Bool) ⊆ {false} ∨ ({false} : Set Bool) ⊆ {true}) :=
  ⟨⟨inferInstance⟩,by simp⟩

-- 89:34-36 exercise MaximalTriple | Exactly the two incomparable members are minimal and the containing one is greatest.
theorem exercise_2_2_20_b {α : Type*} (A B C : Set α) (a : A ⊆ C) (b : B ⊆ C)
    (x : (A \ B).Nonempty) (y : (B \ A).Nonempty) :
    let S : Set (Set α) := {A,B,C}
    IsGreatest S C ∧ ∀ T, (T ∈ S ∧ ∀ U ∈ S, U ⊆ T → T ⊆ U) ↔ T = A ∨ T = B := by
  have p : ¬ A ⊆ B := fun h => x.choose_spec.2 (h x.choose_spec.1)
  have q : ¬ B ⊆ A := fun h => y.choose_spec.2 (h y.choose_spec.1)
  intro S
  have top : IsGreatest S C := ⟨by simp [S],by simp [upperBounds,S,a,b]⟩
  refine ⟨top,fun T => ?_⟩
  simp only [S,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨rfl|rfl|rfl,h⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (q (b.trans (h A (by simp) a))).elim
  · rintro (rfl|rfl)
    · exact ⟨by simp,by rintro U (rfl|rfl|rfl) h; exact Subset.rfl; contradiction; exact a⟩
    · exact ⟨by simp,by rintro U (rfl|rfl|rfl) h; contradiction; exact Subset.rfl; exact b⟩

abbrev FractionRules := @exercise_2_2_12
abbrev RationalGap := @exercise_2_2_13
abbrev LineArithmetic := @exercise_2_2_14
abbrev SeparatingRays := @exercise_2_2_15_a
abbrev SeparationEquivalence := @exercise_2_2_15_b
abbrev NestedBounds := @exercise_2_2_16_a
abbrev SeparatedBounds := @exercise_2_2_16_b
abbrev NoCutGap := @exercise_2_2_16_c
abbrev DedekindEquivalence := @exercise_2_2_16_e
abbrev DedekindEndpoint := @exercise_2_2_16_d
abbrev SumSupremum := @exercise_2_2_17_a
abbrev ProductSupremum := @exercise_2_2_17_b
abbrev NegativeSupremum := @exercise_2_2_18
abbrev PositiveRoot := @exercise_2_2_19_a
abbrev MultiplicativeRoot := @exercise_2_2_19_b
abbrev FractionalPower := @exercise_2_2_19_c
abbrev NegativeExponent := @exercise_2_2_19_d
abbrev RationalExponents := @exercise_2_2_19_e
abbrev NonlinearInclusion := @exercise_2_2_20_a
abbrev MaximalTriple := @exercise_2_2_20_b

end
end Zorich.MathematicalAnalysis1.Chapter02
