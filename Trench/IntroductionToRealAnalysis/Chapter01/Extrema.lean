import Trench.IntroductionToRealAnalysis.Chapter01.ExtendedBounds
import Mathlib.Data.Nat.Prime.Int

/-! §1.1. Elimination of absolute values, arithmetic, and examples of endpoint tests. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set

theorem exercise_1_1_1_a (a b : ℝ) : a+b+|a-b| = 2 * max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

abbrev TwiceLarger := exercise_1_1_1_a

theorem exercise_1_1_1_b (a b : ℝ) : a+b-|a-b| = 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

abbrev TwiceSmaller := exercise_1_1_1_b

theorem exercise_1_1_1_c (a b c : ℝ) :
    a+b+2*c+|a-b|+|(a+b-2*c+|a-b|)| = 4 * max (max a b) c := by
  have h := exercise_1_1_1_a a b
  rw [show a+b-2*c+|a-b| = 2*(max a b-c) by linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [exercise_1_1_1_a (max a b) c]

abbrev FourTimesLargest := exercise_1_1_1_c

theorem exercise_1_1_1_d (a b c : ℝ) :
    a+b+2*c-|a-b|-|(a+b-2*c-|a-b|)| = 4 * min (min a b) c := by
  have h := exercise_1_1_1_b a b
  rw [show a+b-2*c-|a-b| = 2*(min a b-c) by linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [exercise_1_1_1_b (min a b) c]

abbrev FourTimesSmallest := exercise_1_1_1_d

theorem exercise_1_1_2 :
    Nonempty (Field (ZMod 2)) ∧ Fintype.card (ZMod 2) = 2 ∧
    ¬∃ R : ZMod 2 → ZMod 2 → Prop, (∀ a, ¬R a a) ∧ (∀ a b, a ≠ b → R a b ∨ R b a) ∧
      (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b c, R a b → R (a+c) (b+c)) := by
  refine ⟨⟨inferInstance⟩, ZMod.card _, ?_⟩
  rintro ⟨R,irr,total,tr,shift⟩
  rcases total 0 1 zero_ne_one with h | h
  · have g := shift 0 1 1 h
    rw [zero_add, equation_1_1_1.2.1] at g
    exact irr 0 (tr _ _ _ h g)
  · have g := shift 1 0 1 h
    rw [zero_add, equation_1_1_1.2.1] at g
    exact irr 1 (tr _ _ _ h g)

abbrev BinaryFieldOrderObstruction := exercise_1_1_2

theorem p018_l23 (m n : ℤ) (h : m^2 = 2*n^2) : 2 ∣ m ∧ 2 ∣ n := by
  have p : Prime (2 : ℤ) := Int.prime_two
  have hm : 2 ∣ m := p.dvd_of_dvd_pow (show 2 ∣ m^2 by rw [h]; exact dvd_mul_right ..)
  refine ⟨hm, ?_⟩
  obtain ⟨k,hk⟩ := hm
  rw [hk] at h
  exact p.dvd_of_dvd_pow (show 2 ∣ n^2 from ⟨k^2, by nlinarith⟩)

abbrev EvenNumeratorAndDenominator := p018_l23

theorem exercise_1_1_3 : Irrational (√2) := by
  rintro ⟨q,hq⟩
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← hq,Rat.cast_def,div_pow] at h
  have pos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have e := (div_eq_iff (pow_ne_zero 2 pos.ne')).mp h
  have eq : q.num^2 = 2*(q.den : ℤ)^2 := by exact_mod_cast e
  obtain ⟨a,b⟩ := p018_l23 _ _ eq
  have d : 2 ∣ q.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr a)
  have f : 2 ∣ q.den := Int.natCast_dvd_natCast.mp b
  exact Nat.not_coprime_of_dvd_of_dvd one_lt_two d f q.reduced

abbrev RootTwoIrrational := exercise_1_1_3

theorem exercise_1_1_4 (p : ℕ) (hp : p.Prime) : Irrational (√(p : ℝ)) := hp.irrational_sqrt

abbrev PrimeRadicalIrrational := exercise_1_1_4

def alternatingValue (n : ℕ) : ℝ := -(1/(n : ℝ)) + (1 + (-1 : ℝ)^n) * (n : ℝ)^2

theorem exercise_1_1_5_a :
    let S := alternatingValue '' Ici 1
    IsLeast S (-1) ∧ UpperEndpoint S = ⊤ ∧ ¬∃ x ∈ S, (x : EReal) = ⊤ := by
  intro S
  have unit (n : ℕ) (hn : 1 ≤ n) : 1/(n : ℝ) ≤ 1 :=
    (div_le_iff₀ (by exact_mod_cast (show 0 < n from hn))).mpr (by
      rw [one_mul]; exact_mod_cast hn)
  refine ⟨⟨⟨1,mem_Ici.mpr le_rfl,by norm_num [alternatingValue]⟩, ?_⟩, if_neg ?_, ?_⟩
  · rintro _ ⟨n,hn,rfl⟩
    have h : 0 ≤ 1 + (-1 : ℝ)^n := by
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]; norm_num
    unfold alternatingValue
    linarith [unit n hn, mul_nonneg h (sq_nonneg (n : ℝ))]
  · rintro ⟨b,hb⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (max b 1)
    obtain ⟨hbk,hk1⟩ := max_lt_iff.mp hk
    have hkn : 1 < k := by exact_mod_cast hk1
    have hk2 : 1 ≤ 2*k := by omega
    have h := hb (mem_image_of_mem alternatingValue (show 2*k ∈ Ici 1 from hk2))
    unfold alternatingValue at h
    rw [Even.neg_one_pow (even_two_mul k)] at h
    have t := unit _ hk2
    push_cast at h t
    nlinarith
  · rintro ⟨x,_,hx⟩
    exact EReal.coe_ne_top _ hx

abbrev AlternatingSetExtrema := exercise_1_1_5_a

def MissesBoth (S : Set ℝ) (l u : ℝ) : Prop :=
  IsGLB S l ∧ IsLUB S u ∧ l ∉ S ∧ u ∉ S

private theorem openEnds (l u : ℝ) (h : l < u) : MissesBoth (Ioo l u) l u :=
  ⟨isGLB_Ioo h, isLUB_Ioo h, fun hx => lt_irrefl _ hx.1, fun hx => lt_irrefl _ hx.2⟩

theorem exercise_1_1_5_b : MissesBoth {x : ℝ | x^2 < 9} (-3) 3 := by
  have e : {x : ℝ | x^2 < 9} = Ioo (-3) 3 := by
    ext x
    change x^2 < 9 ↔ -3 < x ∧ x < 3
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h,k⟩; nlinarith
  rw [e]
  exact openEnds _ _ (by norm_num)

abbrev StrictQuadraticExtrema := exercise_1_1_5_b

private theorem sevenBounds (x : ℝ) : x^2 ≤ 7 ↔ -√7 ≤ x ∧ x ≤ √7 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have k := Real.sqrt_nonneg (7 : ℝ)
  constructor
  · intro hx; constructor <;> nlinarith
  · rintro ⟨l,u⟩; nlinarith

theorem exercise_1_1_5_c :
    IsLeast {x : ℝ | x^2 ≤ 7} (-√7) ∧ IsGreatest {x : ℝ | x^2 ≤ 7} (√7) := by
  have e : {x : ℝ | x^2 ≤ 7} = Icc (-√7) (√7) := Set.ext sevenBounds
  rw [e]
  have h : -√(7 : ℝ) ≤ √7 := by linarith [Real.sqrt_nonneg (7 : ℝ)]
  exact ⟨isLeast_Icc h,isGreatest_Icc h⟩

abbrev ClosedQuadraticExtrema := exercise_1_1_5_c

theorem exercise_1_1_5_d : MissesBoth {x : ℝ | |2*x+1| < 5} (-3) 2 := by
  have e : {x : ℝ | |2*x+1| < 5} = Ioo (-3) 2 := by
    ext x
    simp only [mem_setOf_eq, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [e]
  exact openEnds _ _ (by norm_num)

abbrev LinearBandExtrema := exercise_1_1_5_d

theorem exercise_1_1_5_e : MissesBoth {x : ℝ | 1/2 < (x^2+1)⁻¹} (-1) 1 := by
  have e : {x : ℝ | 1/2 < (x^2+1)⁻¹} = Ioo (-1) 1 := by
    ext x
    rw [mem_setOf_eq, ← one_div, lt_div_iff₀ (by positivity : 0 < x^2+1), mem_Ioo]
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h,k⟩; nlinarith
  rw [e]
  exact openEnds _ _ (by norm_num)

abbrev ReciprocalExtrema := exercise_1_1_5_e

theorem exercise_1_1_5_f :
    MissesBoth (range ((↑) : ℚ → ℝ) ∩ {x | x^2 ≤ 7}) (-√7) (√7) := by
  have hi : Irrational (√7) := by simpa using exercise_1_1_4 7 (by decide)
  have hp : -√(7 : ℝ) < √7 := by linarith [show (0 : ℝ) < √7 by positivity]
  refine ⟨(p016_l16 ..).2.2.mpr ⟨fun x hx => ((sevenBounds x).mp hx.2).1, ?_⟩,
    (p012_l61 ..).mpr ⟨fun x hx => ((sevenBounds x).mp hx.2).2, ?_⟩,
    fun h => hi.neg h.1, fun h => hi h.1⟩
  · intro b hb
    obtain ⟨x,hx,l,u⟩ := theorem_1_1_6.exists_between (lt_min hb hp)
    exact ⟨x,⟨hx,(sevenBounds x).mpr ⟨l.le,(lt_min_iff.mp u).2.le⟩⟩,(lt_min_iff.mp u).1⟩
  · intro b hb
    obtain ⟨x,hx,l,u⟩ := theorem_1_1_6.exists_between (max_lt hb hp)
    exact ⟨x,⟨hx,(sevenBounds x).mpr ⟨(max_lt_iff.mp l).2.le,u.le⟩⟩,(max_lt_iff.mp l).1⟩

abbrev RationalQuadraticExtrema := exercise_1_1_5_f

end

end Trench.IntroductionToRealAnalysis.Chapter01
