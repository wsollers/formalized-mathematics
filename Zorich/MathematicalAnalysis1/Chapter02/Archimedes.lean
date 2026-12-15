import Zorich.MathematicalAnalysis1.Chapter02.Numbers
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Positivity

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set

-- 72:5-5 definition IrrationalReal | Complement of the rational image.
abbrev definition_2_2_5 := Irrational

-- 59:24-27 example IncommensurableDiagonal | The positive diagonal in units of the side has irrational ratio.
theorem p059_l24 (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (h : d^2 = a^2+a^2) :
    d/a = √2 ∧ Irrational (d/a) := by
  have e : d/a = √2 := by
    have s : (d/a)^2 = 2 := by rw [div_pow]; field_simp; linarith
    rw [← s, Real.sqrt_sq (by positivity)]
  exact ⟨e,e.symm ▸ irrational_sqrt_two⟩

-- 72:15-20 claim SquareCut | Separation of the positive numbers with square below and above two.
theorem p072_l15 : ∃ s : ℝ, 1 ≤ s ∧ s ≤ 2 ∧
    (∀ x : ℝ, 0 < x → x^2 < 2 → x ≤ s) ∧ (∀ y : ℝ, 0 < y → 2 < y^2 → s ≤ y) := by
  let X := {x : ℝ | 0 < x ∧ x^2 < 2}
  let Y := {y : ℝ | 0 < y ∧ 2 < y^2}
  have hx : 1 ∈ X := by norm_num [X]
  have hy : 2 ∈ Y := by norm_num [Y]
  obtain ⟨s,l,u⟩ := completeness_2_1 X Y ⟨1,hx⟩ ⟨2,hy⟩
    (fun x h y k => by nlinarith [h.1,h.2,k.1,k.2])
  exact ⟨s,l hx,u hy,fun x a b => l ⟨a,b⟩, fun x a b => u ⟨a,b⟩⟩

-- 72:21-62 claim CorrectSquareStep | The common update s+(2−s²)/(3s) stays on the original side of the square cut when not exact.
theorem p072_l21_corrected (s : ℝ) (h : 1 ≤ s) :
    let t := (2-s^2)/(3*s)
    (s^2 < 2 → 0 < t ∧ (s+t)^2 < 2) ∧ (2 < s^2 → t < 0 ∧ 0 < s+t ∧ 2 < (s+t)^2) := by
  intro t
  have hs : 0 < s := by linarith
  have e : 3*s*t = 2-s^2 := by dsimp [t]; field_simp
  have ht : -s < t ∧ t < s := by
    constructor <;> apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*s by positivity) <;> nlinarith
  constructor
  · intro hx
    have p : 0 < t := div_pos (by linarith) (by positivity)
    exact ⟨p,by nlinarith [mul_lt_mul_of_pos_right ht.2 p]⟩
  · intro hx
    have p : t < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    exact ⟨p,by linarith [ht.1],by nlinarith [mul_neg_of_pos_of_neg hs p, sq_nonneg t]⟩

-- 72:21-62 counterexample MissingSquareFactor | Both printed cancellations miss a factor s; the first strict comparison also fails at s=1.
theorem p072_l21_obstruction :
    (3 : ℝ) * ((2-(4/3)^2)/(3*(4/3))) ≠ 2-(4/3)^2 ∧
    (3 : ℝ) * ((2^2-2)/(3*2)) ≠ 2^2-2 ∧ ¬ (3 : ℝ)*(1/3) < 3*(1/3) := by norm_num

-- 72:6-69 example IrrationalSquareRoot | The cut yields the unique positive square root of two, outside the rational image.
theorem p072_l06 : ∃ s : ℝ, 0 < s ∧ s^2 = 2 ∧ Irrational s ∧
    ∀ y : ℝ, 0 < y → y^2 = 2 → y = s := by
  obtain ⟨s,hs,_,l,u⟩ := p072_l15
  obtain ⟨a,b⟩ := p072_l21_corrected s hs
  have e : s^2 = 2 := by
    rcases lt_trichotomy (s^2) 2 with h|h|h
    · obtain ⟨ht,k⟩ := a h
      linarith [l _ (by linarith) k]
    · exact h
    · obtain ⟨ht,p,k⟩ := b h
      linarith [u _ p k]
  have hp : 0 < s := by linarith
  have r : √2 = s := by rw [← e, Real.sqrt_sq hp.le]
  exact ⟨s,hp,e,r ▸ irrational_sqrt_two,fun y hy ey => by rw [← r, ← ey, Real.sqrt_sq hy.le]⟩

-- 73:4-9 definition AlgebraicDichotomy | A nonzero polynomial over the rationals or integers gives the same notion.
theorem p073_l04 (x : ℝ) : (IsAlgebraic ℤ x ↔ IsAlgebraic ℚ x) ∧
    (Transcendental ℚ x ↔ ¬ IsAlgebraic ℚ x) :=
  ⟨IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ, Iff.rfl⟩

lemma discreteMax {S : Set ℝ} (hs : S.Nonempty) (hb : BddAbove S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → x+1 ≤ y) : ∃ a, IsGreatest S a := by
  obtain ⟨s,e,_⟩ := lemma_2_1_sup S hs hb
  obtain ⟨a,ha,k,_⟩ := e.exists_between (show s-1 < s by linarith)
  refine ⟨a,ha,fun {b} hb => le_of_not_gt fun l => ?_⟩
  linarith [h a ha b hb l,e.1 hb]

-- 74:7-13 claim BoundedNaturalMaximum | 1°: the last unit below the supremum contains the maximum.
theorem arch_2_2_1 {S : Set ℝ} (h : S ⊆ definition_2_2_2)
    (hs : S.Nonempty) (hb : BddAbove S) : ∃ a, IsGreatest S a :=
  discreteMax hs hb fun _ a _ b => natural_2_2_4 (h a) (h b)

-- 74:14-16 corollary NaturalUnbounded | 2°: the successor defeats a proposed maximum.
theorem arch_2_2_2 : ¬ BddAbove definition_2_2_2 := by
  intro b
  obtain ⟨x,hx,h⟩ := arch_2_2_1 (Subset.rfl) ⟨1,memN.mpr ⟨0,by simp⟩⟩ b
  exact (natural_2_2_3 hx).1.2.not_ge (h (natural_2_2_3 hx).1.1)

lemma intGap {x y : ℝ} (hx : x ∈ range (Int.cast : ℤ → ℝ))
    (hy : y ∈ range (Int.cast : ℤ → ℝ)) (h : x < y) : x+1 ≤ y := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  have e : m < n := by exact_mod_cast h
  exact_mod_cast (show m+1 ≤ n by omega)

-- 74:17-20 corollary BoundedIntegerMaximum | 3°: integer maximum.
theorem arch_2_2_3 {S : Set ℝ} (h : S ⊆ range (Int.cast : ℤ → ℝ))
    (hs : S.Nonempty) (hb : BddAbove S) : ∃ a, IsGreatest S a :=
  discreteMax hs hb fun _ a _ b => intGap (h a) (h b)

-- 74:21-27 corollary BoundedIntegerMinimum | 4°: minimize in the first unit above the infimum.
theorem arch_2_2_4 {S : Set ℝ} (h : S ⊆ range (Int.cast : ℤ → ℝ))
    (hs : S.Nonempty) (hb : BddBelow S) : ∃ a, IsLeast S a := by
  obtain ⟨s,e,_⟩ := lemma_2_1_inf S hs hb
  obtain ⟨a,ha,_,k⟩ := e.exists_between (show s < s+1 by linarith)
  refine ⟨a,ha,fun {b} hb => le_of_not_gt fun l => ?_⟩
  linarith [intGap (h hb) (h ha) l,e.1 hb]

-- 74:28-30 corollary IntegerUnbounded | 5°: no upper or lower real bound for the integers.
theorem arch_2_2_5 :
    ¬ BddAbove (range (Int.cast : ℤ → ℝ)) ∧ ¬ BddBelow (range (Int.cast : ℤ → ℝ)) := by
  constructor <;> rintro ⟨b,h⟩
  · obtain ⟨n,hn⟩ := exists_int_gt b
    exact hn.not_ge (h ⟨n,rfl⟩)
  · obtain ⟨n,hn⟩ := exists_int_lt b
    exact hn.not_ge (h ⟨n,rfl⟩)

-- 74:32-40 theorem ArchimedeanCell | 6°: the cell index is floor of the quotient plus one, including grid points.
theorem arch_2_2_6 (x h : ℝ) (hh : 0 < h) :
    ∃! k : ℤ, ((k : ℝ)-1)*h ≤ x ∧ x < k*h := by
  have e (k : ℤ) : ((k : ℝ)-1)*h ≤ x ∧ x < k*h ↔ ⌊x/h⌋ = k-1 := by
    rw [← le_div_iff₀ hh, ← div_lt_iff₀ hh, Int.floor_eq_iff]
    simp
  exact ⟨⌊x/h⌋+1,(e _).mpr (by omega),fun k hk => by have := (e k).mp hk; omega⟩

-- 75:5-10 corollary SmallReciprocals | 7°: positive reciprocals below every tolerance.
theorem arch_2_2_7 {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, 0 < n ∧ 0 < 1/(n : ℝ) ∧ 1/(n : ℝ) < ε := by
  obtain ⟨n,k⟩ := exists_nat_gt (1/ε)
  have p : 0 < (n : ℝ) := (one_div_pos.mpr h).trans k
  exact ⟨n,by exact_mod_cast p,one_div_pos.mpr p,(div_lt_iff₀ p).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ h).mp k)⟩

-- 75:11-14 corollary NoInfinitesimal | 8°: squeeze by all reciprocal naturals.
theorem arch_2_2_8 (x : ℝ) (h : 0 ≤ x) (k : ∀ n : ℕ, 0 < n → x < 1/(n : ℝ)) : x = 0 := by
  by_contra e
  obtain ⟨n,p,_,l⟩ := arch_2_2_7 (h.lt_of_ne (Ne.symm e))
  exact (k n p).not_ge l.le

-- 75:15-32 corollary RationalDensity | 9°: rational strictly between distinct ordered reals.
theorem arch_2_2_9 {a b : ℝ} (h : a < b) : ∃ q : ℚ, a < q ∧ (q : ℝ) < b := exists_rat_btwn h

-- 75:33-36 corollary UniqueIntegerPart | 10°: integer part with the right endpoint excluded.
theorem arch_2_2_10 (x : ℝ) : ∃! k : ℤ, (k : ℝ) ≤ x ∧ x < k+1 :=
  ⟨⌊x⌋,Int.floor_eq_iff.mp rfl,fun k h => (Int.floor_eq_iff.mpr h).symm⟩

-- 75:37-39 definition FractionalPart | Floor plus fractional part in the half-open unit interval.
theorem p075_l37 (x : ℝ) : x = ⌊x⌋ + Int.fract x ∧ Int.fract x ∈ Ico (0 : ℝ) 1 :=
  ⟨(Int.floor_add_fract x).symm, Int.fract_nonneg x, Int.fract_lt_one x⟩

abbrev IrrationalReal := @definition_2_2_5
abbrev IncommensurableDiagonal := @p059_l24
abbrev SquareCut := @p072_l15
abbrev CorrectSquareStep := @p072_l21_corrected
abbrev MissingSquareFactor := @p072_l21_obstruction
abbrev IrrationalSquareRoot := @p072_l06
abbrev AlgebraicDichotomy := @p073_l04
abbrev BoundedNaturalMaximum := @arch_2_2_1
abbrev NaturalUnbounded := @arch_2_2_2
abbrev BoundedIntegerMaximum := @arch_2_2_3
abbrev BoundedIntegerMinimum := @arch_2_2_4
abbrev IntegerUnbounded := @arch_2_2_5
abbrev ArchimedeanCell := @arch_2_2_6
abbrev SmallReciprocals := @arch_2_2_7
abbrev NoInfinitesimal := @arch_2_2_8
abbrev RationalDensity := @arch_2_2_9
abbrev UniqueIntegerPart := @arch_2_2_10
abbrev FractionalPart := @p075_l37

end
end Zorich.MathematicalAnalysis1.Chapter02
