import Tao.Analysis2.Chapter05.PeriodicFunctions

/-! PDF 108–109. The greatest integer below a real number gives
the required fractional part. Translate the construction to an
arbitrary half-open interval of length one. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set

theorem exercise_5_1_1_hint (x : ℝ) :
    IsGreatest {k : ℤ | (k:ℝ) ≤ x} ⌊x⌋ ∧ ⌊x⌋ = sSup {k : ℤ | (k:ℝ) ≤ x} := by
  have h : IsGreatest {k : ℤ | (k:ℝ) ≤ x} ⌊x⌋ :=
    ⟨Int.floor_le x,fun _ h => Int.le_floor.mpr h⟩
  exact ⟨h,h.csSup_eq.symm⟩

abbrev GreatestIntegerBelow := exercise_5_1_1_hint

theorem exercise_5_1_1 (x : ℝ) :
    ∃! p : ℤ × ℝ, p.2 ∈ Ico (0:ℝ) 1 ∧ x = p.1 + p.2 := by
  let k := sSup {k : ℤ | (k:ℝ) ≤ x}
  have hk : k = ⌊x⌋ := (exercise_5_1_1_hint x).2.symm
  refine ⟨(k,x-k),⟨⟨sub_nonneg.mpr (by rw [hk]; exact Int.floor_le _),?_⟩,
    (show x = k + (x-k) by ring)⟩,?_⟩
  · change x-k < 1
    rw [hk]
    linarith [Int.lt_floor_add_one x]
  · rintro ⟨j,y⟩ ⟨⟨hy,hy'⟩,he⟩
    change x = j + y at he
    change 0 ≤ y at hy
    change y < 1 at hy'
    have hj : ⌊x⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    rw [hk,hj]
    exact Prod.ext rfl (show y = x-j by linarith)

abbrev UniqueIntegerAndFractionalParts := exercise_5_1_1

def squareWave (x : ℝ) : ℂ := if Int.fract x < 1/2 then 1 else 0

theorem example_5_1_4_square :
    Periodic 1 squareWave ∧
    ∀ n : ℤ, (∀ x ∈ Ico (n:ℝ) (n+1/2:ℝ), squareWave x = 1) ∧
      (∀ x ∈ Ico (n+1/2:ℝ) (n+1:ℝ), squareWave x = 0) := by
  refine ⟨⟨zero_lt_one,fun x => by rw [squareWave,Int.fract_add_one]; rfl⟩,fun n => ?_⟩
  constructor
  · rintro x ⟨hl,hr⟩
    rw [squareWave,Int.fract,(Int.floor_eq_iff (z := n)).mpr ⟨hl,by linarith⟩,if_pos (by linarith)]
  · rintro x ⟨hl,hr⟩
    rw [squareWave,Int.fract,(Int.floor_eq_iff (z := n)).mpr ⟨by linarith,hr⟩,if_neg (by linarith)]

abbrev SquareWaveOnHalfPeriods := example_5_1_4_square

def periodicExtension (a : ℝ) (g : ℝ → ℂ) (x : ℝ) := g (a + Int.fract (x-a))

theorem p109_l07 (a : ℝ) (g : ℝ → ℂ) :
    Periodic 1 (periodicExtension a g) ∧ EqOn (periodicExtension a g) g (Ico a (a+1)) := by
  constructor
  · refine ⟨zero_lt_one,fun x => ?_⟩
    unfold periodicExtension
    rw [show x+1-a = x-a+1 by ring,Int.fract_add_one]
  · rintro x ⟨hl,hr⟩
    rw [periodicExtension,Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hl,by linarith⟩,show a+(x-a)=x by ring]

abbrev ExtendFromHalfOpenPeriod := p109_l07

theorem p109_l09 (a : ℝ) {f : ℝ → ℂ} (hf : Periodic 1 f) (x : ℝ) :
    ∃ y ∈ Ico a (a+1), f x = f y := by
  refine ⟨a + Int.fract (x-a),⟨le_add_of_nonneg_right (Int.fract_nonneg _),
    add_lt_add_right (Int.fract_lt_one _) _⟩,?_⟩
  have h := p108_l29 hf ⌊x-a⌋ (a + Int.fract (x-a))
  rwa [add_assoc,Int.fract_add_floor,show a+(x-a)=x by ring] at h

abbrev ReduceToHalfOpenPeriod := @p109_l09

theorem p108_l40 (a : ℝ) {f g : ℝ → ℂ} (hf : Periodic 1 f) (hg : Periodic 1 g)
    (he : EqOn f g (Ico a (a+1))) : f = g := by
  funext x
  let y := a + Int.fract (x-a)
  have hy : y ∈ Ico a (a+1) :=
    ⟨le_add_of_nonneg_right (Int.fract_nonneg _),add_lt_add_right (Int.fract_lt_one _) _⟩
  have hx : x = y + ⌊x-a⌋ := by
    unfold y
    rw [add_assoc,Int.fract_add_floor,show a+(x-a)=x by ring]
  exact (congrArg f hx).trans ((p108_l29 hf _ y).trans
    ((he hy).trans ((p108_l29 hg _ y).symm.trans (congrArg g hx.symm))))

abbrev ValuesOnOnePeriodDetermineFunction := @p108_l40

end

end Tao.Analysis2.Chapter05
