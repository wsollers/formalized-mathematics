import Zorich.MathematicalAnalysis1.Chapter03.Series
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.Fintype.Pigeonhole

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set

def remDigit (q : ℕ) (x : ℝ) (n : ℕ) := Int.fract ((q:ℝ)^n*x)
def streamDigit (q : ℕ) (x : ℝ) (n : ℕ) := ⌊(q:ℝ)*remDigit q x n⌋
def repeats {α : Type*} (u : ℕ → α) := ∃ i j : ℕ, i < j ∧ ∀ k, u (i+k) = u (j+k)

lemma digitStep (q : ℕ) (x : ℝ) (n : ℕ) :
    remDigit q x (n+1) = (q:ℝ)*remDigit q x n-streamDigit q x n := by
  change Int.fract ((q:ℝ)^(n+1)*x) = Int.fract ((q:ℝ)*remDigit q x n)
  have h : (q:ℝ)*remDigit q x n = (q:ℝ)^(n+1)*x-
      ((q*⌊(q:ℝ)^n*x⌋:ℤ):ℝ) := by
    unfold remDigit Int.fract
    push_cast; ring
  rw [h,Int.fract_sub_intCast]

lemma digitRange (q : ℕ) (h : 1 < q) (x : ℝ) (n : ℕ) :
    streamDigit q x n ∈ Ico (0:ℤ) q := by
  have l : 0 ≤ remDigit q x n := Int.fract_nonneg _
  have u : remDigit q x n < 1 := Int.fract_lt_one _
  refine ⟨Int.floor_nonneg.mpr (by positivity),Int.floor_lt.mpr ?_⟩
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) u

lemma periodicRemainder (q : ℕ) (h : 1 < q) (x : ℝ) :
    repeats (streamDigit q x) ↔ ∃ i j, i < j ∧ remDigit q x i = remDigit q x j := by
  constructor
  · rintro ⟨i,j,ij,t⟩
    refine ⟨i,j,ij,?_⟩
    have k (n : ℕ) : remDigit q x (i+n)-remDigit q x (j+n) =
        (q:ℝ)^n*(remDigit q x i-remDigit q x j) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← Nat.add_assoc,← Nat.add_assoc j,digitStep,digitStep q x (j+n),t n,
          sub_sub_sub_cancel_right,← mul_sub,ih,pow_succ',mul_assoc]
    by_contra d
    have p := abs_pos.mpr (sub_ne_zero.mpr d)
    obtain ⟨n,b⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast h : 1 < (q:ℝ))).eventually
      (eventually_gt_atTop (1/|remDigit q x i-remDigit q x j|))).exists
    rw [div_lt_iff₀ p,← abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ _) n),
      ← abs_mul,← k n] at b
    have s (m) : remDigit q x m ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    exact b.not_ge (abs_le.mpr ⟨by linarith [(s (i+n)).1,(s (j+n)).2],
      by linarith [(s (i+n)).2,(s (j+n)).1]⟩)
  · rintro ⟨i,j,ij,t⟩
    have k (n) : remDigit q x (i+n) = remDigit q x (j+n) := by
      induction n with
      | zero => exact t
      | succ n ih =>
        rw [← Nat.add_assoc,← Nat.add_assoc j,digitStep,digitStep q x (j+n)]
        simp [streamDigit,ih]
    exact ⟨i,j,ij,fun n => by simp [streamDigit,k n]⟩

-- 124:58-60 exercise PeriodicRadix | Integer digits and the sign are finite; tails use successive fractional remainders.
theorem exercise_3_1_1 (q : ℕ) (hq : 1 < q) (x : ℝ) :
    (∃ r : ℚ, (r:ℝ) = x) ↔ repeats (streamDigit q x) := by
  rw [periodicRemainder q hq]
  constructor
  · rintro ⟨r,rfl⟩
    let f (n : ℕ) := ((q:ℤ)^n*r.num) % r.den
    have h (n) : f n ∈ Ico (0:ℤ) r.den := ⟨Int.emod_nonneg _ (by exact_mod_cast r.den_ne_zero),
      Int.emod_lt_of_pos _ (by exact_mod_cast r.den_pos)⟩
    obtain ⟨i,j,e,t⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n => (⟨f n,h n⟩ : ↥(Ico (0:ℤ) r.den)))
    have u (n) : remDigit q (r:ℝ) n = (f n:ℝ)/r.den := by
      rw [remDigit,Rat.cast_def,← mul_div_assoc,show (q:ℝ)^n*r.num =
        ((↑q^n*r.num:ℤ):ℝ) by push_cast; rfl,Int.fract_div_intCast_eq_div_intCast_mod]
    have v : remDigit q (r:ℝ) i = remDigit q (r:ℝ) j := by
      rw [u,u,show f i = f j from congrArg Subtype.val t]
    rcases e.lt_or_gt with k|k
    · exact ⟨i,j,k,v⟩
    · exact ⟨j,i,k,v.symm⟩
  · rintro ⟨i,j,h,t⟩
    refine ⟨(⌊(q:ℝ)^j*x⌋-⌊(q:ℝ)^i*x⌋ : ℚ)/((q:ℚ)^j-q^i),?_⟩
    push_cast
    rw [div_eq_iff (sub_pos.mpr (pow_lt_pow_right₀ (by exact_mod_cast hq : 1 < (q:ℝ)) h)).ne']
    unfold remDigit Int.fract at t
    linarith

-- 124:61-63 exercise BouncingBall | First fall, then paired rising and falling flights with geometric heights and square-root times.
theorem exercise_3_1_2 {h q g : ℝ} (hh : 0 < h) (hg : 0 < g) (l : 0 < q) (u : q < 1) :
    let T := Real.sqrt (2*h/g)
    sums (fun n => 2*h*q^(n+1)) (h*(1+q)/(1-q)-h) ∧
    sums (fun n => 2*T*(Real.sqrt q)^(n+1)) (T*(1+Real.sqrt q)/(1-Real.sqrt q)-T) ∧
    ∀ n : ℕ, Real.sqrt (2*(h*q^n)/g) = T*(Real.sqrt q)^n := by
  have geom (a r : ℝ) (p : 0 ≤ r) (k : r < 1) :
      sums (fun n => 2*a*r^(n+1)) (a*(1+r)/(1-r)-a) := by
    have z := (hasSum_geometric_of_lt_one p k).mul_left (2*a*r)
    rw [show a*(1+r)/(1-r)-a = 2*a*r*(1-r)⁻¹ by
      have := sub_pos.mpr k; field_simp; ring]
    exact z.tendsto_sum_nat.congr fun n => Finset.sum_congr rfl fun i _ => by dsimp only; rw [pow_succ]; ring
  refine ⟨geom h q l.le u,geom _ _ (Real.sqrt_nonneg _)
    ((Real.sqrt_lt' one_pos).mpr (by simpa using u)),fun n => ?_⟩
  rw [show 2*(h*q^n)/g = (2*h/g)*q^n by ring,Real.sqrt_mul (by positivity)]
  have e : Real.sqrt (q^n) = Real.sqrt q ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [e]

-- 124:61-63 claim FlightTotals | Include the first fall exactly once in both prefix limits.
theorem p124_l61 {h q g : ℝ} (hh : 0 < h) (hg : 0 < g) (l : 0 < q) (u : q < 1) :
    let T := Real.sqrt (2*h/g)
    Tendsto (fun n => h+part (fun i => 2*h*q^(i+1)) n) atTop (𝓝 (h*(1+q)/(1-q))) ∧
    Tendsto (fun n => T+part (fun i => 2*T*(Real.sqrt q)^(i+1)) n)
      atTop (𝓝 (T*(1+Real.sqrt q)/(1-Real.sqrt q))) := by
  obtain ⟨d,t,_⟩ := exercise_3_1_2 hh hg l u
  exact ⟨by simpa using (Tendsto.const_add h d),
    by simpa using (Tendsto.const_add (Real.sqrt (2*h/g)) t)⟩

abbrev FlightTotals := @p124_l61

-- 124:64-66 exercise RadianOrbit | Choose the marked point as angular origin; every point is an accumulation point.
theorem exercise_3_1_3 (z : AddCircle (2*Real.pi)) :
    AccPt z (𝓟 (range (fun n : ℤ => n • ((1:ℝ) : AddCircle (2*Real.pi))))) := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  have h : Irrational (1/(2*Real.pi)) := by
    rw [one_div]; exact (by simpa using irrational_pi.natCast_mul (by decide : (2:ℕ) ≠ 0) :
      Irrational (2*Real.pi)).inv
  have d := AddCircle.denseRange_zsmul_coe_iff.mpr h
  rw [accPt_iff_nhds]
  intro U hu
  obtain ⟨V,s,o,m⟩ := mem_nhds_iff.mp hu
  have w : (V \ {z}).Nonempty := by
    by_contra empty
    have eq : V = {z} := Subset.antisymm (fun x hx => by
      by_contra e
      exact empty ⟨x, hx, e⟩) (singleton_subset_iff.mpr m)
    have all := IsClopen.eq_univ (s := {z}) ⟨isClosed_singleton, eq ▸ o⟩ (singleton_nonempty z)
    letI : Nontrivial (AddCircle (2*Real.pi)) := by
      refine ⟨⟨((2*Real.pi / (2:ℕ) : ℝ) : AddCircle (2*Real.pi)), 0, ?_⟩⟩
      intro eq
      have order := AddCircle.addOrderOf_period_div (p := 2*Real.pi) (show 0 < (2:ℕ) by decide)
      rw [eq] at order
      norm_num at order
    obtain ⟨y, hy⟩ := exists_ne z
    exact hy (show y ∈ ({z} : Set _) by rw [all]; trivial)
  obtain ⟨y,hy,ky⟩ := dense_iff_inter_open.mp d _ (o.sdiff isClosed_singleton) w
  exact ⟨y,⟨s hy.1,ky⟩,hy.2⟩

abbrev PeriodicRadix := @exercise_3_1_1
abbrev BouncingBall := @exercise_3_1_2
abbrev RadianOrbit := @exercise_3_1_3

end
end Zorich.MathematicalAnalysis1.Chapter03
