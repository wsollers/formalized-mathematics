import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.PerfectSets

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Real

theorem helper_binary (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ d : ℕ → Fin 2, ofDigits d = x := by
  rcases hx.2.eq_or_lt with e|p
  · exact ⟨_,(ofDigits_const_last_eq_one 1).trans e.symm⟩
  exact ⟨_,ofDigits_digits (by decide : 1 < 2) ⟨hx.1,p⟩⟩
noncomputable abbrev BinaryExpansionIncludingOne := @helper_binary

def helper_ternary (d : ℕ → Fin 2) : ℕ → Fin 3 :=
  fun n => if d n = 0 then 0 else 2
noncomputable abbrev DoubleBinaryDigits := @helper_ternary

theorem helper_ternary_shift (d : ℕ → Fin 2) (k : ℕ) :
    ∃ j : ℕ, (3:ℝ)^k*ofDigits (DoubleBinaryDigits d) =
      ofDigits (fun i => DoubleBinaryDigits d (i+k)) + j • (2:ℝ) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨j,E⟩ := ih
    have A := ofDigits_eq_sum_add_ofDigits (fun i => DoubleBinaryDigits d (i+k)) 1
    norm_num [ofDigitsTerm,Nat.add_assoc] at A
    rw [pow_succ',mul_assoc,E]
    refine ⟨3*j+(d k).val,?_⟩
    have B : ((DoubleBinaryDigits d k).val:ℝ) = 2*(d k).val := by
      unfold DoubleBinaryDigits helper_ternary
      generalize d k = t
      fin_cases t <;> norm_num
    simp only [nsmul_eq_mul]
    push_cast
    simp only [← Nat.add_assoc,Nat.add_right_comm _ 1 k,Nat.add_zero] at A
    simp only [Nat.add_assoc] at A
    linarith
noncomputable abbrev TernaryShiftByEvenInteger := @helper_ternary_shift

variable {f : ℝ → ℝ}

theorem helper_read_digit (P : Function.Periodic f 2)
    (A : ∀ t ∈ Icc (0:ℝ) (1/3), f t = 0) (B : ∀ t ∈ Icc (2/3:ℝ) 1, f t = 1)
    (d : ℕ → Fin 2) (k : ℕ) :
    f (3^k*ofDigits (DoubleBinaryDigits d)) = (d k).val := by
  obtain ⟨j,E⟩ := helper_ternary_shift d k
  rw [E,P.nsmul j]
  let u := fun i => DoubleBinaryDigits d (i+k)
  have R := ofDigits_eq_sum_add_ofDigits u 1
  norm_num [ofDigitsTerm] at R
  have N := ofDigits_nonneg (fun i => u (i+1))
  have U := ofDigits_le_one (fun i => u (i+1))
  change f (ofDigits u) = _
  by_cases e : d k = 0
  · have W : u 0 = 0 := by simp [u,DoubleBinaryDigits,helper_ternary,e]
    rw [W] at R
    norm_num at R
    rw [A _ ⟨ofDigits_nonneg _,by linarith⟩,e]; simp
  have W : u 0 = 2 := by simp [u,DoubleBinaryDigits,helper_ternary,e]
  rw [W] at R
  norm_num at R
  rw [B _ ⟨by linarith,ofDigits_le_one _⟩]
  have : (d k).val = 1 := by omega
  simp [this]
noncomputable abbrev SchoenbergDigitRecovery := @helper_read_digit

def exercise_7_14_coord (f : ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  ∑' n : ℕ, f (3^(2*n+j)*t)*((2:ℝ)^(n+1))⁻¹
noncomputable abbrev SchoenbergCoordinate := @exercise_7_14_coord

theorem exercise_7_14 (C : Continuous f) (H : ∀ t, f t ∈ Icc (0:ℝ) 1)
    (P : Function.Periodic f 2)
    (A : ∀ t ∈ Icc (0:ℝ) (1/3), f t = 0) (B : ∀ t ∈ Icc (2/3:ℝ) 1, f t = 1) :
    let Φ := fun t => (SchoenbergCoordinate f 1 t,SchoenbergCoordinate f 2 t)
    let I := Icc (0:ℝ) 1
    Continuous Φ ∧ Φ '' I = I ×ˢ I ∧ Φ '' cantorSet = I ×ˢ I := by
  intro Φ I
  let M := ofDigitsTerm (fun _ => Fin.last 1)
  have Z : (∑' n, M n) = 1 := ofDigits_const_last_eq_one 1
  have S : Summable M := summable_ofDigitsTerm
  let u := fun j n (t : ℝ) => f (3^(2*n+j:ℕ)*t)*((2:ℝ)^(n+1))⁻¹
  have N (j n t) : 0 ≤ u j n t := mul_nonneg (H _).1 (by positivity)
  have K (j n t) : ‖u j n t‖ ≤ M n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (N _ _ _)]
    have D := mul_le_of_le_one_left (show 0 ≤ ((2:ℝ)^(n+1))⁻¹ by positivity)
      (H (3^(2*n+j)*t)).2
    simpa [M,ofDigitsTerm,u] using D
  have F (j) : Continuous (SchoenbergCoordinate f j) :=
    continuous_tsum (f := u j) (fun n => by unfold u; fun_prop) S (K j)
  have L (j t) : SchoenbergCoordinate f j t ∈ I := by
    have W (n) : u j n t ≤ M n := (le_abs_self _).trans (K j n t)
    exact ⟨tsum_nonneg (fun n => N j n t),((Summable.of_nonneg_of_le
      (fun n => N j n t) W S).tsum_le_tsum W S).trans_eq Z⟩
  have R : I ×ˢ I ⊆ Φ '' cantorSet := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨p,hp⟩ := helper_binary hx
    obtain ⟨q,hq⟩ := helper_binary hy
    change ofDigits p = x at hp
    change ofDigits q = y at hq
    let d := fun i : ℕ => if i%2 = 1 then p (i/2) else q ((i-2)/2)
    refine ⟨ofDigits (DoubleBinaryDigits d),ofDigits_zero_two_sequence_mem_cantorSet
      (fun n => by unfold DoubleBinaryDigits helper_ternary; split <;> decide),?_⟩
    have U (n : ℕ) : d (2*n+1) = p n := by
      unfold d; rw [if_pos (by omega),show (2*n+1)/2 = n by omega]
    have V (n : ℕ) : d (2*n+2) = q n := by
      unfold d; rw [if_neg (by omega),show (2*n+2-2)/2 = n by omega]
    apply Prod.ext
    · change SchoenbergCoordinate _ 1 _ = x
      rw [← hp]; simp [SchoenbergCoordinate,exercise_7_14_coord,helper_read_digit P A B,U]; rfl
    change SchoenbergCoordinate _ 2 _ = y
    rw [← hq]; simp [SchoenbergCoordinate,exercise_7_14_coord,helper_read_digit P A B,V]; rfl
  have W : Φ '' I ⊆ I ×ˢ I := image_subset_iff.mpr fun t _ => ⟨L _ _,L _ _⟩
  have D := image_mono (f := Φ) cantorSet_subset_unitInterval
  exact ⟨(F 1).prodMk (F 2),Subset.antisymm W (R.trans D),Subset.antisymm (D.trans W) R⟩
noncomputable abbrev SchoenbergCurve := @exercise_7_14

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
