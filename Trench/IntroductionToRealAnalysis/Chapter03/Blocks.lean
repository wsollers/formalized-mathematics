import Trench.IntroductionToRealAnalysis.Chapter03.Weights

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology
variable {a ρ M : ℝ} {s : Set ℝ} {r : Filter ℝ} [r.NeBot] {f g : ℝ → ℝ}

private theorem charge {x y u v z : ℝ}
    (h : RI f x y) (i : RI g x y) (j : RI g u v)
    (l : ∀ t ∈ Icc x y, z ≤ g t) (w : ∀ t ∈ Icc u v, g t ≤ z)
    (d : v-u ≤ M) (p : 0 < ρ) (q : 0 < M) (k : ρ ≤ area (fun t => |f t|) x y) :
    ρ*area g u v ≤ M*area (fun t => |f t*g t|) x y := by
  have A := example_5_1_11 j.1 (max z 0)
  have b := j.mono A.1 (fun t ht => (w t ht).trans (le_max_left _ _))
  rw [A.2] at b
  have U := (exercise_5_2_15 h).1.scale (max z 0)
  have B := U.1.mono (exercise_5_2_15 (h.mul i)).1 (fun t ht => by
    rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left
      (max_le ((l t ht).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _))
  rw [U.2] at B
  have t := (mul_le_mul_of_nonneg_left k (le_max_right z 0)).trans B
  calc
    _ ≤ ρ*(max z 0*M) := mul_le_mul_of_nonneg_left
      (b.trans (mul_le_mul_of_nonneg_left d (le_max_right _ _))) p.le
    _ = M*(max z 0*ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t q.le

theorem theorem_3_4_12 (E : RightEnd a s r) (h : LocalOn f s)
    (m : MonotoneOn g s ∨ AntitoneOn g s) (t : Tendsto (area g a) r atTop)
    (p : 0 < ρ) (x : ℕ → ℝ) (l : StrictMono x) (i : ∀ n, x n ∈ s)
    (w : Tendsto x atTop r) (d : ∀ n, x (n+1)-x n ≤ M)
    (k : ∀ n, ρ ≤ area (fun t => |f t|) (x n) (x (n+1))) :
    Tendsto (area (fun t => |f t*g t|) a) r atTop := by
  have j : LocalOn g s := by
    intro u hu v hv e
    rcases m with b|b
    · exact exercise_5_2_14_a e (b.mono (E.segment.out hu hv))
    exact exercise_5_2_14_b e (b.mono (E.segment.out hu hv))
  let F := fun z => |f z*g z|
  have H : LocalOn F s := local_abs (fun _ X _ Y e => (h _ X _ Y e).mul (j _ X _ Y e))
  have q : 0 < M := (sub_pos.mpr (l (Nat.lt_succ_self 0))).trans_le (d 0)
  have A (n : ℕ) := l.monotone (Nat.le_succ n)
  have B (n : ℕ) := j _ (i n) _ (i (n+1)) (A n)
  have C (n : ℕ) := h _ (i n) _ (i (n+1)) (A n)
  have D : ∃ b c : ℕ, ∀ n, ρ*area g (x (n+b)) (x (n+b+1)) ≤
      M*area F (x (n+c)) (x (n+c+1)) := by
    rcases m with m|m
    · refine ⟨0,1,fun n => charge (z := g (x (n+1))) (C (n+1)) (B (n+1)) (B n)
        (fun z hz => m (i _) (E.segment.out (i _) (i _) hz) hz.1)
        (fun z hz => m (E.segment.out (i _) (i _) hz) (i _) hz.2) (d n) p q (k _)⟩
    exact ⟨1,0,fun n => charge (z := g (x (n+1))) (C n) (B n) (B (n+1))
      (fun z hz => m (E.segment.out (i _) (i _) hz) (i _) hz.2)
      (fun z hz => m (i _) (E.segment.out (i _) (i _) hz) hz.1) (d _) p q (k _)⟩
  obtain ⟨b,c,Z⟩ := D
  have R (n : ℕ) : ρ*area g a (x (n+b))-ρ*area g a (x b) ≤
      M*area F a (x (n+c))-M*area F a (x c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n.succ+b = n+b+1 by omega,show n.succ+c = n+c+1 by omega,
        j.split E.start (i (n+b)) (i (n+b+1)),H.split E.start (i (n+c)) (i (n+c+1))]
      linarith [Z n]
  apply (theorem_3_4_5 E H (fun _ _ => abs_nonneg _)).1.2.1
  rintro ⟨K,kK⟩
  have T := t.comp (w.comp (tendsto_add_atTop_nat b))
  obtain ⟨n,hn⟩ := (T.eventually (eventually_gt_atTop
    ((M*K-M*area F a (x c)+ρ*area g a (x b))/ρ))).exists
  have y := (div_lt_iff₀ p).mp hn
  change M*K-M*area F a (x c)+ρ*area g a (x b) < area g a (x (n+b))*ρ at y
  linarith [R n,mul_le_mul_of_nonneg_left (show area F a (x (n+c)) ≤ K from
    kK ⟨_,i _,rfl⟩) q.le]
abbrev ChargeAdjacentBlocksOfBoundedLength := @theorem_3_4_12 -- 174:25-36
abbrev exercise_3_4_17_a := @theorem_3_4_12
abbrev DivergenceByIntervalMass := @exercise_3_4_17_a -- 178:16-17

end Trench.IntroductionToRealAnalysis.Chapter03
