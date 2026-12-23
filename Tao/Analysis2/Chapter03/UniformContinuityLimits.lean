import Tao.Analysis2.Chapter03.Pointwise
import Tao.Analysis2.Chapter03.LimitTests

/-! §3.3. Continuity and interchange of limits by uniform approximation (PDF 60–62). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set

variable {X Y : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ}
  {F : ℕ → X → Y} {f : X → Y} {x : X} {E : Set X}

theorem threeErrors (hρ : MetricLaws ρ) (a b c z : Y) :
    ρ a z ≤ ρ a b + ρ b c + ρ c z :=
  (hρ.triangle a c z).trans (add_le_add_left (hρ.triangle a b c) _)

theorem theorem_3_3_1 (hρ : MetricLaws ρ) (ht : UniformLimitIn ρ F f)
    (hc : ∀ n : ℕ, 0 < n → ContinuousAtIn d ρ (F n) x) : ContinuousAtIn d ρ f x := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨N,hN,hb⟩ := ht _ he
  obtain ⟨δ,hδ,hm⟩ := hc (N+1) (by omega) _ he
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have h (t : X) := hb (N+1) (by omega) t
  have h' := threeErrors hρ (f y) (F (N+1) y) (F (N+1) x) (f x)
  rw [hρ.symm (f y) (F (N+1) y)] at h'
  linarith [h x,h y,hm y hy]

abbrev UniformLimitContinuousAt := @theorem_3_3_1
abbrev exercise_3_3_1 := @theorem_3_3_1
abbrev VerifyUniformLimitContinuity := @exercise_3_3_1

theorem corollary_3_3_2 (hρ : MetricLaws ρ) (ht : UniformLimitIn ρ F f)
    (hc : ∀ n : ℕ, 0 < n → ContinuousIn d ρ (F n)) : ContinuousIn d ρ f :=
  fun _ => theorem_3_3_1 hρ ht fun n hn => hc n hn _

abbrev UniformLimitContinuous := @corollary_3_3_2

theorem proposition_3_3_3 (hρ : MetricLaws ρ) (hy : CompleteIn ρ)
    {G : ℕ → E → Y} {g : E → Y} (ht : UniformLimitIn ρ G g)
    (ha : x ∈ ClosureOf d E) (hl : ∀ n : ℕ, 0 < n → ∃ y, LimitIn d ρ E (G n) x y) :
    ∃ (u : ℕ → Y) (L : Y), (∀ n, 0 < n → LimitIn d ρ E (G n) x (u n)) ∧
      ConvergesIn ρ 1 u L ∧ LimitIn d ρ E g x L := by
  choose v hv using hl
  let u (n : ℕ) := v (max n 1) (by omega)
  have hu (n : ℕ) (hn : 0 < n) : LimitIn d ρ E (G n) x (u n) := by
    have he : max n 1 = n := max_eq_left hn
    simpa only [u,he] using hv n hn
  have hC : CauchyIn ρ u := by
    intro ε hε
    have he : 0 < ε / 4 := by positivity
    obtain ⟨N,hN,hb⟩ := ht _ he
    refine ⟨N+1,fun j hj k hk => ?_⟩
    obtain ⟨δ,hδ,hm⟩ := (hu j (by omega)).2 _ he
    obtain ⟨η,hη,hn⟩ := (hu k (by omega)).2 _ he
    obtain ⟨t,ht',hE⟩ := ha _ (lt_min hδ hη)
    obtain ⟨htδ,htη⟩ := lt_min_iff.mp (show d t x < min δ η from ht')
    let s : E := ⟨t,hE⟩
    have hj' := hm s htδ
    have hk' := hn s htη
    have huj := hb j (by omega) s
    have huk := hb k (by omega) s
    have h₁ := threeErrors hρ (u j) (G j s) (g s) (u k)
    have h₂ := hρ.triangle (g s) (G k s) (u k)
    rw [hρ.symm (u j) (G j s)] at h₁
    rw [hρ.symm (g s) (G k s)] at h₂
    linarith
  obtain ⟨L,hL⟩ := hy u hC
  have hl' : ConvergesIn ρ 1 u L := by
    intro ε hε
    obtain ⟨N,_,hb⟩ := hL ε hε
    exact ⟨N+1,by omega,fun n hn => hb n (by omega)⟩
  refine ⟨u,L,hu,hl',ha,fun ε hε => ?_⟩
  have he : 0 < ε / 3 := by positivity
  obtain ⟨N,hN,hb⟩ := ht _ he
  obtain ⟨M,_,hm⟩ := hl' _ he
  let n := M + N + 1
  obtain ⟨δ,hδ,hn⟩ := (hu n (by unfold n; omega)).2 _ he
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have h := threeErrors hρ (g s) (G n s) (u n) L
  rw [hρ.symm (g s) (G n s)] at h
  linarith [hb n (by unfold n; omega) s,hn s hs,hm n (by unfold n; omega)]

abbrev UniformInterchangeOfLimits := @proposition_3_3_3
abbrev exercise_3_3_2 := @proposition_3_3_3
abbrev VerifyUniformInterchange := @exercise_3_3_2

theorem proposition_3_3_4 (hd : MetricLaws d) (hρ : MetricLaws ρ)
    (hc : ∀ n : ℕ, 0 < n → ContinuousIn d ρ (F n)) (ht : UniformLimitIn ρ F f)
    {u : ℕ → X} (hu : ConvergesIn d 1 u x) : ConvergesIn ρ 1 (fun n => F n (u n)) (f x) := by
  intro ε hε
  obtain ⟨N,_,hb⟩ := ht _ (half_pos hε)
  have hf := corollary_3_3_2 hρ ht hc
  obtain ⟨M,_,hm⟩ := (theorem_2_1_4 hd hρ f x).1.mp (hf x) u hu _ (half_pos hε)
  refine ⟨N+M+1,by omega,fun n hn => ?_⟩
  have hh : ρ (f (u n)) (f x) ≤ ε / 2 := hm n (by omega)
  exact (hρ.triangle _ (f (u n)) _).trans (by linarith [hb n (by omega) (u n)])

abbrev UniformLimitAtMovingArguments := @proposition_3_3_4
abbrev exercise_3_3_4 := @proposition_3_3_4
abbrev VerifyMovingArguments := @exercise_3_3_4

end

end Tao.Analysis2.Chapter03
