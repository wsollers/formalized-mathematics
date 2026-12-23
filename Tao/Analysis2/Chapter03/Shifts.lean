import Tao.Analysis2.Chapter03.Pointwise
import Tao.Analysis2.Chapter02.UniformContinuity

/-! Exercises 3.2.1, 3.2.3 and 3.2.4 (PDF 59–60). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology

variable {X Y : Type*} {ρ : Y → Y → ℝ} {F : ℕ → X → Y} {f : X → Y}

def shifted (g : ℝ → ℝ) (a x : ℝ) := g (x - a)

theorem exercise_3_2_1_a (g : ℝ → ℝ) :
    ContinuousIn RealDistance RealDistance g ↔
    ∀ a : ℕ → ℝ, ConvergesIn RealDistance 0 a 0 → PointwiseIn RealDistance (shifted g ∘ a) g := by
  constructor
  · intro h a ha x
    apply (theorem_2_1_4 example_1_1_4 example_1_1_4 g x).1.mp (h x) (fun n => x - a n)
    apply convergenceBridge.mpr
    simpa only [sub_zero] using (convergenceBridge.mp ha).const_sub x
  · intro h x
    apply (theorem_2_1_4 example_1_1_4 example_1_1_4 g x).1.mpr
    intro u hu
    have ht : ConvergesIn RealDistance 0 (fun n => x - u n) 0 := by
      apply convergenceBridge.mpr
      simpa only [sub_self] using (convergenceBridge.mp hu).const_sub x
    simpa only [Function.comp_def,shifted,sub_sub_cancel] using h _ ht x

abbrev ContinuityByPointwiseShifts := exercise_3_2_1_a

theorem exercise_3_2_1_b (g : ℝ → ℝ) :
    UniformIn RealDistance RealDistance g ↔
    ∀ a : ℕ → ℝ, ConvergesIn RealDistance 0 a 0 → UniformLimitIn RealDistance (shifted g ∘ a) g := by
  constructor
  · intro h a ha ε hε
    obtain ⟨δ,hδ,hb⟩ := h ε hε
    obtain ⟨N,_,ht⟩ := ha _ (half_pos hδ)
    refine ⟨N+1,by omega,fun n hn x => hb (x - a n) x ?_⟩
    simpa only [RealDistance,p016_l14,sub_zero,sub_right_comm x (a n),sub_self,zero_sub,abs_neg]
      using (ht n (by omega)).trans_lt (half_lt_self hδ)
  · intro h
    by_contra hn
    unfold UniformIn definition_2_3_4 at hn
    push Not at hn
    obtain ⟨ε,hε,hbad⟩ := hn
    choose x y hnear hfar using fun n : ℕ => hbad (1 / ((n : ℝ)+1)) (by positivity)
    have ha : ConvergesIn RealDistance 0 (fun n => y n - x n) 0 := by
      intro δ hδ
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ))
      refine ⟨N,by omega,fun n hn => ?_⟩
      simpa only [RealDistance,p016_l14,sub_zero,abs_sub_comm (y n)] using
        (hnear n).le.trans (hN n hn).le
    obtain ⟨N,_,hb⟩ := h _ ha ε hε
    apply (hfar (N+1)).not_gt
    simpa only [Function.comp_apply,shifted,sub_sub_cancel] using hb (N+1) (by omega) (y (N+1))

abbrev UniformContinuityByUniformShifts := exercise_3_2_1_b

theorem exercise_3_2_3 {G : ℕ → X → ℝ} {g : X → ℝ} {h : ℝ → ℝ}
    (hg : PointwiseIn RealDistance G g) (hh : ContinuousIn RealDistance RealDistance h) :
    PointwiseIn RealDistance (fun n => h ∘ G n) (h ∘ g) :=
  fun x => (theorem_2_1_4 example_1_1_4 example_1_1_4 h (g x)).1.mp
    (hh (g x)) (fun n => G n x) (hg x)

abbrev PointwiseContinuousComposition := @exercise_3_2_3

def BoundedMapIn (ρ : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ y, ∃ R > 0, ∀ x, ρ (f x) y < R

def UniformlyBoundedIn (ρ : Y → Y → ℝ) (F : ℕ → X → Y) : Prop :=
  ∃ y, ∃ R > 0, ∀ n : ℕ, 0 < n → ∀ x, ρ (F n x) y < R

theorem exercise_3_2_4 (hρ : MetricLaws ρ) (hF : ∀ n : ℕ, 0 < n → BoundedMapIn ρ (F n))
    (ht : UniformLimitIn ρ F f) (hf : BoundedMapIn ρ f) : UniformlyBoundedIn ρ F := by
  obtain ⟨y,R,hR,hb⟩ := hf
  have early (k : ℕ) : ∃ S > 0, ∀ n, 0 < n → n ≤ k → ∀ x, ρ (F n x) y < S := by
    induction k with
    | zero => exact ⟨1,zero_lt_one,fun n hn hn' => by omega⟩
    | succ k ih =>
      obtain ⟨S,hS,hk⟩ := ih
      obtain ⟨z,T,_,hz⟩ := hF (k+1) (by omega)
      refine ⟨max S (T + ρ z y),lt_max_of_lt_left hS,fun n hn hn' x => ?_⟩
      rcases hn'.eq_or_lt with rfl|h
      · exact lt_max_of_lt_right ((hρ.triangle _ z _).trans_lt (add_lt_add_left (hz x) _))
      · exact lt_max_of_lt_left (hk n hn (by omega) x)
  obtain ⟨N,_,hN⟩ := ht 1 zero_lt_one
  obtain ⟨S,hS,hk⟩ := early N
  refine ⟨y,max S (1+R),lt_max_of_lt_left hS,fun n hn x => ?_⟩
  rcases le_or_gt n N with h|h
  · exact lt_max_of_lt_left (hk n hn h x)
  · exact lt_max_of_lt_right ((hρ.triangle _ (f x) _).trans_lt (add_lt_add (hN n h x) (hb x)))

abbrev CommonBoundFromUniformLimit := @exercise_3_2_4

end

end Tao.Analysis2.Chapter03
