import Lebl.BasicAnalysis1.Chapter06.Convergence

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02
open scoped Topology
variable {α : Type*} {S T : Set α} {F : ℕ → α → ℝ} {f g : α → ℝ} {B : ℝ}

def Bound (S : Set α) (f : α → ℝ) := ∃ M : ℝ, ∀ x ∈ S, |f x| ≤ M
def definition_6_1_9 (S : Set α) (f : α → ℝ) := sSup (insert 0 ((fun x => |f x|) '' S))
abbrev UniformNorm := @definition_6_1_9
abbrev supN (S : Set α) (f : α → ℝ) := definition_6_1_9 S f

theorem normBdd (h : Bound S f) : BddAbove (insert 0 ((fun x => |f x|) '' S)) := by
  obtain ⟨M,t⟩ := h
  refine ⟨max 0 M,?_⟩
  rintro y (rfl|⟨x,hx,rfl⟩)
  · exact le_max_left ..
  · exact (t x hx).trans (le_max_right ..)
theorem p230_l29 (h : Bound S f) : 0 ≤ supN S f :=
  le_csSup (normBdd h) (mem_insert _ _)
abbrev UniformNormNonnegative := @p230_l29
abbrev normNonneg := @p230_l29
theorem leNorm (h : Bound S f) {x : α} (hx : x ∈ S) : |f x| ≤ supN S f :=
  le_csSup (normBdd h) (Or.inr ⟨x,hx,rfl⟩)
theorem normLe (h : 0 ≤ B) (t : ∀ x ∈ S, |f x| ≤ B) : supN S f ≤ B := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro y (rfl|⟨x,hx,rfl⟩)
  · exact h
  · exact t x hx

theorem p231_l03 (h : Bound S f) (i : T ⊆ S) (t : T.Nonempty) :
    IsLUB ((fun x => |f x|) '' T) (supN T f) ∧ supN T f ≤ supN S f := by
  obtain ⟨x,hx⟩ := t
  have k : Bound T f := ⟨_,fun y hy => leNorm h (i hy)⟩
  refine ⟨⟨?_,fun b w => normLe ((abs_nonneg _).trans (w ⟨x,hx,rfl⟩))
    fun y hy => w ⟨y,hy,rfl⟩⟩,normLe (normNonneg h) fun y hy => leNorm h (i hy)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact leNorm k hy
abbrev RestrictionSupremum := @p231_l03

theorem Bound.sub (h : Bound S f) (k : Bound S g) : Bound S (fun x => f x-g x) := by
  obtain ⟨M,i⟩ := h
  obtain ⟨N,j⟩ := k
  exact ⟨M+N,fun x hx => (abs_sub _ _).trans (add_le_add (i x hx) (j x hx))⟩

theorem limitBound (h : ∀ n, Bound S (F n)) (t : UC F f S) : Bound S f := by
  obtain ⟨n,w⟩ := p229_l35.mp t 1 one_pos
  obtain ⟨M,u⟩ := h n
  refine ⟨M+1,fun x hx => ?_⟩
  have i := w n le_rfl x hx
  rw [abs_sub_comm] at i
  simpa using (abs_add_le (f x-F n x) (F n x)).trans
    (show |f x-F n x|+|F n x| ≤ M+1 by linarith [u x hx])

theorem proposition_6_1_10 (h : ∀ n, Bound S (F n)) :
    UC F f S ↔ Bound S f ∧ Lim (fun n => supN S (fun x => F n x-f x)) 0 := by
  constructor
  · intro u
    have b := limitBound h u
    refine ⟨b,definition_2_1_2.mpr fun ε he => ?_⟩
    obtain ⟨N,t⟩ := p229_l35.mp u _ (half_pos he)
    refine ⟨N,fun n hn => ?_⟩
    rw [sub_zero,abs_of_nonneg (normNonneg ((h n).sub b))]
    exact (normLe (half_pos he).le (fun x hx => (t n hn x hx).le)).trans_lt (half_lt_self he)
  · rintro ⟨b,u⟩
    exact uniformMajorant u fun n _ hx => leNorm ((h n).sub b) hx
abbrev ConvergenceInNorm := @proposition_6_1_10

def ripple (n : ℕ) (x : ℝ) := (idx n*x+Real.sin (idx n*x^2))/idx n
theorem example_6_1_11 :
    UC ripple id (Icc 0 1) ∧ ∀ n, supN (Icc 0 1) (fun x => ripple n x-x) ≤ reciprocal n := by
  have w (n : ℕ) (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : |ripple n x-x| ≤ reciprocal n := by
    have hn := idxPos n
    rw [show ripple n x-x = Real.sin (idx n*x^2)/idx n by
      unfold ripple; field_simp; ring,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hn.le
  exact ⟨uniformMajorant example_2_1_4 w,fun n => normLe (one_div_pos.mpr (idxPos n)).le (w n)⟩
abbrev OscillatoryIdentityError := example_6_1_11

def definition_6_1_12 (F : ℕ → α → ℝ) (S : Set α) := ∀ ε : ℝ, 0 < ε →
  ∃ N, ∀ m ≥ N, ∀ k ≥ N, supN S (fun x => F m x-F k x) < ε
abbrev NormCauchy := @definition_6_1_12

theorem p231_l95 (b : ∀ n, Bound S (F n)) (h : definition_6_1_12 F S) :
    ∀ x ∈ S, CauchySeq (fun n => F n x) := by
  intro x hx
  refine definition_2_4_1.mpr fun ε he => ?_
  obtain ⟨N,t⟩ := h ε he
  exact ⟨N,fun m hm n hn => (leNorm ((b m).sub (b n)) hx).trans_lt (t m hm n hn)⟩
abbrev CauchyAtEachPoint := @p231_l95

theorem proposition_6_1_13 (b : ∀ n, Bound S (F n)) :
    definition_6_1_12 F S ↔ ∃ f, UC F f S := by
  constructor
  · intro h
    have e : ∀ x, ∃ z, x ∈ S → Lim (fun n => F n x) z := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨z,hz⟩ := theorem_2_4_5.mp (p231_l95 b h x hx)
        exact ⟨z,fun _ => hz⟩
      · exact ⟨0,fun j => (hx j).elim⟩
    choose f hf using e
    refine ⟨f,p229_l35.mpr fun ε he => ?_⟩
    obtain ⟨N,t⟩ := h _ (half_pos he)
    refine ⟨N,fun m hm x hx => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    apply le_of_tendsto (tendsto_const_nhds.sub (hf x hx)).abs
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (leNorm ((b m).sub (b n)) hx).trans (t m hm n hn).le
  · rintro ⟨f,h⟩ ε he
    obtain ⟨N,t⟩ := p229_l35.mp h (ε/4) (by positivity)
    refine ⟨N,fun m hm k hk => lt_of_le_of_lt (normLe (half_pos he).le ?_) (half_lt_self he)⟩
    intro x hx
    have w := abs_sub_le (F m x) (f x) (F k x)
    rw [abs_sub_comm (f x)] at w
    linarith [t m hm x hx,t k hk x hx]
abbrev UniformCompleteness := @proposition_6_1_13

theorem exercise_6_1_1 (h : Bound S f) (k : Bound S g) :
    supN S (fun x => f x+g x) ≤ supN S f+supN S g :=
  normLe (add_nonneg (normNonneg h) (normNonneg k)) fun _ hx =>
    (abs_add_le _ _).trans (add_le_add (leNorm h hx) (leNorm k hx))
abbrev UniformTriangle := @exercise_6_1_1

theorem exercise_6_1_12 (t : UC F f S) (h : Bound S f) : ∃ N, ∀ n ≥ N, Bound S (F n) := by
  obtain ⟨N,k⟩ := p229_l35.mp t 1 one_pos
  obtain ⟨M,w⟩ := h
  refine ⟨N,fun n hn => ⟨1+M,fun x hx => ?_⟩⟩
  simpa using (abs_add_le (F n x-f x) (f x)).trans (add_le_add (k n hn x hx).le (w x hx))
abbrev EventuallyBoundedTerms := @exercise_6_1_12

theorem exercise_6_1_13 (t : PW F f S) (h : ∀ n, ∀ x ∈ S, |F n x| ≤ B) :
    ∀ x ∈ S, |f x| ≤ B :=
  fun x hx => le_of_tendsto (t x hx).abs (Eventually.of_forall fun n => h n x hx)
abbrev CommonBoundPassesToLimit := @exercise_6_1_13

end Lebl.BasicAnalysis1.Chapter06
