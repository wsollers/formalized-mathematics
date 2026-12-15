import Bridger.RealAnalysisConstructive.Chapter05.Comparison

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset Chapter02 Chapter04

variable {a b : ℝ} {f : ℝ → ℝ} {n : ℕ} {p x : ℕ → ℝ}

abbrev p187_l71 (f : ℝ → ℝ) (S : Set ℝ) := MonotoneOn f S
abbrev IncreasingOn := @p187_l71

theorem exercise_5_1_3_hint (P : Partition a b n p) (h : MonotoneOn f (Icc a b)) :
    Bounds f p (fun i => f (p i)) (fun i => f (p (i+1))) n ∧
    ∑ i ∈ range n, (f (p (i+1))-f (p i)) = f b-f a := by
  refine ⟨fun i k y j => ⟨h (node P k.le) (cell P k j) j.1,
    h (cell P k j) (node P k) j.2⟩,?_⟩
  simpa only [P.1,P.2.1] using sum_range_sub (fun i => f (p i)) n
abbrev IncreasingTelescoping := @exercise_5_1_3_hint

lemma increasingPanel (o : a ≤ b) (h : MonotoneOn f (Icc a b)) (s : 0 < n) :
    ∃ I ∈ IntegralFamily f a b, span I = (f b-f a)*((b-a)/n) ∧
    ∀ x, Tags (grid a b n) x n → RiemannSum f (grid a b n) x n ∈ Icc I.1 I.2 := by
  obtain ⟨P,t⟩ := p184_l39 o s
  obtain ⟨B,k⟩ := exercise_5_1_3_hint P h
  refine ⟨(_,_),⟨n,stripOf P B⟩,?_,fun _ X => p186_l04 P X B⟩
  change weighted _ (fun i => f (grid a b n (i+1))) n - weighted _ (fun i => f (grid a b n i)) n = _
  simp only [weighted,t,← sum_mul,← sub_mul,← sum_sub_distrib,k]

theorem p187_l72 (o : a ≤ b) (h : MonotoneOn f (Icc a b)) :
    Fine (IntegralFamily f a b) := by
  intro e q
  obtain ⟨n,r⟩ := exists_nat_gt (max 0 ((f b-f a)*(b-a)/e))
  have s : (0:ℝ) < n := (le_max_left _ _).trans_lt r
  obtain ⟨I,i,k,_⟩ := increasingPanel o h (by exact_mod_cast s : 0 < n)
  refine ⟨I,i,?_⟩
  rw [k,← mul_div_assoc,div_lt_iff₀ s,mul_comm e]
  exact (div_lt_iff₀ q).mp ((le_max_right _ _).trans_lt r)
abbrev IncreasingIntegralExists := @p187_l72

theorem exercise_5_1_3 (o : a ≤ b) (h : MonotoneOn f (Icc a b)) (s : 0 < n)
    (X : Tags (grid a b n) x n) :
    |area f a b-RiemannSum f (grid a b n) x n| ≤ (f b-f a)*((b-a)/n) := by
  obtain ⟨I,i,k,t⟩ := increasingPanel o h s
  have r : Common (IntegralFamily f a b) (area f a b) := by
    simp only [area,Oriented,definition_5_1_4,min_eq_left o,directSelf,sub_zero]
    unfold direct
    rw [dif_pos (p187_l72 o h)]
    exact commonValue _ _
  obtain ⟨l,u⟩ := r I i
  obtain ⟨v,w⟩ := t x X
  rw [← k,span]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev IncreasingError := @exercise_5_1_3

def four (f : ℝ → ℝ) (a b l u : ℝ) :=
  ∃ L U, Bounds f (grid a b 4) L U 4 ∧ weighted (grid a b 4) L 4 = l ∧
    weighted (grid a b 4) U 4 = u

theorem exercise_5_1_1_a : four (fun x => 3*x) 0 2 (9/2) (15/2) := by
  have P := (p184_l39 (by norm_num : (0:ℝ) ≤ 2) (by decide : 0 < 4)).1
  refine ⟨_,_,(exercise_5_1_3_hint P (f := fun x => 3*x)
    (fun _ _ _ _ t => by dsimp; linarith)).1,?_⟩
  norm_num [weighted,stepSize,grid,sum_range_succ]
abbrev LinearFourPanels := @exercise_5_1_1_a

theorem exercise_5_1_1_b : four (fun x => x^2) 0 1 (7/32) (15/32) := by
  have P := (p184_l39 (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 4)).1
  refine ⟨_,_,(exercise_5_1_3_hint P (f := fun x => x^2)
    (fun _ i _ _ t => pow_le_pow_left₀ i.1 t _)).1,?_⟩
  norm_num [weighted,stepSize,grid,sum_range_succ]
abbrev SquareFourPanels := @exercise_5_1_1_b

theorem exercise_5_1_1_c : four (fun x => x^2) (-1) 1 (1/4) (5/4) := by
  refine ⟨fun i => if i = 0 ∨ i = 3 then 1/4 else 0,
    fun i => if i = 0 ∨ i = 3 then 1 else 1/4,?_,?_⟩
  · intro i j x t
    interval_cases i <;> norm_num [grid,Set.mem_Icc] at t ⊢ <;>
      obtain ⟨l,r⟩ := t <;> constructor <;> first | apply abs_le.mpr; constructor <;> linarith | nlinarith
  · norm_num [weighted,stepSize,grid,sum_range_succ]
abbrev SymmetricFourPanels := @exercise_5_1_1_c

def midTags (p : ℕ → ℝ) (i : ℕ) := mid (p i) (p (i+1))
def midSum (f : ℝ → ℝ) (a b : ℝ) := RiemannSum f (grid a b 4) (midTags (grid a b 4)) 4

theorem p187_l57 (P : Partition a b n p) : Tags p (midTags p) n := by
  intro i k; simp only [midTags,mid,Set.mem_Icc]; constructor <;> linarith [P.2.2 i k]
abbrev ValidMidpoints := @p187_l57

theorem exercise_5_1_2_a : midSum (fun x => 3*x) 0 2 = 6 ∧
    midSum (fun x => x^2) 0 1 = 21/64 ∧ midSum (fun x => x^2) (-1) 1 = 5/8 := by
  norm_num [midSum,RiemannSum,definition_5_1_8,weighted,stepSize,grid,midTags,mid,sum_range_succ]
abbrev ThreeMidpointSums := @exercise_5_1_2_a

theorem exercise_5_1_2_b :
    area (fun x => 3*x) 0 2-midSum (fun x => 3*x) 0 2 = 0 ∧
    area (fun x => x^2) 0 1-midSum (fun x => x^2) 0 1 = 1/192 ∧
    area (fun x => x^2) (-1) 1-midSum (fun x => x^2) (-1) 1 = 1/24 := by
  obtain ⟨u,v,w⟩ := exercise_5_1_2_a
  rw [u,v,w,areaScale (by norm_num : (0:ℝ) ≤ 2) (f := fun x => x) continuousOn_id,
    exercise_5_1_4_id,exercise_5_1_4_sq,exercise_5_1_4_sq]
  norm_num
abbrev ThreeMidpointErrors := @exercise_5_1_2_b

lemma midBracket {l u : ℝ} (o : a ≤ b) (h : ContinuousOn f (Icc a b)) (F : four f a b l u) :
    area f a b-midSum f a b ∈ Icc (l-midSum f a b) (u-midSum f a b) := by
  obtain ⟨L,U,B,rfl,rfl⟩ := F
  obtain ⟨t,k⟩ := insideArea o (contUC h) (_,_) ⟨4,stripOf (p184_l39 o (by decide)).1 B⟩
  exact ⟨sub_le_sub t le_rfl,sub_le_sub k le_rfl⟩

theorem p187_l84 :
    area (fun x => 3*x) 0 2-midSum (fun x => 3*x) 0 2 ∈ Set.Icc (-3/2) (3/2) ∧
    area (fun x => x^2) 0 1-midSum (fun x => x^2) 0 1 ∈ Set.Icc (-7/64) (9/64) ∧
    area (fun x => x^2) (-1) 1-midSum (fun x => x^2) (-1) 1 ∈ Set.Icc (-3/8) (5/8) := by
  have A := midBracket (by norm_num) (by fun_prop) exercise_5_1_1_a
  have B := midBracket (by norm_num) (by fun_prop) exercise_5_1_1_b
  have C := midBracket (by norm_num) (by fun_prop) exercise_5_1_1_c
  obtain ⟨u,v,w⟩ := exercise_5_1_2_a
  norm_num [u,v,w] at A B C ⊢
  exact ⟨A,B,C⟩
abbrev EndpointErrorBrackets := @p187_l84

lemma singleStrip (o : a ≤ b) {l u : ℝ} (h : BetweenBounds f a b l u) :
    Strip f 1 a b (l*(b-a)) (u*(b-a)) := by simpa using Strip.cons o h (Strip.nil b)

theorem exercise_5_1_5 {x y L M U V A B C D : ℝ} (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b)
    (i : BetweenBounds f a x L A) (j : BetweenBounds f x b M B)
    (k : BetweenBounds f a y C U) (l : BetweenBounds f y b D V) :
    L*(x-a)+M*(b-x) ≤ U*(y-a)+V*(b-y) :=
  p184_l64 (.cons ax i (singleStrip (xy.trans yb) j))
    (.cons (ax.trans xy) k (singleStrip yb l))
abbrev TwoAgainstTwo := @exercise_5_1_5

theorem exercise_5_1_5_extra {x y z L M N U V A B C D E : ℝ}
    (ax : a ≤ x) (xz : x ≤ z) (zb : z ≤ b) (ay : a ≤ y) (yb : y ≤ b)
    (i : BetweenBounds f a x L A) (j : BetweenBounds f x z M B) (r : BetweenBounds f z b N E)
    (k : BetweenBounds f a y C U) (l : BetweenBounds f y b D V) :
    L*(x-a)+M*(z-x)+N*(b-z) ≤ U*(y-a)+V*(b-y) := by
  rw [add_assoc]
  exact p184_l64 (.cons ax i (.cons xz j (singleStrip zb r))) (.cons ay k (singleStrip yb l))
abbrev ThreeAgainstTwo := @exercise_5_1_5_extra

end
end Bridger.RealAnalysisConstructive.Chapter05
