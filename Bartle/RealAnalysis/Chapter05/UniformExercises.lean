import Bartle.RealAnalysis.Chapter05.Extension
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Real Chapter03 Chapter04
variable {A : Set ℝ} {a b : ℝ} {f g : ℝ → ℝ}

theorem hint_5_4_1 (h : 0 < a) {x y : ℝ} (p : a ≤ |x|) (q : a ≤ |y|) :
    |1/x-1/y| ≤ 1/a^2*|x-y| := by
  have X := abs_pos.mp (h.trans_le p)
  have Y := abs_pos.mp (h.trans_le q)
  rw [show 1/x-1/y = (y-x)/(x*y) by field_simp,abs_div,abs_mul,abs_sub_comm,
    one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by rw [sq]; exact mul_le_mul p q h.le (abs_nonneg _))
theorem invUniform (h : 0 < a) : UniformContinuousOn recip {x | a ≤ |x|} :=
  theorem_5_4_5 ⟨1/a^2,by positivity,fun _ p _ q => hint_5_4_1 h p q⟩
theorem exercise_5_4_1 (h : 0 < a) : UniformContinuousOn recip (Ici a) :=
  (invUniform h).mono fun x hx => (show a ≤ |x| from (mem_Ici.mp hx).trans (le_abs_self x))
theorem exercise_5_4_8 (p : UniformContinuous f) (q : UniformContinuous g) :
    UniformContinuous (f ∘ g) := p.comp q
theorem exercise_5_4_9 (p : UniformContinuousOn f A) (h : 0 < a) (l : ∀ x ∈ A, a ≤ |f x|) :
    UniformContinuousOn (fun x => 1/f x) A := (invUniform h).comp p fun x hx => l x hx
theorem exercise_5_4_5 (p : UniformContinuousOn f A) (q : UniformContinuousOn g A) :
    UniformContinuousOn (f+g) A := by
  apply definition_5_4_1.mpr
  intro ε he
  obtain ⟨d,hd,D⟩ := definition_5_4_1.mp p _ (half_pos he)
  obtain ⟨r,hr,R⟩ := definition_5_4_1.mp q _ (half_pos he)
  refine ⟨min d r,lt_min hd hr,fun x hx y hy t => ?_⟩
  simp only [Pi.add_apply,add_sub_add_comm]
  linarith [abs_add_le (f x-f y) (g x-g y),D _ hx _ hy (lt_min_iff.mp t).1,R _ hx _ hy (lt_min_iff.mp t).2]
theorem hint_5_4_6 (x y u v M : ℝ) (h : |y| ≤ M) (k : |u| ≤ M) :
    |x*y-u*v| ≤ M*|x-u|+M*|y-v| := by
  calc
    _ = |y*(x-u)+u*(y-v)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul,abs_mul]; gcongr)
theorem exercise_5_4_6 (p : UniformContinuousOn f A) (q : UniformContinuousOn g A)
    (s : Bounded f A) (t : Bounded g A) : UniformContinuousOn (f*g) A := by
  obtain ⟨a,ha,F⟩ := s
  obtain ⟨b,hb,G⟩ := t
  apply definition_5_4_1.mpr
  intro ε he
  obtain ⟨d,hd,D⟩ := definition_5_4_1.mp p (ε/(2*(a+b))) (by positivity)
  obtain ⟨r,hr,R⟩ := definition_5_4_1.mp q (ε/(2*(a+b))) (by positivity)
  refine ⟨min d r,lt_min hd hr,fun x hx y hy h =>
    (hint_5_4_6 _ _ _ _ (a+b) ((G x hx).trans (by linarith)) ((F y hy).trans (by linarith))).trans_lt ?_⟩
  linarith [(lt_div_iff₀ (by positivity)).mp (D _ hx _ hy (lt_min_iff.mp h).1),
    (lt_div_iff₀ (by positivity)).mp (R _ hx _ hy (lt_min_iff.mp h).2)]
theorem exercise_5_4_2 : UniformContinuousOn (fun x : ℝ => 1/x^2) (Ici 1) ∧
    ¬ UniformContinuousOn (fun x : ℝ => 1/x^2) (Ioi 0) := by
  have h : Bounded recip (Ici 1) := by
    refine ⟨1,zero_lt_one,fun x hx => ?_⟩
    rw [recip,abs_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hx))]
    simpa using one_div_le_one_div_of_le zero_lt_one (mem_Ici.mp hx)
  constructor
  · have t := exercise_5_4_1 zero_lt_one
    convert exercise_5_4_6 t t h h using 1
    funext x; simp [recip,sq,Pi.mul_def]
  · refine theorem_5_4_2_iii.mpr ⟨1,zero_lt_one,reciprocal,fun n => reciprocal (n+1),
      by change Tendsto (fun n : ℕ => 1/(n:ℝ)-1/(n+1:ℕ)) atTop (𝓝 0)
         simpa [Function.comp_def] using example_3_1_6_a.sub (example_3_1_6_a.comp (tendsto_add_atTop_nat 1)),fun n hn =>
        ⟨(reciprocalPath.2 _ hn).1,(reciprocalPath.2 _ (by omega : 1 ≤ n+1)).1,?_⟩⟩
    simp only [reciprocal,one_div,inv_pow,inv_inv,Nat.cast_add,Nat.cast_one]
    exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (neg_le_abs _)

theorem exercise_5_4_3_a : ¬ UniformContinuousOn square (Ici 0) := by
  refine theorem_5_4_2_iii.mpr ⟨1,zero_lt_one,fun n => n+1/(n:ℝ),fun n => n,?_,fun n hn =>
    ⟨by exact mem_Ici.mpr (show 0 ≤ (n:ℝ)+1/n by positivity),by show 0 ≤ (n:ℝ); positivity,?_⟩⟩
  · change Lim (fun n => (n:ℝ)+1/n-n) 0
    simpa using (example_3_1_6_a : Lim (fun n => 1/(n:ℝ)) 0)
  · have hn' : 0 < n := hn
    have e : (n:ℝ)*(1/n) = 1 := by field_simp
    unfold square
    exact le_trans (by nlinarith [sq_nonneg (1/(n:ℝ))]) (le_abs_self _)
theorem exercise_5_4_3_b : ¬ UniformContinuousOn waves (Ioi 0) := by
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  refine theorem_5_4_2_iii.mpr ⟨1,zero_lt_one,zeroPhase ∘ (fun n => 2*n),peakPhase,?_,fun n hn =>
    ⟨(p115_l40.1.2 (2*n) (by omega)).1,(p115_l42.1.2 n hn).1,?_⟩⟩
  · exact (sub_zero (0:ℝ) ▸ (p115_l40.1.1.comp t).sub p115_l42.1.1)
  · change 1 ≤ |waves (zeroPhase (2*n)) - waves (peakPhase n)|
    rw [p115_l40.2,p115_l42.2]; norm_num
theorem exercise_5_4_4 : UniformContinuous (fun x : ℝ => 1/(1+x^2)) := by
  apply uniformContinuousOn_univ.mp
  refine theorem_5_4_5 ⟨1,zero_lt_one,fun x _ y _ => ?_⟩
  have l : |x+y| ≤ (1+x^2)*(1+y^2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x+y-1),sq_nonneg (x+y+1),
      sq_nonneg (x-y),sq_nonneg (x*y)]
  rw [show 1/(1+x^2)-1/(1+y^2) = (y-x)*(x+y)/((1+x^2)*(1+y^2)) by field_simp; ring,
    abs_div,abs_mul,abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2)),abs_sub_comm,one_mul,
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left l (abs_nonneg _)

theorem exercise_5_4_7 : UniformContinuous (id : ℝ → ℝ) ∧ UniformContinuous sin ∧
    ¬ UniformContinuous (fun x : ℝ => x*sin x) := by
  refine ⟨uniformContinuous_id,uniformContinuousOn_univ.mp (theorem_5_4_5
    ⟨1,zero_lt_one,fun x _ y _ => by simpa using abs_sin_sub_sin_le x y⟩),fun t => ?_⟩
  obtain ⟨d,hd,D⟩ := (definition_5_4_1 (A := univ)).mp t.uniformContinuousOn 1 zero_lt_one
  obtain ⟨u,l,r⟩ := exists_between (lt_min hd pi_pos)
  have h := sin_pos_of_pos_of_lt_pi l (lt_min_iff.mp r).2
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(2*π*sin u))
  let v : ℝ := n*(2*π)
  have e := D (u+v) (mem_univ _) v (mem_univ _) (by simpa [abs_of_pos l] using (lt_min_iff.mp r).1)
  have s : sin (u+v) = sin u := sin_add_nat_mul_two_pi u n
  have z : sin v = 0 := by simpa [v] using sin_add_nat_mul_two_pi 0 n
  rw [s,z,mul_zero,sub_zero,abs_lt] at e
  unfold v at e
  linarith [(div_lt_iff₀ (by positivity)).mp hn,mul_pos l h]

theorem exercise_5_4_13 (h : ∀ ε > 0, ∃ g : ℝ → ℝ, UniformContinuousOn g A ∧
    ∀ x ∈ A, |f x-g x| < ε) : UniformContinuousOn f A := by
  apply definition_5_4_1.mpr
  intro ε he
  obtain ⟨g,p,H⟩ := h (ε/3) (by positivity)
  obtain ⟨d,hd,D⟩ := definition_5_4_1.mp p (ε/3) (by positivity)
  refine ⟨d,hd,fun x hx y hy t => ?_⟩
  rw [abs_lt]; constructor <;> linarith [abs_lt.mp (H x hx),abs_lt.mp (H y hy),abs_lt.mp (D _ hx _ hy t)]
abbrev p156_l65 (f : ℝ → ℝ) := ∃ p > 0, Function.Periodic f p
theorem exercise_5_4_14 (t : Continuous f) (h : p156_l65 f) : Bounded f univ ∧ UniformContinuous f := by
  obtain ⟨p,hp,P⟩ := h
  refine ⟨p141_l81.mpr (by rw [image_univ]; exact P.isBounded_of_continuous hp.ne' t),
    uniformContinuousOn_univ.mp (definition_5_4_1.mpr ?_)⟩
  intro ε he
  obtain ⟨d,hd,D⟩ := definition_5_4_1.mp (theorem_5_4_3 (t.continuousOn (s := Icc (-1) (p+1)))) ε he
  refine ⟨min 1 d,by positivity,fun x _ y _ h => ?_⟩
  let n := ⌊x/p⌋
  have l : (n:ℝ)*p ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
  have r : x < ((n:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  obtain ⟨e,k⟩ := lt_min_iff.mp h
  rw [abs_lt] at e
  rw [← P.sub_zsmul_eq n (x := x),← P.sub_zsmul_eq n (x := y)]
  apply D
  · rw [zsmul_eq_mul]; constructor <;> linarith
  · rw [zsmul_eq_mul]; constructor <;> linarith
  · simpa using k

abbrev ReciprocalSlope := @hint_5_4_1
abbrev UniformReciprocal := @exercise_5_4_1
abbrev UniformComposition := @exercise_5_4_8
abbrev UniformInverse := @exercise_5_4_9
abbrev UniformAddition := @exercise_5_4_5
abbrev UniformProductEstimate := @hint_5_4_6
abbrev UniformBoundedProduct := @exercise_5_4_6
abbrev InverseSquare := @exercise_5_4_2
abbrev SquareBadPaths := @exercise_5_4_3_a
abbrev WaveBadPaths := @exercise_5_4_3_b
abbrev UniformBell := @exercise_5_4_4
abbrev UnboundedFactor := @exercise_5_4_7
abbrev UniformApproximants := @exercise_5_4_13
abbrev PositivePeriod := @p156_l65
abbrev ContinuousPeriodic := @exercise_5_4_14

end
end Bartle.RealAnalysis.Chapter05
