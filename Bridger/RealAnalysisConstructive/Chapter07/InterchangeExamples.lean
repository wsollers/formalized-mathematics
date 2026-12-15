import Bridger.RealAnalysisConstructive.Chapter07.Interchange
import Bridger.RealAnalysisConstructive.Chapter07.Fourier
import Bridger.RealAnalysisConstructive.Chapter06.Patching
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03 Chapter04 Chapter05 Chapter06
variable {a b x : ℝ} {n : ℕ}

def example_7_2_2 (n : ℕ) (x : ℝ) := max 0 (min (2*(n:ℝ)^2*x) (2*n-2*(n:ℝ)^2*x))
abbrev tent := example_7_2_2

theorem p251_l32 (p : 0 < n) :
    tent n (1/(2*n:ℝ)) = n ∧ ∀ x ≥ 1/(n:ℝ), tent n x = 0 := by
  have q : 0 < (n:ℝ) := by positivity
  constructor
  · unfold tent example_7_2_2
    rw [show 2*(n:ℝ)^2*(1/(2*n)) = n by field_simp <;> ring]
    simp [show 2*(n:ℝ)-n = n by ring,q.le]
  intro x i
  apply max_eq_left; apply min_le_of_right_le
  nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ q).mp i) q.le]

theorem p251_l50 (p : 0 < n) : area (tent n) 0 1 = 1/2 := by
  let r := 1/(2*n:ℝ)
  let s := 1/(n:ℝ)
  have q : 0 < (n:ℝ) := by positivity
  have A : 0 ≤ r := by unfold r; positivity
  have B : r ≤ s := by unfold r s; gcongr; linarith
  have C : s ≤ 1 := (div_le_one q).mpr (by exact_mod_cast p)
  have h : ContinuousOn (tent n) (Icc 0 1) := by unfold tent example_7_2_2; fun_prop
  have E : 2*(n:ℝ)^2*r = n := by unfold r; field_simp <;> ring
  have F : 2*(n:ℝ)^2*s = 2*n := by unfold s; field_simp <;> ring
  have I : area (tent n) 0 r = (n:ℝ)^2*r^2 := by
    have c := h.mono (Icc_subset_Icc le_rfl (B.trans C))
    rw [areaCongr A c (g := fun x => 2*(n:ℝ)^2*x) (by
      intro x i; have t := mul_le_mul_of_nonneg_left i.2 (by positivity : 0 ≤ 2*(n:ℝ)^2)
      unfold tent example_7_2_2; rw [min_eq_left (by linarith),max_eq_right (mul_nonneg (by positivity) i.1)]),
      areaEq A (by fun_prop),intervalIntegral.integral_const_mul,integral_id]; ring
  have J : area (tent n) r s = 2*n*(s-r)-(n:ℝ)^2*(s^2-r^2) := by
    have c := h.mono (Icc_subset_Icc A C)
    rw [areaCongr B c (g := fun x => 2*n-2*(n:ℝ)^2*x) (by
      intro x i; have t := mul_le_mul_of_nonneg_left i.1 (by positivity : 0 ≤ 2*(n:ℝ)^2)
      have u := mul_le_mul_of_nonneg_left i.2 (by positivity : 0 ≤ 2*(n:ℝ)^2)
      unfold tent example_7_2_2; rw [min_eq_right (by linarith),max_eq_right (by linarith)]),
      areaSub B continuousOn_const (by fun_prop),areaConst,areaEq B (by fun_prop),
      intervalIntegral.integral_const_mul,integral_id]; ring
  have K := areaCongr C (h.mono (Icc_subset_Icc (A.trans B) le_rfl))
    (g := fun _ => 0) (fun _ i => (p251_l32 p).2 _ i.1)
  rw [areaConst,zero_mul] at K
  have W : area (tent n) 0 r+area (tent n) r s+area (tent n) s 1 = area (tent n) 0 1 := by
    rw [proposition_5_2_1 ordConnected_Icc h (by simp) ⟨A.trans B,C⟩ ⟨A,B.trans C⟩,
      proposition_5_2_1 ordConnected_Icc h (by simp) (by simp) ⟨A.trans B,C⟩]
  rw [← W,I,J,K]; unfold r s; field_simp; ring

theorem p251_l62 (p : 0 < a) : U tent (fun _ => 0) (Ici a) := by
  intro e t
  obtain ⟨N,q⟩ := tiny p
  refine ⟨N,fun n j x i => ?_⟩
  rw [(p251_l32 (q.1.trans_le j)).2 _ ((one_div_le_one_div_of_le
    (by exact_mod_cast q.1 : (0:ℝ)<N) (by exact_mod_cast j)).trans (q.2.le.trans i))]
  simpa using t.le

theorem p251_l54 : (∀ n, UC (tent n) (Icc 0 1)) ∧ PW tent (fun _ => 0) (Ici 0) ∧
    Lim (fun n => area (tent n) 0 1) (1/2) ∧ ¬U tent (fun _ => 0) (Icc 0 1) := by
  have c (n) : UC (tent n) (Icc 0 1) := compactUC (by unfold tent example_7_2_2; fun_prop)
  have l : Lim (fun n => area (tent n) 0 1) (1/2) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n i => (p251_l50 i).symm)
  refine ⟨c,fun x i => ?_,l,fun h => ?_⟩
  · rcases (show 0 ≤ x from i).eq_or_lt with rfl|p
    · simp [tent,example_7_2_2,Lim]
    exact point (p251_l62 p) x (mem_Ici.mpr le_rfl)
  have := tendsto_nhds_unique l (proposition_7_2_1_1 c h (by simp : (0:ℝ) ∈ Icc 0 1)
    (by simp : (1:ℝ) ∈ Icc 0 1))
  norm_num [areaConst] at this

def oscill (k : ℝ) (n : ℕ) (x : ℝ) := k*sin ((n+1:ℝ)*x)

theorem p253_l04 (k : SeqR) (h : Lim k 0) :
    U (fun n => oscill (k n) n) (fun _ => 0) univ ∧
    ∀ n, UD (oscill (k n) n) (fun x => k n*(n+1:ℝ)*Chapter03.wave cos x n) (Icc (-π) π) := by
  constructor
  · apply envelope (show Lim (fun n => |k n|) 0 by simpa using h.abs)
    exact Eventually.of_forall fun n x _ => by
      rw [oscill,sub_zero,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  intro n
  apply smoothD ordConnected_Icc _ (compactUC (by unfold Chapter03.wave; fun_prop))
  intro x _
  apply (((hasDerivAt_id' x).const_mul (n+1:ℝ)).sin.const_mul (k n)).congr_deriv
  unfold Chapter03.wave; ring

theorem p253_l06 : Lim harm 0 ∧ Lim (fun n => 1/√(n+1:ℝ)) 0 ∧
    ∀ n : ℕ, harm n*(n+1:ℝ) = 1 ∧ 1/√(n+1:ℝ)*(n+1:ℝ) = √(n+1:ℝ) := by
  refine ⟨p133_l119.1,by simpa [harm,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)] using
    p133_l119.1.sqrt,fun n => ?_⟩
  unfold harm; constructor <;> field_simp <;> simp [sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]

theorem p253_l17_counterexample :
    Tendsto (fun n : ℕ => √(n+1:ℝ)*Chapter03.wave cos 0 n) atTop atTop := by
  simpa [Chapter03.wave,Function.comp_def] using Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)

theorem p253_l17_corrected (i : x ∈ Icc (-π) π) (j : x ≠ 0) :
    (¬∃ z, Lim (Chapter03.wave cos x) z) ∧ ¬∃ z, Lim (fun n => √(n+1:ℝ)*Chapter03.wave cos x n) z := by
  constructor
  · rintro ⟨z,l⟩
    have shift : (fun n : ℕ => cos ((↑(n+1:ℕ):ℝ)*x)) = Chapter03.wave cos x := by funext n; simp [Chapter03.wave]
    exact j ((cos_eq_one_iff_of_lt_of_lt (by linarith [i.1,pi_pos]) (by linarith [i.2,pi_pos])).mp
      (exercise_7_1_23_hint ((tendsto_add_atTop_iff_nat (f := fun n : ℕ => cos ((n:ℝ)*x)) (l := 𝓝 z) 1).mp (shift.symm ▸ l))))
  rintro ⟨z,l⟩
  obtain ⟨B,k⟩ := exercise_3_1_12 l.cauchySeq
  exact exercise_7_1_22 x ⟨B,fun n => (k n).le⟩

theorem p253_l23 :
    let u : FS := fun n x => √(x^2+(harm n)^2)
    (∀ n, UD (u n) (fun x => 2*x/(2*u n x)) (Icc (-1) 1)) ∧
      U u abs (Icc (-1) 1) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro u
  have p (n : ℕ) : 0 < harm n := by unfold harm; positivity
  have q (n : ℕ) (x : ℝ) : 0 < x^2+(harm n)^2 := add_pos_of_nonneg_of_pos
    (sq_nonneg _) (pow_pos (p n) 2)
  refine ⟨fun n => ?_,?_,p219_l21_corrected.2⟩
  · have z (x : ℝ) : 2*u n x ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.mpr (q n x))).ne'
    apply smoothD ordConnected_Icc _ (compactUC (by unfold u; fun_prop (disch := first | exact z _ | intro x _; exact z x)))
    intro x _
    simpa [u] using ((((hasDerivAt_id' x).pow 2).add_const ((harm n)^2)).sqrt (q n x).ne')
  apply envelope p133_l119.1
  refine Eventually.of_forall fun n x _ => ?_
  have E : (u n x)^2 = x^2+(harm n)^2 := sq_sqrt (q n x).le
  have A : 0 ≤ u n x := sqrt_nonneg _
  have B : |x| ≤ u n x := by
    by_contra! h
    nlinarith [sq_abs x,pow_lt_pow_left₀ h A (by decide : 2 ≠ 0)]
  rw [abs_of_nonneg (sub_nonneg.mpr B)]
  by_contra! h
  have L : |x|+harm n < u n x := by linarith
  nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) (p n).le,
    pow_lt_pow_left₀ L (add_nonneg (abs_nonneg x) (p n).le) (by decide : 2 ≠ 0)]

def rationalRow (n : ℕ) (x : ℝ) := x/(1+(n:ℝ)^2*x^2)
def rationalSlope (n : ℕ) (x : ℝ) := (1-(n:ℝ)^2*x^2)/(1+(n:ℝ)^2*x^2)^2
def origin (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem exercise_7_2_2 : U rationalRow (fun _ => 0) univ ∧
    ∀ n, UD (rationalRow n) (rationalSlope n) (Icc (-1) 1) := by
  constructor
  · apply envelope (show Lim (fun n => 1/(2*(n:ℝ))) 0 from
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
    filter_upwards [eventually_gt_atTop 0] with n p x _
    rw [rationalRow,sub_zero,abs_div,abs_of_pos (by positivity : 0 < 1+(n:ℝ)^2*x^2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n*|x|-1),show (n*|x|)^2 = (n:ℝ)^2*x^2 by rw [mul_pow,sq_abs]]
  intro n
  apply smoothD ordConnected_Icc _ (compactUC (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x _ => by positivity))
  intro x _
  apply ((hasDerivAt_id' x).div ((((hasDerivAt_id' x).pow 2).const_mul ((n:ℝ)^2)).const_add 1)
    (by dsimp; positivity)).congr_deriv
  simp only [Pi.pow_apply,Pi.div_apply]; norm_num; ring

theorem exercise_7_2_2_derivatives : PW rationalSlope origin univ ∧
    ¬U rationalSlope origin (Icc (-1) 1) := by
  constructor
  · intro x _
    by_cases z : x = 0
    · simp [z,origin,rationalSlope,Lim]
    have h : Lim (fun n => 1/(1+(n:ℝ)^2*x^2)) 0 :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
        (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
          (sq_pos_of_ne_zero z)))
    simp only [origin,if_neg z]
    have k := (h.pow 2).const_mul 2 |>.sub h
    norm_num at k
    exact k.congr fun n => by unfold rationalSlope; field_simp; ring
  intro h
  have D := corollary_7_2_6 ordConnected_Icc Subset.rfl exercise_7_2_2.2
    (restrictU exercise_7_2_2.1 (subset_univ _)) h
  have t := (withinD D (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)).hasDerivAt
    (Icc_mem_nhds (by norm_num) (by norm_num))
  norm_num [origin] at t
  simpa [origin] using t.unique (hasDerivAt_const (0:ℝ) (0:ℝ))

-- Index n corresponds to n + 1 equal cells along the rotated diagonal.
def exercise_7_2_9_graph (n : ℕ) (x : ℝ) :=
  let w := √2*harm n
  let t := x-w*⌊x/w⌋
  min t (w-t)

theorem p255_l27 (n i : ℕ) (t : ℝ) :
    let w := √2*harm n
    t ∈ Icc 0 w → exercise_7_2_9_graph n (i*w+t) =
      if t ≤ w/2 then t else w-t := by
  intro w j
  have q : 0 < w := by unfold w harm; positivity
  by_cases z : t = w
  · subst t
    have h : ((i:ℝ)*w+w)/w = (i:ℝ)+1 := by field_simp
    have A : ⌊((i:ℝ)*w+w)/w⌋ = (i:ℤ)+1 := by rw [h]; simp
    change min (i*w+w-w*⌊((i:ℝ)*w+w)/w⌋) (w-(i*w+w-w*⌊((i:ℝ)*w+w)/w⌋)) = _
    rw [A,if_neg (by linarith : ¬w ≤ w/2)]
    push_cast; rw [min_def]; split <;> linarith
  have A : ⌊((i:ℝ)*w+t)/w⌋ = (i:ℤ) := by
    rw [Int.floor_eq_iff,le_div_iff₀ q,div_lt_iff₀ q]
    push_cast; constructor <;> linarith [j.1,lt_of_le_of_ne j.2 z]
  change min (i*w+t-w*⌊((i:ℝ)*w+t)/w⌋) (w-(i*w+t-w*⌊((i:ℝ)*w+t)/w⌋)) = _
  rw [A,min_def]; push_cast; split <;> split <;> linarith

theorem p256_l04_sides (n i : ℕ) (x : ℝ) :
    let w := √2*harm n
    (x ∈ Ioo (i*w) (i*w+w/2) → HasDerivAt (exercise_7_2_9_graph n) 1 x) ∧
    (x ∈ Ioo (i*w+w/2) (i*w+w) → HasDerivAt (exercise_7_2_9_graph n) (-1) x) := by
  intro w
  have H (y : ℝ) (a : i*w ≤ y) (b : y ≤ i*w+w) :
      exercise_7_2_9_graph n y = if y-i*w ≤ w/2 then y-i*w else w-(y-i*w) := by
    have k := p255_l27 n i (y-i*w) (show y-i*w ∈ Icc 0 w from ⟨by linarith,by linarith⟩)
    rwa [show i*w+(y-i*w) = y by ring] at k
  have D := (hasDerivAt_id' x).sub_const ((i:ℝ)*w)
  constructor
  · intro h
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with y j
    rw [H y j.1.le (by linarith [j.1,j.2]),if_pos (by linarith [j.2])]
  intro h
  apply (D.const_sub w).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with y j
  rw [H y (by linarith [j.1,j.2]) j.2.le,if_neg (by linarith [j.1])]

theorem p256_l04 : area (fun _ => √(1+(1:ℝ)^2)) 0 (√2) = 2 ∧
    area (fun _ => √(1+(0:ℝ)^2)) 0 (√2) = √2 ∧
    ¬U (fun _ _ => √(1+(1:ℝ)^2)) (fun _ => 1) (Icc 0 (√2)) := by
  refine ⟨by rw [areaConst]; norm_num [Real.mul_self_sqrt],by rw [areaConst]; norm_num,fun h => ?_⟩
  have E := tendsto_nhds_unique (point h 0 ⟨le_rfl,by positivity⟩) tendsto_const_nhds
  norm_num at E
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem exercise_7_2_9 :
    U exercise_7_2_9_graph (fun _ => 0) (Icc 0 (√2)) ∧
    (∀ n : ℕ, (n+1:ℝ)*2*(√2*harm n/2)*√(1+(1:ℝ)^2) = 2) ∧
    √(1+(-1:ℝ)^2) = √2 ∧ √2*√(1+(0:ℝ)^2) = √2 ∧ (2:ℝ) ≠ √2 := by
  refine ⟨?_,fun n => ?_,by norm_num,by norm_num,by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]⟩
  · apply envelope (show Lim (fun n => √2*harm n/2) 0 by
      simpa using (p133_l119.1.const_mul (√2)).div_const 2)
    refine Eventually.of_forall fun n x _ => ?_
    let w := √2*harm n
    have q : 0 < w := by unfold w harm; positivity
    have A := (le_div_iff₀ q).mp (Int.floor_le (x/w))
    have B := (div_lt_iff₀ q).mp (Int.lt_floor_add_one (x/w))
    change |min (x-w*⌊x/w⌋) (w-(x-w*⌊x/w⌋))-0| ≤ w/2
    rw [abs_le,min_def]; split <;> constructor <;> nlinarith
  norm_num [harm]; field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

abbrev ConcentratedTent := @example_7_2_2
abbrev TentGraph := @p251_l32
abbrev TentMass := @p251_l50
abbrev TentAway := @p251_l62
abbrev EscapingMass := @p251_l54
abbrev DampedSines := @p253_l04
abbrev ActualDampings := @p253_l06
abbrev OriginGrowth := @p253_l17_counterexample
abbrev DampedDerivativeFailure := @p253_l17_corrected
abbrev SmoothRowsWithCorner := @p253_l23
abbrev RationalRows := @exercise_7_2_2
abbrev RationalSlopes := @exercise_7_2_2_derivatives
abbrev RotatedSteps := @exercise_7_2_9_graph
abbrev StaircaseSlopes := @p255_l27
abbrev StaircaseDerivatives := @p256_l04_sides
abbrev StaircaseSpeedIntegrals := @p256_l04
abbrev StaircaseLimit := @exercise_7_2_9

end
end Bridger.RealAnalysisConstructive.Chapter07
