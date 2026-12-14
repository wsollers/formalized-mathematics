import Bartle.RealAnalysis.Chapter02.Archimedes

/-! §2.4. Construct square and cube roots by perturbing the supremum of a strict cut. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem p053_l23 :
    let S := {s : ℝ | 0 ≤ s ∧ s^2 < 2}
    1 ∈ S ∧ 2 ∈ upperBounds S ∧ 1 < sSup S := by
  intro S
  have b : (2 : ℝ) ∈ upperBounds S := by rintro s ⟨_,h⟩; nlinarith
  exact ⟨by norm_num [S],b,lt_of_lt_of_le (by norm_num : (1 : ℝ) < 5/4)
    (le_csSup ⟨2,b⟩ (by norm_num [S]))⟩

theorem p053_l30 (a x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) (h1 : d ≤ 1)
    (h : d < (a-x^2)/(2*x+1)) :
    (x+d)^2 ≤ x^2+d*(2*x+1) ∧ (x+d)^2 < a := by
  rw [lt_div_iff₀ (by positivity : 0 < 2*x+1)] at h
  constructor <;> nlinarith

theorem p053_l52 (a x d : ℝ) (ha : 0 < a) (hx : 0 < x) (hd : 0 < d)
    (h : d < (x^2-a)/(2*x)) :
    a < (x-d)^2 ∧ x-d ∈ upperBounds {s : ℝ | 0 ≤ s ∧ s^2 < a} := by
  rw [lt_div_iff₀ (by positivity : 0 < 2*x)] at h
  have hk : 0 < x-d := by
    by_contra! k
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le k]
  have he : a < (x-d)^2 := by nlinarith
  exact ⟨he,fun _ hs => ((sq_lt_sq₀ hs.1 hk.le).mp (hs.2.trans he)).le⟩

private theorem cutRoot (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    ∃ x : ℝ, IsLUB {s : ℝ | 0 ≤ s ∧ s^n < a} x ∧ 0 < x ∧ x^n = a := by
  let S := {s : ℝ | 0 ≤ s ∧ s^n < a}
  have hn' : n ≠ 0 := by omega
  have h0 : 0 ∈ S := ⟨le_rfl,by rwa [zero_pow hn']⟩
  have hb : BddAbove S := by
    refine ⟨max 1 a,?_⟩
    rintro s ⟨_,h⟩
    rcases le_total s 1 with k|k
    · exact le_max_of_le_left k
    exact le_max_of_le_right ((le_self_pow₀ k hn').trans h.le)
  obtain ⟨x,hu⟩ := property_2_3_6 S ⟨0,h0⟩ hb
  have hx : 0 ≤ x := hu.1 h0
  have lower : a ≤ x^n := by
    by_contra! h
    let C := if n = 2 then 2*x+1 else 3*x^2+3*x+1
    have hc : 0 < C := by unfold C; split <;> positivity
    obtain ⟨m,hm,hd,hk⟩ := corollary_2_4_5 _ (div_pos (sub_pos.mpr h) hc)
    let d := 1/(m : ℝ)
    have h1 : d ≤ 1 := exercise_2_3_3.1.2 ⟨m,hm,rfl⟩
    change d < (a-x^n)/C at hk
    change 0 < d at hd
    have hs : x+d ∈ S := by
      refine ⟨by positivity,?_⟩
      rcases hn with rfl|rfl
      · exact (p053_l30 _ _ _ hx hd h1 (by simpa [C] using hk)).2
      · rw [lt_div_iff₀ hc] at hk
        norm_num [C] at hk
        have he : d^2 ≤ d := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left he hx,mul_le_mul_of_nonneg_right he hd.le]
    linarith [hu.1 hs]
  have hp : 0 < x := hx.lt_of_ne (by
    intro e
    rw [← e,zero_pow hn'] at lower
    exact ha.not_ge lower)
  refine ⟨x,hu,hp,le_antisymm ?_ lower⟩
  by_contra! h
  have bad (d : ℝ) (hd : 0 < d) (k : x-d ∈ upperBounds S) : False := by linarith [hu.2 k]
  rcases hn with rfl|rfl
  · obtain ⟨m,_,hd,hk⟩ := corollary_2_4_5 _ (div_pos (sub_pos.mpr h) (by positivity : 0 < 2*x))
    exact bad _ hd (p053_l52 _ _ _ ha hp hd hk).2
  · have hc : 0 < 3*x^2 := by positivity
    obtain ⟨m,_,hd,hk⟩ := corollary_2_4_5 _ (lt_min hp (div_pos (sub_pos.mpr h) hc))
    let d := 1/(m : ℝ)
    have hd' : d < x := (lt_min_iff.mp hk).1
    have he : d*(3*x^2) < x^3-a := (lt_div_iff₀ hc).mp (lt_min_iff.mp hk).2
    have hl : a < (x-d)^3 := by
      nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 3*x-d by linarith)]
    apply bad d hd
    rintro s ⟨hs,hs'⟩
    exact ((pow_lt_pow_iff_left₀ hs (sub_nonneg.mpr hd'.le) (by decide : 3 ≠ 0)).mp
      (hs'.trans hl)).le

theorem theorem_2_4_7 : ∃ x : ℝ, 0 < x ∧ x^2 = 2 := by
  obtain ⟨x,_,h,k⟩ := cutRoot 2 (by norm_num) 2 (.inl rfl)
  exact ⟨x,h,k⟩

theorem p053_l18 : ∃ x : ℝ, 0 < x ∧ x^2 = 2 ∧ Irrational x := by
  obtain ⟨x,h,k⟩ := theorem_2_4_7
  refine ⟨x,h,k,?_⟩
  rintro ⟨r,rfl⟩
  exact theorem_2_1_4 ⟨r,by exact_mod_cast k⟩

theorem exercise_2_4_14 : ∃ y : ℝ, IsLUB {s : ℝ | 0 ≤ s ∧ s^2 < 3} y ∧ 0 < y ∧ y^2 = 3 :=
  cutRoot 3 (by norm_num) 2 (.inl rfl)

theorem hint_2_4_14_a :
    let S := {s : ℝ | 0 ≤ s ∧ s^2 < 3}
    S.Nonempty ∧ 3 ∈ upperBounds S ∧ ∀ y : ℝ, 0 ≤ y → y^2 < 3 → ∀ n : ℕ, 0 < n →
      1/(n : ℝ) < (3-y^2)/(2*y+1) → y+1/n ∈ S := by
  intro S
  refine ⟨⟨0,by norm_num [S]⟩,by rintro x ⟨_,h⟩; nlinarith,?_⟩
  intro y hy _ n hn h
  exact ⟨by positivity,(p053_l30 _ _ _ hy (by positivity) (exercise_2_3_3.1.2 ⟨n,hn,rfl⟩) h).2⟩

theorem hint_2_4_14_b_counterexample :
    ∃ y : ℝ, ∃ m : ℕ, 0 < y ∧ 0 < m ∧ 3 < y^2 ∧ 1/m < (y^2-3)/(2*y) ∧
      y-1/m ∉ {s : ℝ | 0 ≤ s ∧ s^2 < 3} := ⟨2,5,by norm_num⟩

theorem hint_2_4_14_b_corrected (y : ℝ) (hy : 0 < y) (m : ℕ) (hm : 0 < m)
    (h : 1/m < (y^2-3)/(2*y)) : y-1/m ∈ upperBounds {s : ℝ | 0 ≤ s ∧ s^2 < 3} :=
  (p053_l52 3 _ _ (by norm_num) hy (by positivity) h).2

theorem exercise_2_4_15 (a : ℝ) (ha : 0 < a) :
    ∃ z : ℝ, IsLUB {s : ℝ | 0 ≤ s ∧ s^2 < a} z ∧ 0 < z ∧ z^2 = a :=
  cutRoot a ha 2 (.inl rfl)

theorem exercise_2_4_16 : ∃ u : ℝ, IsLUB {s : ℝ | 0 ≤ s ∧ s^3 < 2} u ∧ 0 < u ∧ u^3 = 2 :=
  cutRoot 2 (by norm_num) 3 (.inr rfl)

theorem p054_l19 (a : ℝ) (ha : 0 < a) :
    (∃! x : ℝ, 0 < x ∧ x^2 = a) ∧ Real.sqrt a = a^(1/2 : ℝ) := by
  obtain ⟨x,_,h,k⟩ := exercise_2_4_15 a ha
  refine ⟨⟨x,⟨h,k⟩,?_⟩,Real.sqrt_eq_rpow _⟩
  rintro y ⟨hy,he⟩
  nlinarith

theorem p054_l22 (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    ∀ x : ℝ, (0 < x ∧ x^n = a) ↔ x = a^(1/(n : ℝ)) := by
  intro x
  rw [one_div]
  constructor
  · rintro ⟨h,e⟩
    rw [← e,Real.pow_rpow_inv_natCast h.le hn.ne']
  · rintro rfl
    exact ⟨Real.rpow_pos_of_pos ha _,Real.rpow_inv_natCast_pow ha.le hn.ne'⟩

theorem remark_2_4_7 :
    let T := {q : ℚ | 0 ≤ q ∧ q^2 < 2}
    T.Nonempty ∧ BddAbove T ∧ IsLUB (((↑) : ℚ → ℝ) '' T) (Real.sqrt 2) ∧ ¬ ∃ q, IsLUB T q := by
  intro T
  have h0 : 0 < Real.sqrt 2 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have eq (q : ℚ) : q ∈ T ↔ 0 ≤ (q : ℝ) ∧ (q : ℝ) < Real.sqrt 2 := by
    change 0 ≤ q ∧ q^2 < 2 ↔ _
    constructor
    · rintro ⟨h,k⟩
      have hp : 0 ≤ (q : ℝ) := by exact_mod_cast h
      exact ⟨hp,(sq_lt_sq₀ hp h0.le).mp (by rw [hs]; exact_mod_cast k)⟩
    · rintro ⟨h,k⟩
      have he := (sq_lt_sq₀ h h0.le).mpr k
      rw [hs] at he
      exact ⟨by exact_mod_cast h,by exact_mod_cast he⟩
  have hl : IsLUB (((↑) : ℚ → ℝ) '' T) (Real.sqrt 2) := by
    apply (lemma_2_3_3 _ _).mpr
    constructor
    · rintro _ ⟨q,hq,rfl⟩; exact ((eq q).mp hq).2.le
    · intro v hv
      obtain ⟨q,hq,k⟩ := theorem_2_4_8 _ _ (max_lt hv h0)
      exact ⟨q,⟨q,(eq q).mpr ⟨(lt_of_le_of_lt (le_max_right _ _) hq).le,k⟩,rfl⟩,
        lt_of_le_of_lt (le_max_left _ _) hq⟩
  refine ⟨⟨0,by norm_num [T]⟩,⟨2,by rintro q ⟨_,h⟩; nlinarith⟩,hl,?_⟩
  rintro ⟨q,hq⟩
  have lo : Real.sqrt 2 ≤ q := hl.2 (by rintro _ ⟨r,hr,rfl⟩; exact_mod_cast hq.1 hr)
  have hi : (q : ℝ) ≤ Real.sqrt 2 := by
    by_contra! k
    obtain ⟨r,a,b⟩ := theorem_2_4_8 _ _ k
    have hqr : q ≤ r := hq.2 (fun x hx => by exact_mod_cast (((eq x).mp hx).2.trans a).le)
    exact b.not_ge (by exact_mod_cast hqr)
  exact irrational_sqrt_two ⟨q,le_antisymm hi lo⟩

abbrev SquareCut := @p053_l23
abbrev SquareIncrement := @p053_l30
abbrev SquareDecrement := @p053_l52
abbrev RootTwo := @theorem_2_4_7
abbrev IrrationalWitness := @p053_l18
abbrev RootThree := @exercise_2_4_14
abbrev ThreeCutEstimate := @hint_2_4_14_a
abbrev ThreeCutDecrementObstruction := @hint_2_4_14_b_counterexample
abbrev ThreeCutDecrementCorrection := @hint_2_4_14_b_corrected
abbrev GeneralSquareCut := @exercise_2_4_15
abbrev CubeRootTwo := @exercise_2_4_16
abbrev UniqueSquareRoot := @p054_l19
abbrev UniquePositiveRoot := @p054_l22
abbrev RationalSquareCut := @remark_2_4_7

end

end Bartle.RealAnalysis.Chapter02
