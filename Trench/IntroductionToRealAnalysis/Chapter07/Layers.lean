import Trench.IntroductionToRealAnalysis.Chapter07.Coordinates

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set Real MeasureTheory
open Lebl.BasicAnalysis1.Chapter05 (Has)
open scoped Classical

lemma integrateColumn {ι : Type} [Fintype ι] {S : Set (X ι)} {l h g : X ι → ℝ}
    {F : X (ι ⊕ Fin 1) → ℝ} {v : ℝ} (c : IsCompact S) (j : Jordan S)
    (p : ContinuousOn l S) (q : ContinuousOn h S) (d : ContinuousOn F (column S l h))
    (k : ∀ x ∈ S, Has (fun z => F (Sum.elim x (fun _ => z))) (l x) (h x) (g x))
    (r : OnRegion S g) (e : RegionInt S g = v) :
    OnRegion (column S l h) F ∧ RegionInt (column S l h) F = v := by
  obtain ⟨a,b,y,w⟩ := r
  obtain ⟨C,J⟩ := columnData c j p q
  have R := compactRegion C J d
  have t (x : X ι) : OnRegion (fiber (column S l h) x) (fun u => F (Sum.elim x u)) ∧
      RegionInt (fiber (column S l h) x) (fun u => F (Sum.elim x u)) = S.indicator g x := by
    by_cases m : x ∈ S
    · have z : fiber (column S l h) x = segmentBox (l x) (h x) := by
        ext u; rw [segmentMem]; exact and_iff_right m
      have i : (fun u : Line => F (Sum.elim x u)) = fun u => F (Sum.elim x (fun _ => u 0)) := by
        funext u; congr 2; ext a; fin_cases a; rfl
      rw [z,i,indicator_of_mem m]
      exact lineValue (k x m)
    have z : fiber (column S l h) x = ∅ := eq_empty_of_subset_empty (fun _ u => m u.1)
    rw [z,indicator_of_notMem m]
    have j' : Jordan (∅ : Set Line) := exercise_10_5_2 Bornology.isBounded_empty convex_empty
    have i := compactRegion isCompact_empty j' (continuousOn_empty (fun u => F (Sum.elim x u)))
    exact ⟨i,by rw [regionBridge j' i]; simp⟩
  have u := theorem_7_2_6 R (fun _ hz => y hz.1) (fun x _ => (t x).1)
  exact ⟨R,u.2.symm.trans ((p096_l60 w (fun x _ => (t x).2)).2.trans
    ((wholeValue w (supportBox y g)).symm.trans e))⟩

abbrev PairAxis := Fin 1 ⊕ Fin 1
abbrev above (a b : ℝ) (l u : ℝ → ℝ) (L U : ℝ → ℝ → ℝ) :=
  column (region a b l u) (onPair L) (onPair U)
abbrev onTriple (F : ℝ → ℝ → ℝ → ℝ) (w : X (PairAxis ⊕ Fin 1)) :=
  F (base w (.inl 0)) (base w (.inr 0)) (height w)

def triple (a b : ℝ) (l u : ℝ → ℝ) (L U : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (v : ℝ) :=
  OnRegion (above a b l u L U) (onTriple F) ∧ RegionInt (above a b l u L U) (onTriple F) = v

lemma layers {a b v : ℝ} {l u : ℝ → ℝ} {L U : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (g : ℝ → ℝ → ℝ) (k : ∀ x ∈ Icc a b, ∀ y ∈ Icc (l x) (u x),
      Has (F x y) (L x y) (U x y) (g x y))
    (r : double a b l u g v)
    (cl : Continuous l := by fun_prop) (cu : Continuous u := by fun_prop)
    (cL : Continuous (onPair L) := by unfold onPair; fun_prop)
    (cU : Continuous (onPair U) := by unfold onPair; fun_prop)
    (cF : Continuous (onTriple F) := by unfold onTriple base height; fun_prop) :
    triple a b l u L U F v := by
  have h : IsCompact (region a b l u) ∧ Jordan (region a b l u) :=
    columnData isCompact_Icc (fromBoundary isCompact_Icc.isBounded (boxNull _ _))
      (cl.comp (continuous_apply 0)).continuousOn (cu.comp (continuous_apply 0)).continuousOn
  exact integrateColumn h.1 h.2 cL.continuousOn cU.continuousOn cF.continuousOn
    (fun x hx => k _ (segmentMem.mp hx.1) _ hx.2) r.2.1 r.2.2

theorem exercise_7_2_17_a :
    triple 0 (2/3) (fun _ => 0) (fun x => 2-3*x) (fun _ _ => 0) (fun x y => 2-3*x-y)
      (fun x _ _ => x) (2/27) := by
  refine layers (fun x y => x*(2-3*x-y)) (fun x _ y hy =>
    by simpa using constant (sub_nonneg.mpr hy.2) x) ?_
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => x*(2-3*x)^2/2) ?_ ?_
  · intro x hx
    convert! affine (show 0 ≤ 2-3*x by linarith [hx.2]) (-x) (x*(2-3*x)) using 1
    all_goals first | funext y; ring! | ring!
  refine calcArea (fun x => x^2-2*x^3+9*x^4/8) (by norm_num) (by fun_prop) ?_ (by norm_num)
  intro x _
  have d := hasDerivAt_id' x
  convert! ((d.pow 2).sub ((d.pow 3).const_mul 2)).add (((d.pow 4).const_mul 9).div_const 8)
    using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring

theorem exercise_7_2_17_b :
    triple 0 1 (fun _ => 0) sqrt (fun _ _ => 0) (fun _ y => y^2)
      (fun _ y z => y*exp z) ((exp 1-5/2)/2) := by
  refine layers (fun _ y => y*exp (y^2)-y) ?_ ?_
  · intro x _ y _
    exact calcArea (fun t => y*exp t) (sq_nonneg _) (by fun_prop)
      (fun t _ => (hasDerivAt_exp t).const_mul y) (by simp)
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => (exp x-x-1)/2) ?_ ?_
  · intro x hx
    refine calcArea (fun y => (exp (y^2)-y^2)/2) (sqrt_nonneg _) (by fun_prop) ?_
      (by simp [sq_sqrt hx.1]; ring)
    intro y _
    have d := (hasDerivAt_id' y).pow 2
    convert! (d.exp.sub d).div_const 2 using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring
  refine calcArea (fun x => (exp x-x^2/2-x)/2) zero_le_one (by fun_prop) ?_ (by norm_num; ring)
  intro x _
  have d := hasDerivAt_id' x
  convert! (((hasDerivAt_exp x).sub ((d.pow 2).div_const 2)).sub d).div_const 2
    using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring

theorem exercise_7_2_17_c :
    triple 0 1 (fun _ => 0) (fun y => √(1-y^2)) (fun _ _ => 0) (fun y x => √(x^2+y^2))
      (fun y x z => x*y*z) (1/24) := by
  refine layers (fun y x => x*y*(x^2+y^2)/2) ?_ ?_
  · intro y _ x _
    convert! affine (sqrt_nonneg (x^2+y^2)) (x*y) 0 using 1 <;>
      simp [sq_sqrt (show 0 ≤ x^2+y^2 by positivity)] <;> ring
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun y => 1/8*y^1+(-1/8)*y^5) ?_ ?_
  · intro y hy
    have e : 0 ≤ 1-y^2 := by nlinarith [hy.1,hy.2]
    convert! mixedPowers (sqrt_nonneg (1-y^2)) (y/2) (y^3/2) 3 1 using 1
    · funext x; ring
    norm_num [show √(1-y^2)^4 = (1-y^2)^2 by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt e],
      sq_sqrt e]; ring
  convert! mixedPowers zero_le_one (1/8) (-1/8) 1 5 using 1; norm_num

theorem exercise_7_2_17_d :
    triple 0 1 (fun _ => 0) id (fun z _ => z^2) (fun z _ => √z)
      (fun z y _ => y*z) (1/36) := by
  refine layers (fun z y => y*z*(√z-z^2)) ?_ ?_
  · intro z hz y _
    have k : z^2 ≤ √z := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt hz.1]; nlinarith [hz.1,hz.2,sq_nonneg z,
        mul_nonneg (sq_nonneg z) (show 0 ≤ 1-z^2 by nlinarith [hz.1,hz.2])]
    exact constant k (y*z)
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun z => z^3*(√z-z^2)/2) ?_ ?_
  · intro z hz
    convert! affine hz.1 (z*(√z-z^2)) 0 using 1
    all_goals first | funext y; ring! | ring!
  refine calcArea (fun z => z^4*√z/9-z^6/12) zero_le_one (by fun_prop) ?_ (by norm_num)
  intro z hz
  have d := hasDerivAt_id' z
  have p := sqrt_pos.mpr hz.1
  convert! ((((d.pow 4).mul (hasDerivAt_sqrt hz.1.ne')).div_const 9).sub ((d.pow 6).div_const 12))
    using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def]
  field_simp
  nlinarith [congrArg (fun x : ℝ => z^3*x) (sq_sqrt hz.1.le)]

theorem exercise_7_2_18_b :
    triple 0 1 (fun _ => 0) (fun x => 1-x) (fun _ _ => 0) (fun x y => x^2+y^2)
      (fun _ _ _ => 1) (1/6) := by
  refine layers (fun x y => x^2+y^2) ?_ ?_
  · intro x _ y _; simpa using constant (show 0 ≤ x^2+y^2 by positivity) 1
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => x^2*(1-x)+(1-x)^3/3) ?_ ?_
  · intro x hx
    convert! quadratic (sub_nonneg.mpr hx.2) 1 0 (x^2) using 1
    all_goals first | funext y; ring! | ring!
  refine calcArea (fun x => x^3/3-x^4/4-(1-x)^4/12) zero_le_one (by fun_prop) ?_ (by norm_num)
  intro x _
  have d := hasDerivAt_id' x
  convert! (((d.pow 3).div_const 3).sub ((d.pow 4).div_const 4)).sub
    (((d.const_sub 1).pow 4).div_const 12) using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring

theorem exercise_7_2_18_c :
    triple 0 2 (fun _ => 0) (fun x => x^2) (fun _ _ => 0) (fun _ y => y^2)
      (fun _ _ _ => 1) (128/21) := by
  refine layers (fun _ y => y^2) (fun _ _ y _ => by simpa using constant (sq_nonneg y) 1) ?_
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => 1/3*x^6) ?_ ?_
  · intro x _
    convert! power (sq_nonneg x) 1 2 using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring
  convert! power (by norm_num : (0:ℝ) ≤ 2) (1/3) 6 using 1; norm_num

theorem exercise_7_2_11_d :
    triple 0 1 (fun _ => 0) (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1)
      (fun x y z => x^2*y^3*z*exp (x*y^2*z^2)) ((exp 1-5/2)/4) := by
  refine layers (fun x y => x*y*(exp (x*y^2)-1)/2) ?_ ?_
  · intro x _ y _
    refine calcArea (fun z => x*y*exp (x*y^2*z^2)/2) zero_le_one (by fun_prop) ?_ (by simp; ring)
    intro z _
    convert! (((((hasDerivAt_id' z).pow 2).const_mul (x*y^2)).exp).const_mul (x*y)).div_const 2
      using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => (exp x-x-1)/4) ?_ ?_
  · intro x _
    refine calcArea (fun y => (exp (x*y^2)-x*y^2)/4) zero_le_one (by fun_prop) ?_ (by simp; ring)
    intro y _
    have d := ((hasDerivAt_id' y).pow 2).const_mul x
    convert! (d.exp.sub d).div_const 4 using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring
  refine calcArea (fun x => (exp x-x^2/2-x)/4) zero_le_one (by fun_prop) ?_ (by norm_num; ring)
  intro x _
  have d := hasDerivAt_id' x
  convert! (((hasDerivAt_exp x).sub ((d.pow 2).div_const 2)).sub d).div_const 4
    using 1 <;> norm_num [Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,Pi.div_def] <;> ring

abbrev SimplexFirstMoment := @exercise_7_2_17_a -- 493:55-62
abbrev ExponentialUnderQuadraticRoof := @exercise_7_2_17_b -- 493:63-69
abbrev ConicalProductMoment := @exercise_7_2_17_c -- 493:70-82
abbrev RootAndSquareWalls := @exercise_7_2_17_d -- 493:83-90
abbrev TriangularQuadraticRoof := @exercise_7_2_18_b -- 493:95-97
abbrev TwiceSquaredRoof := @exercise_7_2_18_c -- 493:98-100
abbrev CubicalExponentialMoment := @exercise_7_2_11_d -- 493:3-7
end Trench.IntroductionToRealAnalysis.Chapter07
