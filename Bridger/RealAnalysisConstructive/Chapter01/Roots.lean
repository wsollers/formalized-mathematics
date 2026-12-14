import Bridger.RealAnalysisConstructive.Chapter01.FineExercises

namespace Bridger.RealAnalysisConstructive.Chapter01

def mid (I : Q) := (I.fst + I.snd)/2
def bisect (p : ℚ → ℚ) (r : ℚ) (I : Q) :=
  if p (mid I) ≤ r then box (mid I) I.snd (by unfold mid; linarith [I.fst_le_snd])
  else box I.fst (mid I) (by unfold mid; linarith [I.fst_le_snd])
def encloses (p : ℚ → ℚ) (r : ℚ) (I : Q) := p I.fst ≤ r ∧ r ≤ p I.snd
def halves (p : ℚ → ℚ) (r : ℚ) (I : Q) : ℕ → Q
  | 0 => I
  | n+1 => bisect p r (halves p r I n)

theorem p055_l32 {p : ℚ → ℚ} {r : ℚ} {I : Q} (h : encloses p r I) :
    let J := bisect p r I
    encloses p r J ∧ J ≤ I ∧ width J = width I/2 := by
  have a := I.fst_le_snd
  unfold encloses at h
  simp only [bisect]; split <;> simp only [encloses,NonemptyInterval.le_def,width,box,mid] <;> grind

lemma arbitrarilySmall {p : ℚ → ℚ} {r : ℚ} {I : Q} (h : encloses p r I) (e : ℚ) (he : 0 < e) :
    ∃ J, encloses p r J ∧ J ≤ I ∧ width J < e := by
  have a (n : ℕ) : let J := halves p r I n;
      encloses p r J ∧ J ≤ I ∧ width J = width I*(1/2)^n := by
    induction n with
    | zero => simpa [halves] using h
    | succ n ih =>
      obtain ⟨u,v,w⟩ := p055_l32 ih.1
      exact ⟨u,v.trans ih.2.1,by rw [halves,w,ih.2.2,pow_succ]; ring⟩
  have w := width_nn I
  obtain ⟨n,t⟩ := exists_pow_lt_of_lt_one (show 0 < e/(width I+1) by positivity) (show (1:ℚ)/2 < 1 by norm_num)
  refine ⟨_,(a n).1,(a n).2.1,?_⟩
  rw [(a n).2.2]
  linarith [(lt_div_iff₀ (by positivity : 0 < width I+1)).mp t,show (0:ℚ) < (1/2)^n by positivity]

abbrev exercise_1_3_10_a := exercise_1_2_7
abbrev seed := box 1 2 (by norm_num)
lemma seedCube : encloses (· ^ 3) 2 seed := by norm_num [seed,encloses,box]
theorem exercise_1_3_10_b : localized cubeFam seed := fun e he => arbitrarilySmall seedCube e he

theorem p055_l41 {I : Q} (i : I ≤ seed) : I.snd^3-I.fst^3 ≤ 12 * width I := by
  change 1 ≤ I.fst ∧ I.snd ≤ 2 at i
  have h := I.fst_le_snd
  have a : 0 ≤ I.fst := by linarith [i.1]
  have b := a.trans h
  have k := h.trans i.2
  rw [show I.snd^3-I.fst^3 = (I.snd^2+I.fst*I.snd+I.fst^2)*width I by unfold width; ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul k i.2 b (by norm_num),
    pow_le_pow_left₀ b i.2 2,pow_le_pow_left₀ a k 2]) (width_nn I)

lemma cubeTight {e : ℚ} (he : 0 < e) : ∃ I ∈ cubeFam, I.snd^3 - I.fst^3 < e := by
  obtain ⟨I,i,k,w⟩ := exercise_1_3_10_b (e/12) (by positivity)
  exact ⟨I,i,by linarith [p055_l41 k]⟩
theorem example_1_3_16 : good cubeFam ∧ cubeFam = saturate cubeFam := by
  refine ⟨⟨toFine exercise_1_3_10_b,exercise_1_2_7⟩,Set.Subset.antisymm (satSubset exercise_1_2_7) ?_⟩
  intro I h
  constructor
  · by_contra! k; obtain ⟨J,j,w⟩ := cubeTight (sub_pos.mpr k)
    have a : I.fst^3 ≤ J.snd^3 := cubeStrict.monotone (cross (h _ j))
    linarith [show J.fst^3 ≤ 2 from j.1]
  · by_contra! k; obtain ⟨J,j,w⟩ := cubeTight (sub_pos.mpr k)
    have a : J.fst^3 ≤ I.snd^3 := cubeStrict.monotone (cross (meet_flip (h _ j)))
    linarith [show 2 ≤ J.snd^3 from j.2]
theorem exercise_1_3_10_c {x : ℚ} (h : common cubeFam x) : x^3 = 2 := by
  have a : pt x ∈ saturate cubeFam := fun _ i => ⟨x,left (pt x),h _ i⟩
  rw [← example_1_3_16.2] at a
  exact le_antisymm a.1 a.2

theorem p056_l10 {I : Q} (h : I ∈ cubeFam) (a : I.fst ≤ 0) : ∃ J ∈ cubeFam, J ≤ I ∧ J.toProd = (1,I.snd) :=
  ⟨box 1 I.snd (cubeStrict.le_iff_le.mp ((by norm_num : (1:ℚ)^3 ≤ 2).trans h.2)),
    ⟨by norm_num [box],h.2⟩,⟨a.trans zero_le_one,le_rfl⟩,rfl⟩

lemma cubeCut {I J : Q} (i : I ∈ cubeFam) (j : J ∈ cubeFam) :
    cut (exercise_1_2_7 _ i _ j) ∈ cubeFam := by
  change (max I.fst J.fst)^3 ≤ 2 ∧ 2 ≤ (min I.snd J.snd)^3
  exact ⟨(spanEnds _ _ (fun z => z^3 ≤ 2) i.1 j.1).2,(spanEnds _ _ (fun z => 2 ≤ z^3) i.2 j.2).1⟩
lemma cutLeft {I J : Q} (h : meet I J) : cut h ≤ I := ⟨le_max_left _ _,min_le_left _ _⟩
lemma cutRight {I J : Q} (h : meet I J) : cut h ≤ J := ⟨le_max_right _ _,min_le_right _ _⟩
theorem p056_l03 {I : Q} (h : I ∈ cubeFam) :
    box (I.fst^3) (I.snd^3) (cubeStrict.monotone I.fst_le_snd) ∈
      liftTwo times (liftTwo times cubeFam cubeFam) cubeFam := by
  rcases le_total 0 I.fst with a|a
  · refine ⟨_,⟨I,h,I,h,rfl⟩,I,h,?_⟩
    obtain ⟨u,v⟩ := p031_l30 I I a a
    have p : 0 ≤ (times I I).fst := by rw [u]; exact mul_self_nonneg _
    rw [p029_l31,(p031_l30 _ _ p a).1,(p031_l30 _ _ p a).2,u,v]
    simp [box,pow_succ]
  · have b : 1 ≤ I.snd := cubeStrict.le_iff_le.mp ((by norm_num : (1:ℚ)^3 ≤ 2).trans h.2)
    have s : 0 < I.snd := by linarith
    let L := box 1 I.snd b
    have l : L ∈ cubeFam := ⟨by norm_num [L,box],h.2⟩
    let r := I.fst^3/I.snd^2
    have z : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simpa using cubeStrict.monotone a) (sq_nonneg _)
    let K := box r I.snd (z.trans s.le)
    have k : K ∈ cubeFam := ⟨(cubeStrict.monotone z).trans (by norm_num),h.2⟩
    have q : (times L L).fst = 1 ∧ (times L L).snd = I.snd^2 := by
      simpa [L,box,sq] using p031_l30 L L (show (0:ℚ) ≤ 1 by norm_num) (show (0:ℚ) ≤ 1 by norm_num)
    have p : I.snd^2*r = I.fst^3 := by unfold r; field_simp
    have m : 1 ≤ I.snd^2 := by nlinarith
    have x := mul_le_mul_of_nonpos_right m z
    have y := mul_le_mul_of_nonneg_right m s.le
    refine ⟨_,⟨L,l,L,l,rfl⟩,K,k,?_⟩
    have ends (U V : Q) : (times U V).fst = min (min (U.fst*V.fst) (U.fst*V.snd))
        (min (U.snd*V.fst) (U.snd*V.snd)) ∧
        (times U V).snd = max (max (U.fst*V.fst) (U.fst*V.snd))
        (max (U.snd*V.fst) (U.snd*V.snd)) := by
      simp [times,inf_eq_min,sup_eq_max,spanQ,box]
    rw [p029_l31,(ends _ _).1,(ends (times L L) K).2,q.1,q.2]
    change min (min (1*r) (1*I.snd)) (min (I.snd^2*r) (I.snd^2*I.snd)) = I.fst^3 ∧
      max (max (1*r) (1*I.snd)) (max (I.snd^2*r) (I.snd^2*I.snd)) = I.snd^3
    rw [pow_succ I.snd 2]; grind
theorem exercise_1_3_10_d : common (liftTwo times (liftTwo times cubeFam cubeFam) cubeFam) 2 := by
  rintro _ ⟨_,⟨I,i,J,j,rfl⟩,K,k,rfl⟩
  let D := cut (exercise_1_2_7 _ i _ j)
  let E := cut (exercise_1_2_7 D (cubeCut i j) K k)
  have h : E ∈ cubeFam := cubeCut (cubeCut i j) k
  have m : times (times E E) E ≤ times (times I J) K :=
    timesMono (timesMono ((cutLeft _).trans (cutLeft _)) ((cutLeft _).trans (cutRight _))) (cutRight _)
  apply memUp m
  have a := (prodMem (prodMem (left E) (left E)) (left E)).1
  have b := (prodMem (prodMem (right E) (right E)) (right E)).2
  exact ⟨a.trans (by simpa [pow_succ] using h.1),(by simpa [pow_succ] using h.2 : 2 ≤ E.snd*E.snd*E.snd).trans b⟩
theorem exercise_1_3_10_e : (∀ x : ℚ, x^3 ≠ 2) ∧ ¬∃ x, common cubeFam x := by
  have p (x : ℚ) (h : x^3 = 2) : False := by
    have a : 1 < x := cubeStrict.lt_iff_lt.mp (show (1:ℚ)^3 < x^3 by rw [h]; norm_num)
    have b : x < 2 := cubeStrict.lt_iff_lt.mp (show x^3 < (2:ℚ)^3 by rw [h]; norm_num)
    refine irrational_nrt_of_notint_nrt 3 2 (show (x:ℝ)^3 = (↑(2:ℤ) : ℝ) by exact_mod_cast h) ?_ (by decide) ⟨x,rfl⟩
    rintro ⟨z,k⟩
    have u : (1:ℝ) < z := k ▸ (show (1:ℝ) < x by exact_mod_cast a)
    have v : (z:ℝ) < 2 := k ▸ (show (x:ℝ) < 2 by exact_mod_cast b)
    have : (1:ℤ) < z := by exact_mod_cast u
    have : z < 2 := by exact_mod_cast v
    omega
  exact ⟨p,fun ⟨x,h⟩ => p x (exercise_1_3_10_c h)⟩
theorem p041_l22 : consistent cubeFam ∧ cubeFam.Infinite ∧ ¬∃ x, common cubeFam x :=
  ⟨exercise_1_2_7,fun h => exercise_1_3_10_e.2 (proposition_1_2_9 h exercise_1_2_7),exercise_1_3_10_e.2⟩
theorem exercise_1_3_10_f : let D := halves (· ^ 3) 2 seed;
    (D 1).toProd = (1,3/2) ∧ (D 2).toProd = (5/4,3/2) ∧
    (D 7).toProd = (161/128,81/64) ∧ width (D 7) < 1/100 := by decide

theorem exercise_1_4_3 {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : 0 < r) :
    good {I | 0 < I.fst ∧ encloses (· ^ n) r I} := by
  let I := box (min 1 r) (max 1 r) ((min_le_left _ _).trans (le_max_left _ _))
  have p : 0 < I.fst := lt_min one_pos hr
  have h : encloses (· ^ n) r I :=
    ⟨(pow_le_of_le_one p.le (min_le_left _ _) hn.ne').trans (min_le_right _ _),
      (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hn.ne')⟩
  have k (X Y : Q) (x : 0 < X.fst ∧ encloses (· ^ n) r X) (y : 0 < Y.fst ∧ encloses (· ^ n) r Y) :
      X.fst ≤ Y.snd := le_of_not_gt fun t =>
    (pow_lt_pow_left₀ t (y.1.le.trans Y.fst_le_snd) hn.ne').not_ge (x.2.1.trans y.2.2)
  refine ⟨?_,fun X x Y y => proposition_1_2_2.mpr ⟨k X Y x y,k Y X y x⟩⟩
  intro e he; obtain ⟨J,j,u,w⟩ := arbitrarilySmall h e he
  exact ⟨J,⟨p.trans_le u.1,j⟩,w⟩

abbrev BisectionStep := @p055_l32
abbrev CubicFamilyConsistent := @exercise_1_3_10_a
abbrev CubicFamilyFine := @exercise_1_3_10_b
abbrev CubeWidthControl := @p055_l41
abbrev MaximalCubeFamily := @example_1_3_16
abbrev CommonCube := @exercise_1_3_10_c
abbrev TrimCube := @p056_l10
abbrev AllTripleProducts := @exercise_1_3_10_d
abbrev NoRationalCube := @exercise_1_3_10_e
abbrev InfiniteConsistency := @p041_l22
abbrev SevenBisections := @exercise_1_3_10_f
abbrev PositiveRootProject := @exercise_1_4_3

abbrev DiagonalCubeBracket := @p056_l03

end Bridger.RealAnalysisConstructive.Chapter01
