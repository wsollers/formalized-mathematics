import Bridger.RealAnalysisConstructive.Chapter01.LimitOrder

namespace Bridger.RealAnalysisConstructive.Chapter01

def strictSquares (q : ℚ) : Fam := {I | 0 < I.fst ∧ I.fst^2 < q ∧ q < I.snd^2}
lemma strictSub {q : ℚ} (p : 0 < q) : strictSquares q ⊆ (squareR q p).boxes :=
  fun _ i => ⟨i.1,i.2.1.le,i.2.2.le⟩
theorem p080_l04 {q : ℚ} (p : 0 < q) : good (strictSquares q) ∧ compatible (strictSquares q) (squareR q p).boxes := by
  have f := (squareR q p).valid
  refine ⟨⟨?_,fun _ i _ j => f.2 _ (strictSub p i) _ (strictSub p j)⟩,fun _ i => f.2 _ (strictSub p i)⟩
  intro e h
  obtain ⟨I,i,u⟩ := f.1 _ (half_pos h)
  obtain ⟨a,b,c⟩ : 0 < I.fst ∧ I.fst^2 ≤ q ∧ q ≤ I.snd^2 := i
  let d := min (I.fst/2) (e/4)
  have t : 0 < d := lt_min (half_pos a) (by positivity)
  have x : d ≤ I.fst/2 := min_le_left _ _
  have y : d ≤ e/4 := min_le_right _ _
  have z := I.fst_le_snd
  refine ⟨box (I.fst-d) (I.snd+d) (by linarith),?_,?_⟩
  · change 0 < I.fst-d ∧ (I.fst-d)^2 < q ∧ q < (I.snd+d)^2
    exact ⟨by linarith,(pow_lt_pow_left₀ (by linarith) (by linarith) (by decide : 2 ≠ 0)).trans_le b,
      c.trans_lt (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide : 2 ≠ 0))⟩
  · simp only [width,box] at u ⊢; linarith
def strictRoot (q : ℚ) (p : 0 < q) : Number := ⟨strictSquares q,(p080_l04 p).1⟩
lemma rootEq {q : ℚ} (p : 0 < q) : val (strictRoot q p) = val (squareR q p) :=
  realEq.mp (show strictRoot q p ≈ squareR q p from (p080_l04 p).2)
def rootSpan : RBox := ⟨strictRoot 2 (by norm_num),strictRoot 3 (by norm_num),by
  rw [realLe,rootEq,rootEq]; change val sqrtTwo ≤ val sqrtThree
  nlinarith [twoBounds.1,twoBounds.2,threeBounds.1,threeBounds.2]⟩
def closerRoots := box (7/5) (7/4) (by norm_num)
theorem exercise_1_7_1 : spreads seed rootSpan ∧ spreads closerRoots rootSpan ∧ width closerRoots < 1 := by
  have h : (7/5:ℝ) ≤ val sqrtTwo := by nlinarith [twoBounds.1,twoBounds.2]
  have t : val sqrtThree ≤ (7/4:ℝ) := by nlinarith [threeBounds.1,threeBounds.2]
  unfold sqrtTwo at h; unfold sqrtThree at t
  norm_num [spreads,realLe,rootSpan,seed,closerRoots,width,box,rootEq]
  all_goals grind
theorem p078_l35 {S : RFam} (i : rootSpan ∈ S) : seed ∈ limitBoxes S ∧ closerRoots ∈ limitBoxes S :=
  ⟨⟨rootSpan,i,exercise_1_7_1.1⟩,⟨rootSpan,i,exercise_1_7_1.2.1⟩⟩
def aroundRoot : RBox :=
  let r := strictRoot 2 (by norm_num)
  ⟨r-1,r+1,by simp only [realLe,valAdd,valSub,valOne]; linarith⟩
theorem exercise_1_7_2 :
    let U := box (414/1000) (2415/1000) (by norm_num)
    spreads U aroundRoot ∧ width U < 2.01 ∧ ∀ V, spreads V aroundRoot → 2 ≤ width V := by
  intro U
  have h : 1414/1000 ≤ val sqrtTwo := by nlinarith [twoBounds.1,twoBounds.2]
  have t : val sqrtTwo ≤ 1415/1000 := by nlinarith [twoBounds.1,twoBounds.2]
  unfold sqrtTwo at h t
  refine ⟨?_,by norm_num [U,width,box],?_⟩
  · norm_num [spreads,aroundRoot,realLe,U,box,rootEq]; constructor <;> linarith
  · intro V v
    simp only [spreads,aroundRoot,realLe,valEmbed,valOne,valAdd,valSub] at v
    unfold width; exact_mod_cast (show (2:ℝ) ≤ (V.snd:ℝ)-V.fst by linarith [v.1,v.2])
theorem exercise_1_7_3 (I : RBox) {E : Number} (p : 0 < E) :
    ∃ U, spreads U I ∧ embed (width U) < lengthR I + E := by
  obtain ⟨r,s,t,u,v,w⟩ := exercise_1_6_1 I.ordered p
  exact ⟨box r s t,⟨u,v⟩,w⟩

def cubedR (X : Number) := X*X*X
def realCubes : RFam := {I | cubedR I.lo ≤ embed 2 ∧ embed 2 ≤ cubedR I.hi}
theorem p077_l37 : allR realCubes cubeTwo := by
  have t : val cubeTwo ^ 3 = 2 := by
    have e := realEq.mp (show cubeTwo*cubeTwo*cubeTwo ≈ embed 2 from p058_l27.1)
    norm_num at e; linarith
  have m : StrictMono (fun x : ℝ => x^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
  intro I i
  change cubedR I.lo ≤ embed 2 ∧ embed 2 ≤ cubedR I.hi at i
  norm_num [cubedR,realLe] at i
  rw [memVal]; constructor <;> apply m.le_iff_le.mp <;> dsimp <;> linarith [i.1,i.2]
theorem exercise_1_7_4 : limiting realCubes ∧ converges realCubes cubeTwo ∧
    ∀ Y, allR realCubes Y → Y ≈ cubeTwo := by
  have t : cubedR cubeTwo ≈ embed 2 := p058_l27.1
  have a : pointR cubeTwo ∈ realCubes := ⟨weakOf t,weakOf (compatibleFlip t)⟩
  have f : fineR realCubes := fun E p =>
    ⟨pointR cubeTwo,a,by simpa [realLt,lengthR,pointR] using p⟩
  exact ⟨⟨f,commonCons p077_l37⟩,p081_l04.mpr ⟨f,p077_l37⟩,fun _ b => proposition_1_7_7 f b p077_l37⟩

abbrev StrictRootBoxes := @p080_l04
abbrev OverspreadRoots := @exercise_1_7_1
abbrev TwoOverspreads := @p078_l35
abbrev OverspreadTranslate := @exercise_1_7_2
abbrev OverspreadArbitrary := @exercise_1_7_3
abbrev RealCubeFamily := @realCubes
abbrev CommonCubeRoot := @p077_l37
abbrev CubicLimit := @exercise_1_7_4

end Bridger.RealAnalysisConstructive.Chapter01
