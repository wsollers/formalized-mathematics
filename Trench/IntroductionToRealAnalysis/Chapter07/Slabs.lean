import Trench.IntroductionToRealAnalysis.Chapter07.Moments
import Trench.IntroductionToRealAnalysis.Chapter07.Substitution

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Matrix Set
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : X ι} {A : Matrix ι ι ℝ}

abbrev slabs (A : Matrix ι ι ℝ) (a b : X ι) := {x | A *ᵥ x ∈ Icc a b}

lemma inverseData (e : A.det ≠ 0) (a b : X ι) :
    A⁻¹.det = A.det⁻¹ ∧ A⁻¹.toLin' '' Icc a b = slabs A a b := by
  have d := isUnit_iff_ne_zero.mpr e
  refine ⟨(eq_inv_of_mul_eq_one_left (A.det_nonsing_inv_mul_det d)),?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change A *ᵥ (A⁻¹ *ᵥ y) ∈ Icc a b
    rwa [mulVec_mulVec,A.mul_nonsing_inv d,one_mulVec]
  intro hx
  refine ⟨A *ᵥ x,hx,?_⟩
  change A⁻¹ *ᵥ (A *ᵥ x) = x
  rw [mulVec_mulVec,A.nonsing_inv_mul d,one_mulVec]

theorem exercise_7_3_24_a (e : A.det ≠ 0) (h : a ≤ b) :
    Jordan (slabs A a b) ∧ Lebl.BasicAnalysis2.Chapter10.Content (slabs A a b) = BoxVolume a b / |A.det| := by
  obtain ⟨d,w⟩ := inverseData e a b
  obtain ⟨j,v⟩ := proposition_10_7_1 A⁻¹.toLin' isCompact_Icc.isBounded (convex_Icc a b)
  rw [w] at j v
  rw [LinearMap.det_toLin',d,abs_inv,
    contentVolume (fromBoundary isCompact_Icc.isBounded (boxNull a b)),(volumes h).1] at v
  exact ⟨j,by rw [v,div_eq_inv_mul]⟩

-- The displayed inequalities use the same lower endpoint on every row.
theorem p527_l34 {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (u v : X (Fin (n+1))) (e : M.det ≠ 0) (h : ∀ i, u 0 ≤ v i) :
    let T := {x | ∀ i, (M *ᵥ x) i ∈ Set.Icc (u 0) (v i)}
    Jordan T ∧ Lebl.BasicAnalysis2.Chapter10.Content T = (∏ i, (v i-u 0)) / |M.det| := by
  intro T
  have w : T = slabs M (fun _ => u 0) v := by
    ext x; simp [T,slabs,Pi.le_def,forall_and]
  rw [w]
  exact exercise_7_3_24_a (a := fun _ => u 0) (b := v) e h

theorem p527_l35 [Nonempty ι] (A : Matrix ι ι ℝ) (h : ¬ a ≤ b) :
    slabs A a b = ∅ ∧ Jordan (slabs A a b) ∧ Lebl.BasicAnalysis2.Chapter10.Content (slabs A a b) = 0 := by
  have e : slabs A a b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact h (hx.1.trans hx.2)
  rw [e]
  exact ⟨rfl,exercise_7_3_2.mp (example_7_1_3 finite_empty)⟩

lemma linearFormula {s : Set (X ι)} (k : IsCompact s) (j : Jordan s) (e : A.det ≠ 0)
    {f : X ι → ℝ} (c : ContinuousOn f (A.toLin' '' s)) :
    OnRegion (A.toLin' '' s) f ∧
    RegionInt (A.toLin' '' s) f = |A.det| * ∫ x in s, f (A *ᵥ x) := by
  let L := A.toLin'.toContinuousLinearMap
  have v (x : X ι) : Jac L x = A.det := by
    rw [Jac,p134_l65,L.fderiv]
    exact LinearMap.det_toLin' A
  have h : chart L s := by
    refine ⟨univ,isOpen_univ,subset_univ _,L.contDiff.contDiffOn,?_,by simp [v,e]⟩
    intro x _ y _ p
    have b : A *ᵥ x = A *ᵥ y := p
    have z := congrArg (fun t => A⁻¹ *ᵥ t) b
    simpa [mulVec_mulVec,A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr e)] using z
  obtain ⟨r,t,w⟩ := theorem_7_3_8 (g := L) k j h c
  rw [regionBridge j t] at w
  simp_rw [v] at w
  rw [integral_mul_const,mul_comm] at w
  exact ⟨r,w⟩

theorem exercise_7_3_24_b_corrected (e : A.det ≠ 0) (h : a ≤ b) (c : X ι) :
    let f := fun x : X ι => c ⬝ᵥ x
    let d := Aᵀ⁻¹ *ᵥ c
    OnRegion (slabs A a b) f ∧
      RegionInt (slabs A a b) f = Lebl.BasicAnalysis2.Chapter10.Content (slabs A a b)/2 * ∑ i, d i*(a i+b i) := by
  intro f d
  obtain ⟨ne,w⟩ := inverseData e a b
  have v := linearFormula (f := f) (A := A⁻¹) isCompact_Icc
    (fromBoundary isCompact_Icc.isBounded (boxNull a b)) (by rw [ne]; exact inv_ne_zero e)
    (by unfold f dotProduct; fun_prop)
  have k (x : X ι) : f (A⁻¹ *ᵥ x) = ∑ i, d i*x i := by
    unfold f d; rw [dotProduct_mulVec,← transpose_nonsing_inv,mulVec_transpose]; rfl
  simp_rw [k] at v
  rw [w,ne,abs_inv,linearMoment h] at v
  exact ⟨v.1,by rw [v.2,(exercise_7_3_24_a e h).2]; ring⟩

theorem exercise_7_3_9 {a b c d l u p q : ℝ} (e : a*d-b*c ≠ 0) (h : l < u) (k : p < q) :
    let S := {x : X (Fin 2) | a*x 0+b*x 1 ∈ Icc l u ∧ c*x 0+d*x 1 ∈ Icc p q}
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = (u-l)*(q-p)/|a*d-b*c| := by
  intro S
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]
  have m : A.det = a*d-b*c := by simp [A,det_fin_two]
  have z : S = slabs A ![l,p] ![u,q] := by
    ext x
    simp [S,slabs,A,Pi.le_def,Fin.forall_fin_two,mulVec,dotProduct,Fin.sum_univ_two]
    tauto
  rw [z]
  simpa [BoxVolume,p091_l17,Fin.prod_univ_two,m] using exercise_7_3_24_a
    (A := A) (by rwa [m]) (show (![l,p] : X (Fin 2)) ≤ ![u,q] by
      intro i; fin_cases i <;> simp [h.le,k.le])

theorem exercise_7_3_10 :
    let S := slabs (!![2,3,-2;-1,5,0;-2,4,0] : Matrix (Fin 3) (Fin 3) ℝ) ![1,5,1] ![2,7,6]
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = 5/6 := by
  intro S
  have p := exercise_7_3_24_a (A := !![2,3,-2;-1,5,0;-2,4,0])
    (by norm_num [Matrix.cons_val_two,det_fin_three]) (show (![1,5,1] : X (Fin 3)) ≤ ![2,7,6] by
      intro i; fin_cases i <;> norm_num)
  refine ⟨p.1,p.2.trans ?_⟩
  norm_num [BoxVolume,p091_l17,Fin.prod_univ_three,Matrix.cons_val_two,det_fin_three]

theorem example_7_3_6 :
    let S := slabs (!![1,1;1,-2] : Matrix (Fin 2) (Fin 2) ℝ) ![1,0] ![2,3]
    let f := fun x : X (Fin 2) => x 0+4*x 1
    OnRegion S f ∧ RegionInt S f = 3/2 := by
  intro S f
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,-2]
  have e : A.det ≠ 0 := by norm_num [A,det_fin_two]
  have h : (![1,0] : X (Fin 2)) ≤ ![2,3] := by intro i; fin_cases i <;> norm_num
  have d : Aᵀ⁻¹ *ᵥ ![1,4] = ![2,-1] := by
    have k : Aᵀ *ᵥ ![2,-1] = ![1,4] := by
      ext i; fin_cases i <;> norm_num [A,mulVec,dotProduct,Fin.sum_univ_two]
    rw [← k,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rwa [det_transpose])),
      one_mulVec]
  have v := exercise_7_3_24_b_corrected e h ![1,4]
  dsimp only at v
  rw [d,(exercise_7_3_24_a e h).2] at v
  norm_num [A,det_fin_two,dotProduct,Fin.sum_univ_two,BoxVolume,p091_l17,Fin.prod_univ_two] at v
  exact v

abbrev ParallelSlabMeasure := @exercise_7_3_24_a -- 527:31-37
abbrev SingleSlabFloor := @p527_l34 -- 527:31-37
abbrev InconsistentSlabsAreEmpty := @p527_l35 -- 527:34-37
abbrev TransposedInverseMoment := @exercise_7_3_24_b_corrected -- 527:38-71
abbrev TwoStripArea := @exercise_7_3_9 -- 525:33-39
abbrev ThreeStripContent := @exercise_7_3_10 -- 525:40-44
abbrev SkewParallelogramMoment := @example_7_3_6 -- 519:84-521:48
end Trench.IntroductionToRealAnalysis.Chapter07
