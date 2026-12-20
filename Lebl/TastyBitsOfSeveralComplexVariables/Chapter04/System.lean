import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Transform
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Complex Function Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Real
variable {n : ℕ} {U : Set (Space n)} {x : Space n} {f g : Space n → ℂ}

def axis (i : Fin n) : ℂ →L[ℝ] Space n :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1 : Space n)).restrictScalars ℝ

lemma axis_eq (i : Fin n) (w : ℂ) : axis i w = Pi.single i w := by
  funext j
  by_cases e : j = i <;> simp [axis,e,Pi.single_apply]

lemma axis_norm (i : Fin n) (w : ℂ) : ‖axis i w‖ = ‖w‖ := by
  simp [axis_eq,Pi.norm_single]

def p132_l28 (i : Fin n) := barred (axis i 1) (axis i (-I))
abbrev DzAt := @p132_l28
def p132_l37 (i : Fin n) := barred (axis i 1) (axis i I)
abbrev BarredCoefficient := @p132_l37
abbrev B := @p132_l37

lemma slice_diff (d : DifferentiableAt ℝ f x) (i : Fin n) :
    fderiv ℝ (slice f x i) (x i) = (fderiv ℝ f x).comp (axis i) := by
  have e : (fun t => update x i t) = fun t => axis i t + update x i 0 := by
    funext t j
    by_cases a : j = i <;> simp [axis_eq,a,Pi.single_apply,update_of_ne]
  have h : HasFDerivAt (fun t => update x i t) (axis i) (x i) := by
    rw [e]; exact (axis i).hasFDerivAt.add_const _
  have a : DifferentiableAt ℝ f (update x i (x i)) := by simpa using d
  simpa [slice,comp_def] using! (a.hasFDerivAt.comp _ h).fderiv

theorem p132_l18 (d : DifferentiableAt ℝ f x) (v : Space n) :
    fderiv ℝ f x v = ∑ i, (DzAt i f x * v i + B i f x * conj (v i)) := by
  have e : ∑ i, axis i (v i) = v := by
    funext i; simp [axis_eq,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa [Chapter00.Dz,Chapter00.Dbar,Chapter00.p007_l49,Chapter00.p007_l61,
    slice_diff d,DzAt,B,p132_l28,p132_l37,barred,sub_eq_add_neg]
      using p130_l31 (slice f x i) (x i) (v i)
abbrev SplitSeveralDifferential := @p132_l18

theorem p132_l43 (o : IsOpen U) (h : ContDiffOn ℝ 1 f U) :
    DifferentiableOn ℂ f U ↔ ∀ z ∈ U, ∀ i, B i f z = 0 := by
  have e (z) (hz : z ∈ U) (i : Fin n) : p015_l06 i f z = B i f z := by
    unfold p015_l06 Chapter00.Dbar Chapter00.p007_l61
    rw [slice_diff (h.differentiableOn_one.differentiableAt (o.mem_nhds hz))]
    rfl
  exact ⟨fun d z hz i => (e z hz i) ▸ ((p015_l30 o).mp (of_joint o d)).2 z hz i,
    fun b => joint o ((p015_l30 o).mpr ⟨h,fun z hz i => (e z hz i).trans (b z hz i)⟩)⟩
abbrev BarKernelOnOpen := @p132_l43

abbrev p132_l49 (n : ℕ) := Fin n → Space n → ℂ
abbrev FormOne := p132_l49

def p132_l44 (U : Set (Space n)) (g : FormOne n) (ψ : Space n → ℂ) :=
  ContDiffOn ℝ ∞ ψ U ∧ ∀ i, EqOn (B i ψ) (g i) U
abbrev Solves := @p132_l44

def p132_l58 (U : Set (Space n)) (g : FormOne n) :=
  ∀ i j, EqOn (B i (g j)) (B j (g i)) U
abbrev Compatible := @p132_l58

lemma smooth_bar (o : IsOpen U) (h : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (B i f) U := by
  have d := (contDiffOn_infty_iff_fderiv_of_isOpen o).mp h |>.2
  exact ((d.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (d.clm_apply contDiffOn_const))).div_const _

lemma bar_local (e : f =ᶠ[𝓝 x] g) (i : Fin n) : B i f x = B i g x := by
  simp only [B,p132_l37,barred,e.fderiv_eq]

lemma bar_mul (d : DifferentiableAt ℝ f x) (a : DifferentiableAt ℝ g x) (i : Fin n) :
    B i (fun y => f y * g y) x = B i f x * g x + f x * B i g x := by
  change B i (f*g) x = _
  simp [B,p132_l37,barred,fderiv_mul d a]; ring

lemma bar_sub (d : DifferentiableAt ℝ f x) (a : DifferentiableAt ℝ g x) (i : Fin n) :
    B i (fun y => f y - g y) x = B i f x - B i g x := by
  change B i (f-g) x = _
  simp [B,p132_l37,barred,fderiv_sub d a]; ring

lemma bar_smul (d : DifferentiableAt ℝ f x) (a : ℂ) (i : Fin n) :
    B i (fun y => a * f y) x = a * B i f x := by
  simp [bar_mul (differentiableAt_const a) d,show B i (fun _ => a) x = 0 by
    simp [B,p132_l37,barred]]

lemma bar_commute (h : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    B i (B j f) x = B j (B i f) x := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  have a (v : Space n) :
      HasFDerivAt (fun y => fderiv ℝ f y v) (H.flip v) x := by
    simpa [H] using (d.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)
  have e (k : Fin n) (v : Space n) : fderiv ℝ (B k f) x v =
      (H v (axis k 1) + I * H v (axis k I)) / 2 := by
    have der := ((a (axis k 1)).add ((a (axis k I)).const_mul I)).mul_const ((2:ℂ)⁻¹)
    simp only [B,p132_l37,barred,div_eq_mul_inv]
    erw [der.fderiv]
    simp [mul_comm]; ring
  have s : ∀ a b, H a b = H b a := h.isSymmSndFDerivAt (by simp)
  change (fderiv ℝ (B j f) x (axis i 1) + I * fderiv ℝ (B j f) x (axis i I)) / 2 =
    (fderiv ℝ (B i f) x (axis j 1) + I * fderiv ℝ (B i f) x (axis j I)) / 2
  rw [e,e,e,e,s (axis i 1) (axis j 1),s (axis i I) (axis j 1),
    s (axis i 1) (axis j I),s (axis i I) (axis j I)]
  ring

theorem p132_l50 {g : FormOne n} (o : IsOpen U) (h : Solves U g f) : Compatible U g := by
  intro i j x hx
  have e (k) := (h.2 k).eventuallyEq_of_mem (o.mem_nhds hx)
  rw [← bar_local (e j) i,← bar_local (e i) j]
  exact bar_commute ((h.1.contDiffAt (o.mem_nhds hx)).of_le (by norm_cast)) i j
abbrev NecessaryCompatibility := @p132_l50

theorem p132_l53 {g : FormOne n} {V : Set (Space n)}
    (h : Solves U g f) (o : IsOpen V) (s : V ⊆ U) (z : ∀ i, EqOn (g i) 0 V) :
    DifferentiableOn ℂ f V :=
  (p132_l43 o ((h.1.mono s).of_le (by simp))).mpr fun x hx i =>
    (h.2 i (s hx)).trans (z i hx)
abbrev HolomorphicWhereDataVanish := @p132_l53

lemma bar_conj_coord (i j : Fin n) (x : Space n) :
    B i (fun z => conj (z j)) x = if j = i then 1 else 0 := by
  let p : Space n →L[ℝ] ℂ := (ContinuousLinearMap.proj j : Space n →L[ℝ] ℂ)
  let T := conjCLE.toContinuousLinearMap.comp p
  change (fderiv ℝ T x (axis i 1) + I * fderiv ℝ T x (axis i I)) / 2 = _
  rw [T.hasFDerivAt.fderiv]
  by_cases a : j = i
  · subst j
    simp [B,p132_l37,barred,T,p,axis_eq,Pi.single_apply,← pow_two,I_sq]
    <;> linear_combination -I_sq / 2
  simp [B,p132_l37,barred,T,p,axis_eq,Pi.single_apply,a]

theorem exercise_4_2_1 :
    ∃ g : FormOne 2, (∀ i, ContDiff ℝ ∞ (g i)) ∧ ¬ ∃ ψ, Solves univ g ψ := by
  let g : FormOne 2 := ![fun z => conj (z 1),fun _ => 0]
  refine ⟨g,?_,?_⟩
  · intro i; fin_cases i
    · exact conjCLE.contDiff.comp (ContinuousLinearMap.proj (1 : Fin 2) : Space 2 →L[ℝ] ℂ).contDiff
    · exact contDiff_const
  rintro ⟨ψ,h⟩
  have bad := p132_l50 isOpen_univ h 1 0 (mem_univ (0 : Space 2))
  change B 1 (fun z => conj (z 1)) (0 : Space 2) = B 0 (fun _ => 0) 0 at bad
  rw [bar_conj_coord] at bad
  simp [B,p132_l37,barred] at bad
abbrev IncompatibleConjugateData := exercise_4_2_1

theorem p133_l03 (i : Fin n) :
    ∃ g : FormOne n, (¬ HasCompactSupport (g i)) ∧ ∃ ψ, Solves univ g ψ := by
  refine ⟨fun j z => if i = j then 1 else 0,?_,fun z => conj (z i),?_,
    fun j z _ => bar_conj_coord j i z⟩
  · intro k
    obtain ⟨R,p,h⟩ := cutoff_bound k
    simpa using h (axis i R) (by simp [axis_norm,abs_of_pos p])
  · exact (conjCLE.contDiff.comp (ContinuousLinearMap.proj i : Space n →L[ℝ] ℂ).contDiff).contDiffOn
abbrev NoncompactSolvableData := @p133_l03

theorem p133_l16 (i : Fin n) (f : Space n → ℂ) (x : Space n) :
    potential (axis i) f x =
      -(π:ℂ)⁻¹ * ∫ w : ℂ, f (update x i w) / (w-x i) := by
  rw [← MeasureTheory.integral_add_right_eq_self (fun w => f (update x i w) / (w-x i)) (x i)]
  have e (w : ℂ) : update x i (w+x i) = x + axis i w := by
    funext j
    by_cases a : j = i <;> simp [a,axis_eq,Pi.single_apply,update_of_ne,add_comm]
  simp [potential,transform,e,div_eq_inv_mul]
abbrev ShiftedAndMovingCoordinateKernels := @p133_l16

theorem p133_l10 {g : FormOne n} (i : Fin n) (h : ∀ j, ContDiff ℝ ∞ (g j))
    (k : ∀ j, HasCompactSupport (g j)) (a : Compatible univ g) :
    Solves univ g (potential (axis i) (g i)) := by
  refine ⟨(p133_l16_smooth (axis_norm i) (h i) (k i)).contDiffOn,fun j x _ => ?_⟩
  have e : B j (g i) = B i (g j) := funext fun y => a j i (mem_univ y)
  change barred (axis j 1) (axis j I) (potential (axis i) (g i)) x = _
  rw [exercise_4_2_2 (axis_norm i) ((h i).of_le (by simp)) (k i) (axis j 1) (axis j I)]
  change potential _ (B j (g i)) x = _
  rw [e]
  exact p133_l63 (axis_norm i) ((h j).of_le (by simp)) (k j) x
abbrev CompactDataCoordinateSolution := @p133_l10

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
