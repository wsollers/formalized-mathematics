import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Regularity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01 InnerProductSpace
open scoped Topology ComplexConjugate
variable {n : ℕ} {U : Set (Space n)}

lemma reflect_diff {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (J : X →L[ℝ] X) (anti : ∀ v, J (I • v) = -(I • J v))
    {f : X → ℂ} {x : X} (h : DifferentiableAt ℂ f (J x)) :
    DifferentiableAt ℂ (fun y => conj (f (J y))) x := by
  have d := (h.restrictScalars ℝ).comp x J.differentiableAt
  change DifferentiableAt ℂ ((conjCLE : ℂ → ℂ) ∘ (f ∘ J)) x
  apply (Chapter02.p063_l57 (conjCLE.differentiableAt.comp _ d)).mpr
  intro v
  rw [fderiv_comp _ conjCLE.differentiableAt d,fderiv_comp _ (h.restrictScalars ℝ)
    J.differentiableAt,ContinuousLinearMap.fderiv,h.fderiv_restrictScalars ℝ,conjCLE.fderiv]
  simp [anti,← mul_assoc]

theorem p108_l03 {F : Space n × Space n → ℂ} {z : Space n}
    (d : DifferentiableAt ℂ F (p106_l42 z)) (v : Space n) :
    let D := fderiv ℝ (F ∘ p106_l42) z
    (D v + I * D (I • v))/2 = fderiv ℂ F (p106_l42 z) (0,bar v) ∧
    (D v - I * D (I • v))/2 = fderiv ℂ F (p106_l42 z) (v,0) := by
  let L := fderiv ℂ F (p106_l42 z)
  have h (x : Space n) : fderiv ℝ (F ∘ p106_l42) z x = L (x,0) + L (0,bar x) := by
    change fderiv ℝ (F ∘ (diagonalForm n).e) z x = _
    erw [fderiv_comp _ (d.restrictScalars ℝ) (diagonalForm n).e.differentiableAt,
      show fderiv ℝ p106_l42 z = (diagonalForm n).e from (diagonalForm n).e.fderiv,d.fderiv_restrictScalars ℝ,← map_add]
    simp [L,diagonalForm,bar,conjugation,p106_l42]
  have t : (I • v,(0:Space n)) = I • (v,(0:Space n)) := by simp
  have u : ((0:Space n),bar (I • v)) = -I • ((0:Space n),bar v) := by
    ext <;> simp [bar]
  dsimp only
  rw [h,h,t,u,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change (_ = L (0,bar v)) ∧ (_ = L (v,0))
  constructor <;> ring_nf <;> simp [I_sq] <;> ring
abbrev DifferentiatePolarization := @p108_l03

theorem p106_l39 (o : IsOpen U) {f : Space n → ℂ} :
    DifferentiableOn ℂ f U ↔ ∀ z ∈ U, ∃ F : Space n × Space n → ℂ,
      AnalyticAt ℂ F (p106_l42 z) ∧ (∀ᶠ y in 𝓝 z, F (p106_l42 y) = f y) ∧
      ∀ᶠ q in 𝓝 (p106_l42 z), F q = F (q.1,bar z) := by
  constructor
  · intro h z hz
    exact ⟨f ∘ Prod.fst,(p106_l38 o h z hz).comp analyticAt_fst,
      Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩
  intro h z hz
  obtain ⟨F,a,e,k⟩ := h z hz
  have t : Tendsto p106_l42 (𝓝 z) (𝓝 (p106_l42 z)) := (diagonalForm n).e.continuous.tendsto z
  have q : AnalyticAt ℂ (fun y => F (y,bar z)) z :=
    a.comp (f := fun y => (y,bar z)) (analyticAt_id.prod analyticAt_const)
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  apply q.congr
  filter_upwards [e,t.eventually k] with y ey ky using ky.symm.trans ey
abbrev IndependenceOfConjugateGerm := @p106_l39

theorem p106_l38_counterexample : AnalyticOnNhd ℝ (conj : ℂ → ℂ) univ ∧
    ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) 0 := by
  refine ⟨fun x _ => conjCLE.toContinuousLinearMap.analyticAt x,fun h => ?_⟩
  have b := (Chapter02.p063_l57 (conjCLE.differentiableAt (x := 0))).mp h 1
  rw [conjCLE.fderiv] at b
  norm_num at b
abbrev ConjugationNotHolomorphic := p106_l38_counterexample

def planeDiag : RealForm ℂ (ℂ × ℂ) where
  e := (ContinuousLinearMap.id ℝ _).prod conjCLE.toContinuousLinearMap
  π := (1/2:ℝ) • (ContinuousLinearMap.fst ℝ _ _ +
    conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _))
  left := by intro z; simp [Complex.real_smul]; ring
  project := by
    rintro ⟨z,w⟩
    let x := (1/2:ℝ) • (z + conj w)
    change ‖(x,conj x)‖ ≤ ‖(z,w)‖
    rw [Prod.norm_def,norm_conj,max_self,Prod.norm_def]
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith [norm_add_le z (conj w),norm_conj w,le_max_left ‖z‖ ‖w‖,le_max_right ‖z‖ ‖w‖]
  split := by
    rintro ⟨z,w⟩
    refine ⟨(-I/2)*(z-conj w),?_⟩
    apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul,div_eq_mul_inv] <;> ring

theorem remark_3_1_6 :
    AnalyticOnNhd ℝ (fun z : ℂ => (1+z*conj z)⁻¹) univ ∧
    ¬ ∃ F : ℂ × ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, F (z,conj z) = (1+z*conj z)⁻¹ := by
  have nz (z : ℂ) : 1+z*conj z ≠ 0 := by
    rw [mul_conj,← ofReal_one,← ofReal_add]
    exact ofReal_ne_zero.mpr (by have := normSq_nonneg z; positivity)
  refine ⟨fun x _ => (analyticAt_const.add (analyticAt_id.mul
    (conjCLE.toContinuousLinearMap.analyticAt _))).inv (nz x),?_⟩
  rintro ⟨F,d,e⟩
  have h : EqOn (fun p => F p * (1+p.1*p.2)) (fun _ => 1) univ :=
    planeDiag.unique ⟨isOpen_univ,isConnected_univ⟩ (by fun_prop) (differentiableOn_const 1)
      (a := 0) (mem_univ _) (Eventually.of_forall fun z => by
        change F (z,conj z) * (1+z*conj z) = 1; rw [e,inv_mul_cancel₀ (nz z)])
  simpa using h (mem_univ (1,-1))
abbrev PolarizationCanHavePoles := remark_3_1_6

def pairing (A : Matrix (Fin n) (Fin n) ℂ) (z w : Space n) :=
  ∑ i, ∑ j, A i j * conj (w i) * z j

theorem p108_l54 (A : Matrix (Fin n) (Fin n) ℂ) (z w : Space n) :
    let Q := fun x => pairing A x x
    4 * pairing A z w = Q (z+w) - Q (z-w) + I * (Q (z+I • w) - Q (z-I • w)) := by
  simp only [pairing,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_add,map_sub,map_mul,conj_I]
  ring_nf
  simp [I_sq]
  ring
abbrev PolarizationIdentity := @p108_l54

theorem remark_3_1_7 {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ x, pairing A x x = pairing B x x) : A = B := by
  have e (z w) : pairing A z w = pairing B z w := by
    apply mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0)
    rw [p108_l54,p108_l54]
    simp only [h]
  ext i j
  simpa [pairing,Pi.single_apply] using e (Pi.single j 1) (Pi.single i 1)
abbrev RecoverMatrixFromDiagonal := @remark_3_1_7

theorem exercise_3_1_6 (hu : Chapter00.Domain U) {f g : Space n → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (e : ∀ z ∈ U, f z = conj (g z)) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y ∧ g x = g y := by
  have c : Continuous (@bar n) := (conjugation n).continuous
  let V := U ×ˢ (bar ⁻¹' U)
  have b (z : Space n) : bar (bar z) = z := by ext i; simp [bar]
  have v : Chapter00.Domain V := by
    refine ⟨hu.1.prod (hu.1.preimage c),hu.2.prod ?_⟩
    rw [show bar ⁻¹' U = bar '' U by
      ext z; exact ⟨fun hz => ⟨bar z,hz,b z⟩,by rintro ⟨x,hx,rfl⟩; simpa [b]⟩]
    exact hu.2.image _ c.continuousOn
  have d : DifferentiableOn ℂ (fun z => conj (g (bar z))) (bar ⁻¹' U) := by
    intro z hz
    exact (reflect_diff (conjugation n) (by intro x; ext i; simp [conjugation])
      (x := z) (hg.differentiableAt (hu.1.mem_nhds hz))).differentiableWithinAt
  intro x hx y hy
  have mx : p106_l42 x ∈ V := ⟨hx,by change bar (bar x) ∈ U; rwa [b]⟩
  have k : EqOn (fun p => f p.1 - conj (g (bar p.2))) (fun _ => 0) V := by
    refine lemma_3_1_4 v ((hf.comp differentiableOn_fst (fun _ hz => hz.1)).sub
      (d.comp differentiableOn_snd fun _ hz => hz.2)) (differentiableOn_const 0)
      ⟨_,mx,mem_range_self _⟩ ?_
    rintro _ ⟨hz,z,rfl⟩
    simp [p106_l42,b,e z hz.1]
  have u := k (show (y,bar x) ∈ V from ⟨hy,mx.2⟩)
  simp [b,sub_eq_zero] at u
  exact ⟨(e x hx).trans u.symm,(starRingEnd ℂ).injective (u.symm.trans (e y hy))⟩
abbrev ConjugatePairConstant := @exercise_3_1_6

-- On every line, polarize an ordinary harmonic conjugate on the whole
-- parameter disc. Its imaginary constant cancels in the real part.
theorem exercise_3_1_5 {u : Space n → ℝ} (o : IsOpen U) (h : Chapter02.Pluriharmonic U u)
    {x : Space n} (hx : x ∈ U) :
    ∃ (F : Space n × Space n → ℂ) (r : ℝ), 0 < r ∧ ball x r ⊆ U ∧
      AnalyticOnNhd ℂ F (ball (p106_l42 x) r) ∧
      (∀ y ∈ ball x r, F (p106_l42 y) = u y) ∧
      AnalyticOnNhd ℂ (fun y => 2*F (y,bar x) - u x) (ball x r) ∧
      ∀ y ∈ ball x r, (2*F (y,bar x) - u x).re = u y := by
  have a := exercise_3_1_4 o h
  obtain ⟨F,hF,ef⟩ := (diagonalFrame n).local_extension ((ofRealCLM.analyticAt _).comp (a x hx))
  obtain ⟨s,hs,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) ef)
  obtain ⟨t,ht,an⟩ := hF.exists_ball_analyticOnNhd
  let r := min s t / 3
  have rp : 0 < r := by unfold r; positivity
  have rs : 2*r < s := by unfold r; linarith [min_le_left s t]
  have rt : 2*r < t := by unfold r; linarith [min_le_right s t]
  have sub : ball x r ⊆ ball x s := ball_subset_ball (by linarith)
  refine ⟨F,r,rp,fun _ hy => (b (sub hy)).1,fun z hz => an z
    (ball_subset_ball (by linarith : r ≤ t) hz),fun _ hy => (b (sub hy)).2,?_,?_⟩
  · intro y hy
    have q : (y,bar x) ∈ ball (p106_l42 x) t := by
      simp [p106_l42,mem_ball,Prod.dist_eq]; exact (mem_ball.mp hy).trans (by linarith)
    exact (analyticAt_const.mul ((an _ q).comp (f := fun z => (z,bar x)) (analyticAt_id.prod analyticAt_const))).sub analyticAt_const
  intro y hy
  let L := Chapter02.line x (y-x)
  let R := Chapter02.line (bar x) (bar (y-x))
  let D := ball (0:ℂ) 2
  have bound {z : ℂ} (hz : z ∈ D) : dist (L z) x < 2*r ∧ dist (R z) (bar x) < 2*r := by
    have u' : ‖z‖ < 2 := by simpa [D,mem_ball] using hz
    have k : ‖z‖*‖y-x‖ < 2*r := by rw [← dist_eq_norm_sub]; gcongr; exact mem_ball.mp hy
    simpa [L,R,Chapter02.line,dist_eq_norm_sub,norm_smul,bar_norm] using k
  have m : HarmonicOnNhd (u ∘ L) D := fun z hz =>
    h.2 x (y-x) z (b (show L z ∈ ball x s from (bound hz).1.trans rs)).1
  obtain ⟨g,dg,eg⟩ := m.exists_analyticOnNhd_ball_re_eq
  have d : DifferentiableOn ℂ (fun z => conj (g (conj z))) D := by
    intro z hz
    exact (reflect_diff conjCLE.toContinuousLinearMap (by intro w; simp) (x := z)
      (dg _ (by simpa [D,mem_ball] using hz)).differentiableAt).differentiableWithinAt
  have z0 : (0:ℂ) ∈ D := by norm_num [D,mem_ball]
  have v : Chapter00.Domain D := ⟨isOpen_ball,isConnected_ball (by norm_num)⟩
  have eq : EqOn (fun p => 2 * F (L p.1,R p.2)) (fun p => g p.1 + conj (g (conj p.2))) (D ×ˢ D) := by
    refine planeDiag.unique ⟨v.1.prod v.1,v.2.prod v.2⟩
      ((differentiableOn_const 2).mul (an.differentiableOn.comp
        (show DifferentiableOn ℂ (fun p : ℂ × ℂ => (L p.1,R p.2)) _ by
          unfold L R Chapter02.line; fun_prop) ?_))
      ((dg.differentiableOn.comp differentiableOn_fst (fun _ q => q.1)).add
        (d.comp differentiableOn_snd (fun _ q => q.2))) (a := 0) ⟨z0,by simpa⟩ ?_
    · intro p hp
      exact mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt ((bound hp.1).1.trans rt) ((bound hp.2).2.trans rt))
    · filter_upwards [v.1.mem_nhds z0] with z hz
      change 2*F (L z,R (conj z)) = g z + conj (g (conj (conj z)))
      have e : R (conj z) = bar (L z) := by ext i; simp [bar,R,L,Chapter02.line]
      rw [e,starRingEnd_self_apply]
      have l : F (L z,bar (L z)) = u (L z) := (b ((bound hz).1.trans rs)).2
      rw [l,show u (L z) = (g z).re from (eg hz).symm]
      apply Complex.ext <;> simp <;> ring
  have one : (1:ℂ) ∈ D := by norm_num [D,mem_ball]
  have eq' := eq (show ((1:ℂ),(0:ℂ)) ∈ D ×ˢ D from ⟨one,z0⟩)
  have l1 : L 1 = y := by simp [L,Chapter02.line,add_comm]
  have l0 : L 0 = x := by simp [L,Chapter02.line]
  have r0 : R 0 = bar x := by simp [R,Chapter02.line]
  simp only [l1,r0,map_zero] at eq'
  rw [eq']
  have g1 : (g 1).re = u y := by simpa [l1] using eg one
  have g0 : (g 0).re = u x := by simpa [l0] using eg z0
  simp [g1,g0]
abbrev LocalPotentialByPolarization := @exercise_3_1_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
