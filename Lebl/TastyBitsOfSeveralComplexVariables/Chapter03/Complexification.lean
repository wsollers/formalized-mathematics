import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.RealForms
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Complex.OperatorNorm

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01
open scoped Topology NNReal ENNReal ComplexConjugate

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {ι : Type} [Fintype ι]

structure Frame (A : RealForm E H) (ι : Type) [Fintype ι] where
  v : ι → E
  u : ι → E → ℝ
  c : ι → H →L[ℂ] ℂ
  expand : ∀ x, (∑ i, u i x • v i) = x
  trace : ∀ i x, c i (A.e x) = u i x

namespace Frame
variable {A : RealForm E H} (B : Frame A ι)

-- Expand each multilinear coefficient in the frame, retaining ordered
-- words. No symmetry or extra factorial is required.
def lift (p : FormalMultilinearSeries ℝ E ℂ) : FormalMultilinearSeries ℂ H ℂ :=
  fun m => ∑ w : Fin m → ι, p m (B.v ∘ w) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap (B.c ∘ w)

theorem lift_apply (p : FormalMultilinearSeries ℝ E ℂ) (x : E) (m : ℕ) :
    B.lift p m (fun _ => A.e x) = p m (fun _ => x) := by
  classical
  conv_rhs => rw [show (fun _ : Fin m => x) = (fun _ => ∑ i, B.u i x • B.v i) from funext fun _ => (B.expand x).symm]
  rw [(p m).map_sum (fun (_ : Fin m) i => B.u i x • B.v i)]
  unfold lift
  rw [ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(p m).map_smul_univ (fun i => B.u (w i) x) (fun i => B.v (w i))]
  simp [Function.comp_def,B.trace,Complex.real_smul,mul_comm]

lemma positive (p : FormalMultilinearSeries ℝ E ℂ) (hp : 0 < p.radius) :
    0 < (B.lift p).radius := by
  classical
  let K : ℝ≥0 := 1 + ∑ i, (‖B.v i‖₊ + ‖B.c i‖₊)
  let D : ℝ≥0 := (Fintype.card ι + 1 : ℕ) * K * K
  have k : 0 < K := by unfold K; positivity
  have d : 0 < D := by unfold D; positivity
  have kv (i) : ‖B.v i‖ ≤ (K:ℝ) ∧ ‖B.c i‖ ≤ (K:ℝ) := by
    have h : ‖B.v i‖₊ + ‖B.c i‖₊ ≤ K :=
      (Finset.single_le_sum (f := fun j => ‖B.v j‖₊ + ‖B.c j‖₊)
        (fun j _ => zero_le) (Finset.mem_univ i)).trans (le_add_self)
    exact ⟨by exact_mod_cast (le_self_add.trans h : ‖B.v i‖₊ ≤ K),
      by exact_mod_cast (le_add_self.trans h : ‖B.c i‖₊ ≤ K)⟩
  have bound (m) : ‖B.lift p m‖ ≤ ‖p m‖ * (D:ℝ)^m := by
    let M := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ
    calc
      _ ≤ ∑ _w : Fin m → ι, (‖p m‖ * (K:ℝ)^m) * (K:ℝ)^m := by
        apply (norm_sum_le _ _).trans
        refine Finset.sum_le_sum fun w _ => ?_
        rw [norm_smul]
        apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
        · exact (p m).le_opNorm_mul_pow_of_le
            ((pi_norm_le_iff_of_nonneg K.coe_nonneg).mpr fun i => (kv (w i)).1)
        · apply (M.norm_compContinuousLinearMap_le (B.c ∘ w)).trans
          rw [show ‖M‖ = 1 from ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul]
          simpa using Finset.prod_le_prod (s := Finset.univ)
            (f := fun i => ‖B.c (w i)‖) (g := fun _ => (K:ℝ))
            (fun _ _ => norm_nonneg _) (fun i _ => (kv (w i)).2)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow,D,NNReal.coe_mul,NNReal.coe_natCast,mul_pow]
        calc
          _ = ‖p m‖ * (((Fintype.card ι:ℝ)^m * (K:ℝ)^m) * (K:ℝ)^m) := by ring
          _ ≤ _ := by gcongr; omega
  obtain ⟨r,hr,pr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,b⟩ := p.norm_mul_pow_le_of_lt_radius pr
  have rp : 0 < r := by exact_mod_cast hr
  refine lt_of_lt_of_le (show (0:ℝ≥0∞) < ↑(r/D) by positivity)
    ((B.lift p).le_radius_of_bound C fun m => ?_)
  apply (mul_le_mul_of_nonneg_right (bound m) (by positivity : 0 ≤ ((↑(r/D)):ℝ)^m)).trans
  rw [mul_assoc,← mul_pow,← NNReal.coe_mul,mul_div_cancel₀ _ d.ne']
  exact b m

include B in
theorem local_extension {f : E → ℂ} {a : E} (hf : AnalyticAt ℝ f a) :
    ∃ F : H → ℂ, AnalyticAt ℂ F (A.e a) ∧ ∀ᶠ x in 𝓝 a, F (A.e x) = f x := by
  obtain ⟨p,r,h⟩ := hf
  let q := B.lift p
  have pos : 0 < q.radius := B.positive p (h.r_pos.trans_le h.r_le)
  refine ⟨fun z => q.sum (z - A.e a),?_,?_⟩
  · have a0 : AnalyticAt ℂ q.sum (A.e a - A.e a) := by
      rw [sub_self]; exact (q.hasFPowerSeriesOnBall pos).analyticAt
    exact a0.comp (f := fun z => z - A.e a) (analyticAt_id.sub analyticAt_const)
  · filter_upwards [h.eventually_hasSum_sub] with x hx
    rw [← map_sub]
    change (∑' m, B.lift p m fun _ => A.e (x-a)) = f x
    simp_rw [B.lift_apply]
    exact hx.tsum_eq
end Frame

abbrev p106_l13 := @Frame.lift_apply
abbrev HomogeneousChangeOfVariables := @p106_l13

variable {n : ℕ}
abbrev RealSpace (n : ℕ) := Fin n → ℝ

def realPoints (n : ℕ) : RealForm (RealSpace n) (Space n) where
  e := ContinuousLinearMap.pi fun i => ofRealCLM.comp (ContinuousLinearMap.proj i)
  π := ContinuousLinearMap.pi fun i => reCLM.comp (ContinuousLinearMap.proj i)
  left := by intro x; ext i; simp
  project := by
    intro z
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa using (abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)
  split := by intro z; exact ⟨fun i => (z i).im,(p013_l09 z).1.symm⟩

def realFrame (n : ℕ) : Frame (realPoints n) (Fin n) where
  v i := Pi.single i 1
  u i x := x i
  c i := ContinuousLinearMap.proj i
  expand x := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  trace _ _ := rfl

abbrev bar (z : Space n) : Space n := fun i => conj (z i)
def conjugation (n : ℕ) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun i => conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

def p106_l42 (z : Space n) := (z,bar z)
abbrev Diagonal := @p106_l42

lemma bar_norm (z : Space n) : ‖bar z‖ = ‖z‖ := by
  have l (x : Space n) : ‖bar x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa [bar] using norm_le_pi_norm x i
  exact le_antisymm (l z) (by simpa only [show bar (bar z) = z by ext; simp [bar]] using l (bar z))

def diagonalForm (n : ℕ) : RealForm (Space n) (Space n × Space n) where
  e := (ContinuousLinearMap.id ℝ _).prod (conjugation n)
  π := (1/2:ℝ) • (ContinuousLinearMap.fst ℝ _ _ +
    (conjugation n).comp (ContinuousLinearMap.snd ℝ _ _))
  left := by
    intro z
    change (1/2:ℝ) • (z + bar (bar z)) = z
    rw [show bar (bar z) = z by ext i; simp [bar]]
    module
  project := by
    rintro ⟨z,w⟩
    let x := (1/2:ℝ) • (z + bar w)
    change ‖(x,bar x)‖ ≤ ‖(z,w)‖
    rw [Prod.norm_def,bar_norm,max_self,Prod.norm_def]
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith [norm_add_le z (bar w),bar_norm w,le_max_left ‖z‖ ‖w‖,le_max_right ‖z‖ ‖w‖]
  split := by
    rintro ⟨z,w⟩
    let x := (1/2:ℝ) • (z + bar w)
    let y := (-I/2) • (z - bar w)
    refine ⟨y,?_⟩
    change (z,w) = (x,bar x) + I • (y,bar y)
    apply Prod.ext <;> funext i <;> apply Complex.ext <;>
      simp [x,y,bar,smul_eq_mul,Complex.real_smul,div_eq_mul_inv] <;> ring

def diagonalFrame (n : ℕ) : Frame (diagonalForm n) (Fin n ⊕ Fin n) where
  v := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i I)
  u := Sum.elim (fun i x => (x i).re) (fun i x => (x i).im)
  c := fun i =>
    let a (j : Fin n) := (ContinuousLinearMap.proj j : Space n →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ (Space n) (Space n))
    let b (j : Fin n) := (ContinuousLinearMap.proj j : Space n →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ (Space n) (Space n))
    Sum.elim (fun j => (1/2:ℂ) • (a j + b j)) (fun j => (-I/2) • (a j - b j)) i
  expand := by
    intro z
    rw [Fintype.sum_sum_type]
    funext j
    simp [Finset.sum_apply,Pi.single_apply,Complex.real_smul,Complex.re_add_im]
  trace := by
    intro i z
    cases i <;> apply Complex.ext <;>
      simp [diagonalForm,conjugation,div_eq_mul_inv] <;> ring

theorem lemma_3_1_2 {V : Set (Space n)} (hv : Chapter00.Domain V) {F G : Space n → ℂ}
    (hf : DifferentiableOn ℂ F V) (hg : DifferentiableOn ℂ G V)
    (ne : (V ∩ range (realPoints n).e).Nonempty)
    (eq : EqOn F G (V ∩ range (realPoints n).e)) : EqOn F G V := by
  obtain ⟨_,h,a,rfl⟩ := ne
  refine (realPoints n).unique hv hf hg h ?_
  filter_upwards [(realPoints n).e.continuous.continuousAt.preimage_mem_nhds (hv.1.mem_nhds h)]
    with x hx using eq ⟨hx,mem_range_self x⟩
abbrev RealSliceIdentity := @lemma_3_1_2

theorem proposition_3_1_3 {U : Set (RealSpace n)} (hu : Chapter00.Domain U)
    {f : RealSpace n → ℂ} (hf : AnalyticOnNhd ℝ f U) :
    ∃ (V : Set (Space n)) (F : Space n → ℂ), Chapter00.Domain V ∧ MapsTo (realPoints n).e U V ∧
      AnalyticOnNhd ℂ F V ∧ EqOn (F ∘ (realPoints n).e) f U ∧
      ∀ G, DifferentiableOn ℂ G V → EqOn (G ∘ (realPoints n).e) f U → EqOn G F V :=
  (realPoints n).glue hu fun x hx => (realFrame n).local_extension (hf x hx)
abbrev ComplexifyRealDomain := @proposition_3_1_3

theorem lemma_3_1_4 {V : Set (Space n × Space n)} (hv : Chapter00.Domain V)
    {F G : Space n × Space n → ℂ} (hf : DifferentiableOn ℂ F V) (hg : DifferentiableOn ℂ G V)
    (ne : (V ∩ range p106_l42).Nonempty) (eq : EqOn F G (V ∩ range p106_l42)) :
    EqOn F G V := by
  obtain ⟨_,h,a,rfl⟩ := ne
  refine (diagonalForm n).unique hv hf hg (a := a) h ?_
  have c : Continuous (@p106_l42 n) := (diagonalForm n).e.continuous
  filter_upwards [c.continuousAt.preimage_mem_nhds (hv.1.mem_nhds h)]
    with x hx using eq ⟨hx,mem_range_self x⟩
abbrev DiagonalIdentity := @lemma_3_1_4

theorem proposition_3_1_5 {U : Set (Space n)} (hu : Chapter00.Domain U) {f : Space n → ℂ}
    (hf : AnalyticOnNhd ℝ f U) :
    ∃ (V : Set (Space n × Space n)) (F : Space n × Space n → ℂ), Chapter00.Domain V ∧
      MapsTo p106_l42 U V ∧ AnalyticOnNhd ℂ F V ∧ EqOn (F ∘ p106_l42) f U ∧
      ∀ G, DifferentiableOn ℂ G V → EqOn (G ∘ p106_l42) f U → EqOn G F V :=
  (diagonalForm n).glue hu fun x hx => (diagonalFrame n).local_extension (hf x hx)
abbrev PolarizeAnalyticFunction := @proposition_3_1_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
