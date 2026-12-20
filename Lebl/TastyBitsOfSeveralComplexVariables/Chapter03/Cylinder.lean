import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Convolution
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set MeasureTheory Chapter01
open scoped Topology Real

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def cylinderChart (φ : Column n × X → Column n) (p : Column n × X) : Space n :=
  fun i => p.1 i + I * (φ p i : ℂ)

private lemma phase_re (φ : Column n × X → Column n) (p q : Column n × X) :
    (p118_l25 (cylinderChart φ p - cylinderChart φ q)).re =
      ‖p.1-q.1‖^2 - ‖φ p-φ q‖^2 := by
  rw [p118_l25,re_sum,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cylinderChart,sq]

-- Put the time vector first; in particular its length goes to zero with
-- the transverse endpoint. No unit vector in that direction is required.
def cylinderJacobian (y : X) (G : Column n →L[ℝ] ℝ)
    (Z : Column n × X →L[ℝ] Space n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  let v : Fin (n+1) → Column n × X :=
    Fin.cons (0,y) (fun j => (EuclideanSpace.single j 1,0))
  Matrix.of (Fin.cons (fun j => (G (v j).1 : ℂ)) (fun i j => Z (v j) i))

private lemma continuous_density :
    Continuous (fun a : X × (Column n →L[ℝ] ℝ) × (Column n × X →L[ℝ] Space n) =>
      (cylinderJacobian a.1 a.2.1 a.2.2).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [cylinderJacobian,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

def along (y : X) (u : Column n × ℝ) : Column n × X := (u.1,u.2 • y)

def cylinderDensity (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    (g : Column n → ℝ) (y : X) (u : Column n × ℝ) :=
  ((π:ℂ)^((n:ℂ)/2))⁻¹ * f (along y u) *
    (cylinderJacobian y (fderiv ℝ g u.1) (fderiv ℝ (cylinderChart φ) (along y u))).det

private lemma continuous_cylinder {φ : Column n × X → Column n}
    {V : Set (Column n × X)} {K : Set (X × Column n × ℝ)}
    {f : Column n × X → ℂ} {g : Column n → ℝ}
    (cf : ContinuousOn f V) (dg : ContDiff ℝ 1 g)
    (dz : ContinuousOn (fderiv ℝ (cylinderChart φ)) V)
    (maps : MapsTo (fun a : X × Column n × ℝ => along a.1 a.2) K V) :
    ContinuousOn (fun a : X × Column n × ℝ => cylinderDensity φ f g a.1 a.2) K := by
  have ca : Continuous (fun a : X × Column n × ℝ => along a.1 a.2) := by
    unfold along; fun_prop
  have c := (dg.continuous_fderiv one_ne_zero).comp
    (continuous_snd.fst : Continuous (fun a : X × Column n × ℝ => a.2.1))
  have cc : ContinuousOn (fun a : X × Column n × ℝ =>
      (a.1, fderiv ℝ g a.2.1, fderiv ℝ (cylinderChart φ) (along a.1 a.2))) K :=
    continuous_fst.continuousOn.prodMk
      (c.continuousOn.prodMk (dz.comp ca.continuousOn maps))
  have jac := (continuous_density (X := X) (n := n)).comp_continuousOn cc
  unfold cylinderDensity
  exact (continuousOn_const.mul (cf.comp ca.continuousOn maps)).mul jac

private lemma away_center {φ : Column n × X → Column n}
    {f : Column n × X → ℂ} {g : Column n → ℝ} {r : ℝ} {y : X} {u : Column n × ℝ}
    (plateau : ∀ x, ‖x‖ ≤ r/2 → g x = 1)
    (nz : (ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1).indicator (cylinderDensity φ f g y) u ≠ 0) :
    u ∈ ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1 ∧ r/2 ≤ ‖u.1‖ := by
  let T := ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1
  have ut : u ∈ T := by
    by_contra e
    exact nz (indicator_of_notMem e _)
  have low : r/2 ≤ ‖u.1‖ := by
    by_contra! e
    have eq : g =ᶠ[𝓝 u.1] fun _ => 1 :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds e)).mono fun x hx => plateau x hx.le
    have z := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply] at z
    apply nz
    rw [indicator_of_mem ut,cylinderDensity,z]
    apply mul_eq_zero_of_right
    exact Matrix.det_eq_zero_of_row_eq_zero 0 (by intro j; simp [cylinderJacobian])
  exact ⟨ut,low⟩

private lemma decay_of_compact [ProperSpace X] {r d : ℝ} (hr : 0 < r)
    {S T : Set (Column n × ℝ)} (incl : T ⊆ S) (k : IsCompact S)
    {F : X → Column n × ℝ → ℂ}
    (cd : ContinuousOn (fun a : X × Column n × ℝ => F a.1 a.2) (closedBall 0 d ×ˢ S))
    {Q : (Column n × X) × X → Column n × ℝ → ℂ}
    (annulus : ∀ b ∈ p120_l73 r d ×ˢ closedBall (0:X) d, ∀ u, T.indicator (F b.2) u ≠ 0 →
      ∃ t w : ℝ, r/4 ≤ t ∧ 0 ≤ w ∧ w ≤ (1/4)*t + r/16 ∧ (Q b u).re = t^2-w^2) :
    TendstoUniformlyOn (fun j : ℕ => fun b : (Column n × X) × X =>
      (j:ℝ)^((n:ℝ)/2) • ∫ u, exp (-(j:ℂ) * Q b u) * T.indicator (F b.2) u)
      0 atTop (p120_l73 r d ×ˢ closedBall 0 d) := by
  obtain ⟨C,bound⟩ := ((isCompact_closedBall (0:X) d).prod k).exists_bound_of_continuousOn cd
  have ig : Integrable (S.indicator (fun _ => C)) :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_lt_top.ne)
  refine claim_3_3_6_decay hr n
    (a := fun b : (Column n × X) × X => T.indicator (F b.2))
    (Q := Q)
    ig ?_ annulus
  · intro b hb u
    by_cases us : u ∈ S
    · rw [indicator_of_mem us]
      have e := bound (b.2,u) ⟨hb.2,us⟩
      by_cases ut : u ∈ T
      · rw [indicator_of_mem ut]; exact e
      rw [indicator_of_notMem ut,norm_zero]
      exact (norm_nonneg _).trans e
    simp [indicator_of_notMem us,indicator_of_notMem (mt (@incl u) us)]

private lemma phase_estimate {φ : Column n × X → Column n}
    {p q : Column n × X} {A d r : ℝ}
    (ha : 0 < A) (small : 2*A*d ≤ r/16)
    (t : ‖p.1‖ ≤ r/4) (lo : r/2 ≤ ‖q.1‖) (e : ‖p.2‖ ≤ d) (w : ‖q.2‖ ≤ d)
    (slope : ‖φ p - φ q‖ ≤ ‖p.1-q.1‖/4 + A*‖p.2-q.2‖) :
    ∃ a b : ℝ, r/4 ≤ a ∧ 0 ≤ b ∧ b ≤ (1/4)*a + r/16 ∧
      (p118_l25 (cylinderChart φ p - cylinderChart φ q)).re = a^2-b^2 := by
  refine ⟨‖p.1-q.1‖,‖φ p-φ q‖,?_,norm_nonneg _,?_,phase_re φ p q⟩
  · linarith only [t,lo,norm_sub_norm_le q.1 p.1,norm_sub_rev q.1 p.1]
  have h : ‖p.2 - q.2‖ ≤ 2*d := by linarith only [e,w,norm_sub_le p.2 q.2]
  exact slope.trans (by linarith only [small,mul_le_mul_of_nonneg_left h ha.le])

theorem claim_3_3_6 [ProperSpace X] {φ : Column n × X → Column n}
    {D : Column n × X →L[ℝ] Column n} (h : HasStrictFDerivAt φ D 0)
    (flat : ∀ x, D (x,0) = 0) {U : Set (Column n × X)} (hu : U ∈ 𝓝 0)
    (dz : ContinuousOn (fderiv ℝ (cylinderChart φ)) U) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
      let V := closedBall (0:Column n) r ×ˢ closedBall (0:X) d
      let T := ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1
      V ⊆ U ∧ ∀ (f : Column n × X → ℂ) (g : Column n → ℝ),
        ContinuousOn f V → ContDiff ℝ 1 g → (∀ x, ‖x‖ ≤ r/2 → g x = 1) →
        TendstoUniformlyOn (fun j : ℕ => fun b : (Column n × X) × X =>
          (j:ℝ)^((n:ℝ)/2) • ∫ u : Column n × ℝ,
            exp (-(j:ℂ) * p118_l25 (cylinderChart φ b.1 - cylinderChart φ (along b.2 u))) *
              T.indicator (cylinderDensity φ f g b.2) u)
          0 atTop (p120_l73 r d ×ˢ closedBall 0 d) := by
  obtain ⟨r,d,A,hr,hd,ha,small,sub,slope⟩ := p123_l13 h flat hu
  let B := closedBall (0:X) d
  let V := closedBall (0:Column n) r ×ˢ B
  let T := ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1
  let S := closedBall (0:Column n) r ×ˢ Icc (0:ℝ) 1
  have incl : T ⊆ S := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have k : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have maps : MapsTo (fun a : X × Column n × ℝ => along a.1 a.2) (B ×ˢ S) V := by
    as_aux_lemma =>
      rintro ⟨y,x,t⟩ ⟨hy,hx,ht⟩
      refine ⟨hx,?_⟩
      change t • y ∈ closedBall (0:X) d
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by simpa [B,mem_closedBall] using hy)
  refine ⟨r,d,hr,hd,sub,?_⟩
  intro f g cf dg plateau
  have cd := continuous_cylinder cf dg (dz.mono sub) maps
  have decay := decay_of_compact hr incl k (F := cylinderDensity φ f g) cd
    (Q := fun b u => p118_l25 (cylinderChart φ b.1 - cylinderChart φ (along b.2 u)))
  apply decay
  as_aux_lemma =>
    intro b hb u nz
    obtain ⟨ut,low⟩ := away_center plateau nz
    have qv : along b.2 u ∈ V := @maps (b.2,u) (show (b.2,u) ∈ B ×ˢ S from ⟨hb.2,incl ut⟩)
    have pv : b.1 ∈ V :=
      ⟨closedBall_subset_closedBall (by linarith only [hr] : r/4 ≤ r) hb.1.1,hb.1.2⟩
    exact phase_estimate (p := b.1) (q := along b.2 u) ha small
      (mem_closedBall_zero_iff.mp hb.1.1) (by rw [show (along b.2 u).1 = u.1 from rfl]; exact low)
      (mem_closedBall_zero_iff.mp pv.2) (mem_closedBall_zero_iff.mp qv.2)
      (slope _ pv _ qv)
abbrev UniformCylinderDecay := @claim_3_3_6

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
