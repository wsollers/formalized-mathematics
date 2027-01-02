import Kinsey.TopologyOfSurfaces.Chapter01.Logarithms
import Kinsey.TopologyOfSurfaces.Chapter11.Fields
import Mathlib.Analysis.Calculus.MeanValue

namespace Kinsey.TopologyOfSurfaces.Chapter11.Phase
open Set Filter
open scoped Topology Real
noncomputable section

private lemma below {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsPreconnected J) (hf : ContinuousOn f J)
    {m : ℝ} (h : ∀ t ∈ J, f t ≠ m) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (l : f a < m) :
    f b < m := by
  by_contra! n
  obtain ⟨t,ht,e⟩ := hJ.intermediate_value ha hb hf ⟨l.le,n⟩
  exact h t ht e

private lemma above {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsPreconnected J) (hf : ContinuousOn f J)
    {m : ℝ} (h : ∀ t ∈ J, f t ≠ m) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (l : m < f a) :
    m < f b := by
  by_contra! n
  obtain ⟨t,ht,e⟩ := hJ.intermediate_value hb ha hf ⟨n,l.le⟩
  exact h t ht e

private lemma near {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsPreconnected J) (hf : ContinuousOn f J)
    {m : ℝ} (h : ∀ t ∈ J, Real.cos (f t - m) ≠ 0) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (l : |f a - m| < π/2) : |f b - m| < π/2 := by
  rw [abs_lt] at l ⊢
  constructor
  · have := above hJ hf (m := m-π/2) (fun t ht e => h t ht (by
      rw [e,show m-π/2-m = -(π/2) by ring,Real.cos_neg,Real.cos_pi_div_two])) ha hb (by linarith)
    linarith
  · have := below hJ hf (m := m+π/2) (fun t ht e => h t ht (by
      rw [e,show m+π/2-m = π/2 by ring,Real.cos_pi_div_two])) ha hb (by linarith)
    linarith

private lemma pinned {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsPreconnected J) (hf : ContinuousOn f J)
    {m : ℝ} (h : ∀ t ∈ J, Real.sin (f t - m) = 0) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (l : |f a - m| < π/2) : f b = m := by
  have n := abs_lt.mp (near hJ hf (fun t ht e => by
    have := Real.sin_sq_add_cos_sq (f t - m)
    rw [e,h t ht] at this; norm_num at this) ha hb l)
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith
    [Real.pi_pos])).mp (h b hb)
  linarith

/-- Hopf's argument: an angle carried around a rectangle whose sides are controlled. -/
theorem turn_count {D : ℝ × ℝ → ℂ} (cD : Continuous D) (nz : ∀ p, D p ≠ 0) {α β : ℝ}
    (hab : α < β) {a b : ℝ} (ha : a = 0 ∨ a = π) (hb : b = 0 ∨ b = π)
    (bottom : ∀ t, 0 ≤ t → (D (t,α)).im = 0 ∧ 0 < Real.cos a * (D (t,α)).re)
    (top : ∀ t, 0 ≤ t → (D (t,β)).im = 0)
    (run : ∀ φ, α < φ → φ ≤ β → ∃ T, 0 ≤ T ∧ ∀ ψ ∈ Icc φ β, 0 < Real.cos b * (D (T,ψ)).re)
    (back : ∃ S, 0 ≤ S ∧ ∃ φ', α < φ' ∧ ∀ φ, α < φ → φ < φ' → ∀ t, S ≤ t →
      ¬ ((D (t,φ)).re = 0 ∧ (D (t,φ)).im < 0))
    {l : ℝ → ℂ} (cl : ContinuousOn l (Icc α β))
    (hl : ∀ φ ∈ Icc α β, ∃ r : ℝ, 0 < r ∧ Complex.exp (l φ) = r * D (0,φ)) :
    (l β).im - (l α).im = b - a := by
  have pp := Real.pi_pos
  obtain ⟨Λ,hΛ⟩ := Chapter01.lift_log (0 : ℝ × ℝ) D cD nz
  have sa : Real.sin a = 0 := by rcases ha with rfl|rfl <;> simp
  have sb : Real.sin b = 0 := by rcases hb with rfl|rfl <;> simp
  have ca : Real.cos a ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq a]
  have reD (p) : (D p).re = Real.exp (Λ p).re * Real.cos (Λ p).im := by
    rw [← hΛ,Complex.exp_re]
  have imD (p) : (D p).im = Real.exp (Λ p).re * Real.sin (Λ p).im := by
    rw [← hΛ,Complex.exp_im]
  generalize hk : (Λ (0,α)).im - a = k
  have s0 : Real.sin (Λ (0,α)).im = 0 := by
    have := (bottom 0 le_rfl).1
    rw [imD] at this
    exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
  have sk : Real.sin k = 0 := by rw [← hk,Real.sin_sub,s0,sa]; ring
  have ck : Real.cos k = 1 := by
    have h := (bottom 0 le_rfl).2
    rw [reD] at h
    have e : Real.cos k = Real.cos (Λ (0,α)).im * Real.cos a := by
      rw [← hk,Real.cos_sub,s0]; ring
    have p : 0 < Real.cos k := by
      rw [e]
      have : 0 < Real.exp (Λ (0,α)).re * (Real.cos (Λ (0,α)).im * Real.cos a) := by
        convert h using 1; ring
      exact pos_of_mul_pos_right this (Real.exp_pos _).le
    nlinarith [Real.sin_sq_add_cos_sq k]
  let A (p : ℝ × ℝ) : ℝ := (Λ p).im - k
  have cA : Continuous A := by unfold A; fun_prop
  have cosA (p) : Real.cos (A p) = Real.cos (Λ p).im := by
    change Real.cos (_-_) = _; rw [Real.cos_sub,sk,ck]; ring
  have sinA (p) : Real.sin (A p) = Real.sin (Λ p).im := by
    change Real.sin (_-_) = _; rw [Real.sin_sub,sk,ck]; ring
  have A0 : A (0,α) = a := by change _ - k = a; linarith
  clear_value A
  have row (φ : ℝ) (J : Set ℝ) : ContinuousOn (fun t => A (t,φ)) J :=
    (cA.comp (by fun_prop : Continuous fun t : ℝ => (t,φ))).continuousOn
  have col (t : ℝ) (J : Set ℝ) : ContinuousOn (fun φ => A (t,φ)) J :=
    (cA.comp (by fun_prop : Continuous fun φ : ℝ => (t,φ))).continuousOn
  have low (t : ℝ) (ht : 0 ≤ t) : A (t,α) = a := by
    refine pinned isPreconnected_Ici (row α (Ici 0)) (fun s hs => ?_) (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr ht) (by simp [A0,pp])
    have := (bottom s hs).1
    rw [imD,mul_eq_zero] at this
    rw [Real.sin_sub,sa,sinA,this.resolve_left (Real.exp_pos _).ne']; ring
  obtain ⟨S,hS,φ',hφ',hback⟩ := back
  obtain ⟨φ,⟨h1,h2⟩,h3,h4⟩ : ∃ φ, (α < φ ∧ φ < φ') ∧ φ < β ∧ ∀ t ∈ Icc 0 S, |A (t,φ) - a| < π/2 := by
    obtain ⟨u,v,-,ov,hu,hv,huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0:ℝ)) (b := S))
      (isCompact_singleton (x := α)) (n := {p | |A p - a| < π/2})
      (isOpen_lt (cA.sub continuous_const).abs continuous_const) (by
        rintro ⟨t,x⟩ ⟨ht,hx⟩
        obtain rfl : x = α := hx
        change |A (t,x) - a| < _
        rw [low t ht.1]; simp [pp])
    have n : ∀ᶠ φ in 𝓝[>] α, φ ∈ v :=
      mem_nhdsWithin_of_mem_nhds (ov.mem_nhds (hv rfl))
    obtain ⟨φ,⟨m1,m2⟩,m3⟩ := ((Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hφ' hab)) fun _ h => h).and n).exists
    exact ⟨φ,⟨m1,m2.trans_le (min_le_left _ _)⟩,m2.trans_le (min_le_right _ _),
      fun t ht => huv (mk_mem_prod (hu ht) m3)⟩
  have mid (t : ℝ) (ht : 0 ≤ t) : -(π/2) < A (t,φ) ∧ A (t,φ) < 3*π/2 := by
    have small (t : ℝ) (h : 0 ≤ t) (k : t ≤ S) : -(π/2) < A (t,φ) ∧ A (t,φ) < 3*π/2 := by
      have := abs_lt.mp (h4 t ⟨h,k⟩)
      rcases ha with rfl|rfl <;> constructor <;> linarith
    rcases le_total t S with h|h
    · exact small t ht h
    have no (s : ℝ) (hs : s ∈ Ici S) (c : Real.cos (A (s,φ)) = 0) (d : Real.sin (A (s,φ)) = -1) :
        False := by
      apply hback φ h1 h2 s hs
      rw [reD,imD,← cosA,← sinA,c,d]
      exact ⟨by simp,by nlinarith [Real.exp_pos (Λ (s,φ)).re]⟩
    constructor
    · refine above isPreconnected_Ici (row φ (Ici S)) (fun s hs e => no s hs ?_ ?_)
        (mem_Ici.mpr le_rfl) h (small S hS le_rfl).1
      · rw [show A (s,φ) = _ from e]; simp
      · rw [show A (s,φ) = _ from e]; simp
    · refine below isPreconnected_Ici (row φ (Ici S)) (fun s hs e => no s hs ?_ ?_)
        (mem_Ici.mpr le_rfl) h (small S hS le_rfl).2
      · rw [show A (s,φ) = _ from e,show 3*π/2 = π/2+π by ring,Real.cos_add_pi]; simp
      · rw [show A (s,φ) = _ from e,show 3*π/2 = π/2+π by ring,Real.sin_add_pi]; simp
  obtain ⟨T,hT,hrun⟩ := run φ h1 h3.le
  have pos (ψ) (h : ψ ∈ Icc φ β) : 0 < Real.cos b * Real.cos (A (T,ψ)) := by
    have := hrun ψ h
    rw [reD,← cosA] at this
    have e : 0 < Real.exp (Λ (T,ψ)).re * (Real.cos b * Real.cos (A (T,ψ))) := by
      convert this using 1; ring
    exact pos_of_mul_pos_right e (Real.exp_pos _).le
  have first : |A (T,φ) - b| < π/2 := by
    have m := mid T hT
    have p := pos φ ⟨le_rfl,h3.le⟩
    rw [abs_lt]
    rcases hb with rfl|rfl
    · rw [Real.cos_zero,one_mul] at p
      refine ⟨by linarith,?_⟩
      by_contra! n
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := A (T,φ)) (by linarith) (by linarith)
      linarith
    · rw [Real.cos_pi] at p
      refine ⟨?_,by linarith⟩
      by_contra! n
      have := Real.cos_nonneg_of_mem_Icc (x := A (T,φ)) ⟨by linarith,by linarith⟩
      linarith
  have last : |A (T,β) - b| < π/2 :=
    near isPreconnected_Icc (col T (Icc φ β)) (fun ψ h e => by
      rw [Real.cos_sub,sb] at e
      have := pos ψ h
      linarith) ⟨le_rfl,h3.le⟩ ⟨h3.le,le_rfl⟩ first
  have high : A (0,β) = b := by
    refine pinned isPreconnected_Ici (row β (Ici 0)) (fun s hs => ?_) (mem_Ici.mpr hT)
      (mem_Ici.mpr le_rfl) last
    have := top s hs
    rw [imD,mul_eq_zero] at this
    rw [Real.sin_sub,sb,sinA,this.resolve_left (Real.exp_pos _).ne']; ring
  have same (ψ) (h : ψ ∈ Icc α β) : Real.sin ((l ψ).im - A (0,ψ)) = 0 ∧
      Real.cos ((l ψ).im - A (0,ψ)) = 1 := by
    obtain ⟨r,hr,e⟩ := hl ψ h
    have x := congrArg Complex.re e
    have y := congrArg Complex.im e
    rw [Complex.exp_re,Complex.re_ofReal_mul,reD,← cosA] at x
    rw [Complex.exp_im,Complex.im_ofReal_mul,imD,← sinA] at y
    have p := Real.exp_pos (l ψ).re
    have q : 0 < r * Real.exp (Λ (0,ψ)).re := mul_pos hr (Real.exp_pos _)
    have x' : Real.exp (l ψ).re * Real.cos (l ψ).im =
      (r * Real.exp (Λ (0,ψ)).re) * Real.cos (A (0,ψ)) := by rw [x]; ring
    have y' : Real.exp (l ψ).re * Real.sin (l ψ).im =
      (r * Real.exp (Λ (0,ψ)).re) * Real.sin (A (0,ψ)) := by rw [y]; ring
    generalize Real.exp (l ψ).re = P at *
    generalize r * Real.exp (Λ (0,ψ)).re = Q at *
    have s1 : P * Real.sin ((l ψ).im - A (0,ψ)) = 0 := by
      rw [Real.sin_sub]
      linear_combination Real.cos (A (0,ψ)) * y' - Real.sin (A (0,ψ)) * x'
    have s2 : P * Real.cos ((l ψ).im - A (0,ψ)) = Q := by
      rw [Real.cos_sub]
      linear_combination Real.cos (A (0,ψ)) * x' + Real.sin (A (0,ψ)) * y' +
        Q * Real.sin_sq_add_cos_sq (A (0,ψ))
    have s := (mul_eq_zero.mp s1).resolve_left p.ne'
    refine ⟨s,?_⟩
    have c : 0 < Real.cos ((l ψ).im - A (0,ψ)) := pos_of_mul_pos_right (s2.symm ▸ q) p.le
    nlinarith [Real.sin_sq_add_cos_sq ((l ψ).im - A (0,ψ))]
  have mα : α ∈ Icc α β := ⟨le_rfl,hab.le⟩
  have mβ : β ∈ Icc α β := ⟨hab.le,le_rfl⟩
  have e := pinned isPreconnected_Icc
    ((Complex.continuous_im.comp_continuousOn cl).sub (col 0 (Icc α β)))
    (m := (l α).im - A (0,α)) (fun ψ h => by
      change Real.sin ((l ψ).im - A (0,ψ) - _) = 0
      rw [Real.sin_sub,(same ψ h).1,(same α mα).1]; ring) mα mβ
      (by simp [pp])
  change (l β).im - A (0,β) = _ at e
  rw [high,A0] at e
  linarith

def heading (z : ℂ) : ℂ := z/(‖z‖ : ℝ)

lemma heading_scale {m : ℝ} (hm : 0 < m) (z : ℂ) : heading (m*z) = heading z := by
  unfold heading
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm.le,Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hm.ne')]

lemma heading_cont {z : ℂ} (h : z ≠ 0) : ContinuousAt heading z := by
  unfold heading
  exact continuousAt_id.div (by fun_prop) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

lemma heading_re (z : ℂ) : (heading z).re = z.re/‖z‖ := Complex.div_ofReal_re _ _
lemma heading_im (z : ℂ) : (heading z).im = z.im/‖z‖ := Complex.div_ofReal_im _ _

lemma heading_ne {z : ℂ} (h : z ≠ 0) : heading z ≠ 0 :=
  div_ne_zero h (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

/-- `γ` runs along a flow line of `v` in its direction, possibly at another speed. -/
def Along (v : ℂ → ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ (σ : ℝ → ℝ) (c : ℝ → ℂ), StrictMono σ ∧ Continuous σ ∧ c ∈ Portrait v (range σ) ∧
    ∀ t, c (σ t) = γ t

/-- Direction from the point at time zero to the point at a later time. -/
def secant (F : ℝ × ℝ → ℂ) (w : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 then heading (F p - F (0,p.2)) else heading (w (F (0,p.2)))

theorem secant_cont {F : ℝ × ℝ → ℂ} {w : ℂ → ℂ} (cF : Continuous F)
    (cw : ∀ p, ContinuousAt w (F p)) (nw : ∀ φ, w (F (0,φ)) ≠ 0)
    (along : ∀ φ, Along w fun t => F (t,φ)) (ne : ∀ t φ, 0 < t → F (t,φ) ≠ F (0,φ)) :
    Continuous (secant F w) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,φ⟩
  have cz : Continuous fun p : ℝ × ℝ => F (0,p.2) := by fun_prop
  rcases lt_trichotomy t 0 with h|rfl|h
  · have n : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,φ), p.1 < 0 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds h
    refine ContinuousAt.congr (f := fun p => heading (w (F (0,p.2)))) ?_
      (n.mono fun p hp => by rw [secant,if_neg hp.not_gt])
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => w (F (0,p.2))) (heading_cont (nw φ))
      (ContinuousAt.comp (f := fun p : ℝ × ℝ => F (0,p.2)) (cw (0,φ)) cz.continuousAt)
  · choose σ c mono cs hc eq using along
    let Q (p : ℝ × ℝ) : ℂ := if 0 < p.1 then
      ((σ p.2 p.1 - σ p.2 0)⁻¹ : ℝ)*(F p - F (0,p.2)) else w (F (0,p.2))
    have e : secant F w = heading ∘ Q := by
      funext p
      by_cases hp : 0 < p.1
      · simp only [secant,Q,Function.comp,if_pos hp]
        exact (heading_scale (inv_pos.mpr (sub_pos.mpr (mono p.2 hp))) _).symm
      · simp only [secant,Q,Function.comp,if_neg hp]
    have q0 : Q (0,φ) = w (F (0,φ)) := by simp [Q]
    rw [e]
    refine ContinuousAt.comp (by rw [q0]; exact heading_cont (nw φ)) ?_
    rw [ContinuousAt,q0,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,small⟩ := Metric.continuousAt_iff.mp
      (ContinuousAt.comp (f := F) (cw (0,φ)) cF.continuousAt) (ε/2) (half_pos hε)
    filter_upwards [Metric.ball_mem_nhds (0,φ) hδ] with p hp
    obtain ⟨p1,p2⟩ : dist p.1 0 < δ ∧ dist p.2 φ < δ := max_lt_iff.mp hp
    rw [Real.dist_eq,sub_zero] at p1
    have close (s : ℝ) (h : |s| < δ) : ‖w (F (s,p.2)) - w (F (0,φ))‖ < ε/2 := by
      rw [← dist_eq_norm]
      exact small (max_lt (by simpa using h) p2)
    by_cases h : 0 < p.1
    · simp only [Q,if_pos h]
      have m := sub_pos.mpr (mono p.2 h)
      rw [abs_of_pos h] at p1
      have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => c p.2 s - s*w (F (0,φ))) (s := Icc (σ p.2 0) (σ p.2 p.1))
        (f' := fun s => w (c p.2 s) - w (F (0,φ))) (C := ε/2) (fun s hs => by
          obtain ⟨r,-,rfl⟩ := intermediate_value_Icc h.le (cs p.2).continuousOn hs
          have k := (hc p.2 _ ⟨r,rfl⟩).sub
            ((hasDerivAt_id' (σ p.2 r)).ofReal_comp.mul_const (w (F (0,φ))))
          exact (k.congr_deriv (by simp)).hasDerivWithinAt) (fun s hs => by
          obtain ⟨r,hr,rfl⟩ := intermediate_value_Icc h.le (cs p.2).continuousOn hs
          rw [eq]
          exact (close r (by rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt p1)).le)
        (convex_Icc _ _) ⟨le_rfl,(mono p.2 h).le⟩
        ⟨(mono p.2 h).le,le_rfl⟩
      simp only [eq] at b
      rw [Real.norm_of_nonneg m.le] at b
      have mc : ((σ p.2 p.1 - σ p.2 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.ne'
      have r : ((σ p.2 p.1 - σ p.2 0)⁻¹ : ℝ)*(F p - F (0,p.2)) - w (F (0,φ)) =
          ((σ p.2 p.1 - σ p.2 0)⁻¹ : ℝ)*(F (p.1,p.2) - σ p.2 p.1*w (F (0,φ)) -
            (F (0,p.2) - σ p.2 0*w (F (0,φ)))) := by
        rw [Complex.ofReal_inv]
        field_simp
        push_cast
        ring
      rw [dist_eq_norm,r,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr m).le,
        inv_mul_lt_iff₀ m]
      nlinarith
    · simp only [Q,if_neg h]
      rw [dist_eq_norm]
      exact (close 0 (by simpa using hδ)).trans (half_lt_self hε)
  · have n : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,φ), 0 < p.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds h
    refine ContinuousAt.congr (f := fun p => heading (F p - F (0,p.2))) ?_
      (n.mono fun p hp => by rw [secant,if_pos hp])
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => F p - F (0,p.2))
      (heading_cont (sub_ne_zero.mpr (ne t φ h))) (cF.sub cz).continuousAt

end
end Kinsey.TopologyOfSurfaces.Chapter11.Phase
