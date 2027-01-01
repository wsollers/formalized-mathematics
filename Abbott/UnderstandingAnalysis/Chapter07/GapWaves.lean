import Abbott.UnderstandingAnalysis.Chapter07.Limits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.GDelta.Basic

/-! A damped wave in each gap of a closed set, as in Section 7.6. The facts are proved for any
function that vanishes off an open set and is such a wave on each of its intervals. -/

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology

noncomputable section

variable {a b x y δ : ℝ} {F : ℝ → ℝ} {S U P : Set ℝ}

def wave (t : ℝ) := t^2*Real.sin (1/t)/(1+2*t)

def gapWave (a b x : ℝ) := wave ((b-a)*((x-a)*(b-x)))/(b-a)^2

structure CantorGapListing (P : Set ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  lt : ∀ n, a n < b n
  separate : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))
  cover : Ioo (0 : ℝ) 1 \ P = ⋃ n, Ioo (a n) (b n)

open scoped Classical in
def cantorPatch (D : CantorGapListing P) (x : ℝ) : ℝ :=
  if h : ∃ n, x ∈ Ioo (D.a n) (D.b n) then gapWave (D.a h.choose) (D.b h.choose) x else 0

def IsRealCantorSet (E : Set ℝ) : Prop :=
  E.Nonempty ∧ Bornology.IsBounded E ∧ Perfect E ∧ IsNowhereDense E

/-- `F` is zero off `U` and a wave on each interval of `U`. -/
structure Patched (U : Set ℝ) (F : ℝ → ℝ) : Prop where
  zero : ∀ x ∉ U, F x = 0
  gap : ∀ x ∈ U, ∃ a b, x ∈ Ioo a b ∧ 0 ≤ a ∧ b ≤ 1 ∧ Ioo a b ⊆ U ∧ EqOn F (gapWave a b) (Ioo a b)

private def waveSlope (t : ℝ) :=
  ((2*t+2*t^2)*Real.sin (1/t)-(1+2*t)*Real.cos (1/t))/(1+2*t)^2

private lemma waveDeriv {t : ℝ} (ht : 0 < t) : HasDerivAt wave (waveSlope t) t := by
  have hs := ((hasDerivAt_const t (1:ℝ)).fun_div (hasDerivAt_id' t) ht.ne').sin
  have hn : 1+2*t ≠ 0 := by positivity
  refine (((hasDerivAt_pow 2 t).fun_mul hs).fun_div
    (((hasDerivAt_id' t).const_mul 2).const_add 1) hn).congr_deriv ?_
  unfold waveSlope
  field_simp <;> ring

private lemma waveSlopeBound {t : ℝ} (ht : 0 < t) : |waveSlope t| ≤ 1 := by
  have hu : 0 ≤ 2*t+2*t^2 := by positivity
  have hd : 0 ≤ 1+2*t := by positivity
  rw [waveSlope,abs_div,abs_of_nonneg (sq_nonneg (1+2*t)),div_le_one (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hd]
  refine (add_le_add (mul_le_of_le_one_right hu (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right hd (Real.abs_cos_le_one _))).trans ?_
  nlinarith [sq_nonneg t]

private lemma depth (h : x ∈ Ioo a b) : 0 < (b-a)*((x-a)*(b-x)) :=
  mul_pos (sub_pos.mpr (h.1.trans h.2)) (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))

private lemma gapDeriv (h : x ∈ Ioo a b) :
    HasDerivAt (gapWave a b) (waveSlope ((b-a)*((x-a)*(b-x)))*((a+b-2*x)/(b-a))) x := by
  have n := (sub_pos.mpr (h.1.trans h.2)).ne'
  have c : HasDerivAt (fun z => (b-a)*((z-a)*(b-z))) ((b-a)*(a+b-2*x)) x :=
    ((((hasDerivAt_id' x).sub_const a).fun_mul ((hasDerivAt_id' x).const_sub b)).const_mul
      (b-a)).congr_deriv (by ring)
  refine (((waveDeriv (depth h)).comp x c).div_const ((b-a)^2)).congr_deriv ?_
  field_simp

private lemma gapSmall (h : x ∈ Ioo a b) : |gapWave a b x| ≤ ((x-a)*(b-x))^2 := by
  have l := sub_pos.mpr (h.1.trans h.2)
  have t := depth h
  rw [gapWave,abs_div,abs_of_nonneg (sq_nonneg (b-a)),div_le_iff₀ (by positivity),wave,abs_div,
    abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < 1+2*((b-a)*((x-a)*(b-x))))]
  refine (div_le_self (by positivity) (by linarith)).trans
    ((mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)).trans_eq (by ring))

private lemma gapSlopeBound (h : x ∈ Ioo a b) : |deriv (gapWave a b) x| ≤ 1 := by
  have l := sub_pos.mpr (h.1.trans h.2)
  rw [(gapDeriv h).deriv,abs_mul]
  refine mul_le_one₀ (waveSlopeBound (depth h)) (abs_nonneg _) ?_
  rw [abs_div,abs_of_pos l,div_le_one l,abs_le]
  constructor <;> linarith [h.1,h.2]

private lemma steepStart (hab : a < b) (hδ : 0 < δ) {φ : ℝ} (hφ : 0 ≤ φ) (s : Real.sin φ = 0) :
    ∃ z ∈ Ioo a b, z < a+δ ∧
      ∃ r, 1/2 < r ∧ HasDerivAt (gapWave a b) (-Real.cos φ*r) z := by
  let c := fun z => (b-a)*((z-a)*(b-z))
  let g := fun z => (a+b-2*z)/(b-a)/(1+2*c z)
  have l := sub_pos.mpr hab
  have c0 : c a = 0 := by simp [c]
  have g0 : g a = 1 := by
    simp only [g,c0,mul_zero,add_zero,div_one]
    rw [div_eq_one_iff_eq l.ne']; ring
  have cc : Continuous c := by fun_prop
  have gc : ContinuousAt g a :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [c0]; norm_num)
  obtain ⟨η,hη,near⟩ := Metric.eventually_nhds_iff.mp
    (gc.eventually (lt_mem_nhds (show (1/2:ℝ) < g a by rw [g0]; norm_num)))
  let e := min ((a+b)/2) (a+min δ η/2)
  have ae : a < e := lt_min (by linarith) (by have := lt_min hδ hη; linarith)
  have eb : e < b := (min_le_left _ _).trans_lt (by linarith)
  have small : e < a+min δ η := (min_le_right _ _).trans_lt (by have := lt_min hδ hη; linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c e)
  have ce : 0 < c e := depth ⟨ae,eb⟩
  have big : 1/c e < n*(2*Real.pi)+φ := by
    nlinarith [Real.pi_gt_three,(by positivity : (0:ℝ) ≤ n)]
  have pos := (one_div_pos.mpr ce).trans big
  obtain ⟨z,hz,ht⟩ := intermediate_value_Ioo ae.le cc.continuousOn
    (show 1/(n*(2*Real.pi)+φ) ∈ Ioo (c a) (c e) from
      ⟨c0 ▸ one_div_pos.mpr pos,(one_div_lt ce pos).mp big⟩)
  have zab : z ∈ Ioo a b := ⟨hz.1,hz.2.trans eb⟩
  refine ⟨z,zab,?_,g z,near ?_,(gapDeriv zab).congr_deriv ?_⟩
  · linarith [hz.2,min_le_left δ η]
  · rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2,min_le_right δ η]
  have tz : 0 < 1+2*c z := by have := depth zab; positivity
  change waveSlope (c z)*_ = _
  have inv : 1/c z = φ+n*(2*Real.pi) := by rw [ht,one_div_one_div,add_comm]
  rw [waveSlope,inv,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,s]
  simp only [g]
  field_simp
  ring

private lemma steepLeft (hab : a < b) (hδ : 0 < δ) :
    ∃ z ∈ Ioo a b, z < a+δ ∧ 1/2 < deriv (gapWave a b) z := by
  obtain ⟨z,h,k,r,hr,d⟩ := steepStart hab hδ Real.pi_pos.le Real.sin_pi
  exact ⟨z,h,k,by rw [d.deriv,Real.cos_pi]; linarith⟩

private lemma steepRight (hab : a < b) (hδ : 0 < δ) :
    ∃ z ∈ Ioo a b, b-δ < z ∧ 1/2 < deriv (gapWave a b) z := by
  obtain ⟨z,h,k,r,hr,d⟩ := steepStart hab hδ le_rfl Real.sin_zero
  refine ⟨a+b-z,⟨by linarith [h.2],by linarith [h.1]⟩,by linarith,?_⟩
  have e : gapWave a b = fun w => gapWave a b (a+b-w) := by
    funext w; unfold gapWave; congr 2; ring
  have q := HasDerivAt.scomp_of_eq (a+b-z) d ((hasDerivAt_id' (a+b-z)).const_sub (a+b)) (by ring)
  rw [e]
  refine lt_of_lt_of_eq ?_ q.deriv.symm
  simpa using hr

namespace Patched
variable (h : Patched U F)
include h

private lemma apart (hx : x ∉ U) (g : Ioo a b ⊆ U) : x ≤ a ∨ b ≤ x := by
  by_contra! k
  exact hx (g k)

theorem trap (hx : x ∉ U) (y : ℝ) : |F y| ≤ (y-x)^2 := by
  by_cases hy : y ∈ U
  · obtain ⟨a,b,m,ha,hb,g,e⟩ := h.gap y hy
    rw [e m]
    refine (gapSmall m).trans ?_
    have p := sub_pos.mpr m.1
    have q := sub_pos.mpr m.2
    rw [sq_le_sq,abs_of_pos (mul_pos p q)]
    rcases h.apart hx g with l|l
    · rw [abs_of_pos (by linarith)]
      exact (mul_le_of_le_one_right p.le (by linarith)).trans (by linarith)
    · rw [abs_of_neg (by linarith)]
      exact (mul_le_of_le_one_left q.le (by linarith)).trans (by linarith)
  rw [h.zero y hy,abs_zero]
  exact sq_nonneg _

theorem flat (hx : x ∉ U) : HasDerivAt F 0 x := by
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub x one_lt_two)
  simpa [h.zero x hx] using h.trap hx y

private lemma near (hy : y ∈ Ioo a b) (e : EqOn F (gapWave a b) (Ioo a b)) :
    F =ᶠ[𝓝 y] gapWave a b := eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) e

theorem differentiable : Differentiable ℝ F := by
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨a,b,m,_,_,_,e⟩ := h.gap x hx
    exact ((gapDeriv m).congr_of_eventuallyEq (h.near m e)).differentiableAt
  exact (h.flat hx).differentiableAt

theorem slopeBound (x : ℝ) : |deriv F x| ≤ 1 := by
  by_cases hx : x ∈ U
  · obtain ⟨a,b,m,_,_,_,e⟩ := h.gap x hx
    rw [(h.near m e).deriv_eq]; exact gapSlopeBound m
  rw [(h.flat hx).deriv,abs_zero]; exact zero_le_one

theorem jump (sub : U ⊆ Icc 0 1) (hx : x ∉ U) (c : x ∈ closure U) :
    ¬ ContinuousWithinAt (deriv F) (Icc 0 1) x := by
  intro k
  obtain ⟨δ,hδ,w⟩ := Metric.continuousWithinAt_iff.mp k (1/2) (by norm_num)
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp c δ hδ
  obtain ⟨a,b,m,_,_,g,e⟩ := h.gap y hy
  rw [Real.dist_eq,abs_lt] at d
  obtain ⟨z,hz,dz,s⟩ : ∃ z ∈ Ioo a b, dist z x < δ ∧ 1/2 < deriv (gapWave a b) z := by
    rcases h.apart hx g with l|l
    · obtain ⟨z,hz,q,s⟩ := steepLeft (m.1.trans m.2) (sub_pos.mpr m.1)
      refine ⟨z,hz,?_,s⟩
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hz.1]
    · obtain ⟨z,hz,q,s⟩ := steepRight (m.1.trans m.2) (sub_pos.mpr m.2)
      refine ⟨z,hz,?_,s⟩
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hz.2]
  have t := w (sub (g hz)) dz
  rw [(h.flat hx).deriv,(h.near hz e).deriv_eq,Real.dist_eq,sub_zero] at t
  linarith [le_abs_self (deriv (gapWave a b) z)]

end Patched

theorem patchedBad (h : Patched (Ioo 0 1 \ S) F) (i : interior S = ∅) (s : S ⊆ Icc 0 1) :
    S ⊆ Chapter06.badSet (deriv F) (Icc 0 1) := by
  intro x hx
  refine ⟨s hx,h.jump (sdiff_subset.trans Ioo_subset_Icc_self) (fun q => q.2 hx) ?_⟩
  have d := (interior_eq_empty_iff_dense_compl.mp i).open_subset_closure_inter
    (isOpen_Ioo (a := (0:ℝ)) (b := 1))
  have q := closure_minimal d isClosed_closure
  rw [closure_Ioo zero_ne_one] at q
  exact q (s hx)

theorem patchOn (D : CantorGapListing P) {n : ℕ} :
    EqOn (cantorPatch D) (gapWave (D.a n) (D.b n)) (Ioo (D.a n) (D.b n)) := by
  intro x hx
  have h : ∃ i, x ∈ Ioo (D.a i) (D.b i) := ⟨n,hx⟩
  have e : h.choose = n := by
    by_contra k
    exact disjoint_left.mp (D.separate _ _ k) h.choose_spec hx
  rw [cantorPatch,dif_pos h,e]

theorem patchedListing (D : CantorGapListing P) : Patched (Ioo 0 1 \ P) (cantorPatch D) where
  zero x hx := by
    rw [D.cover,mem_iUnion] at hx
    exact dif_neg hx
  gap x hx := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (D.cover ▸ hx)
    have g : Ioo (D.a n) (D.b n) ⊆ Ioo 0 1 \ P := D.cover ▸ subset_iUnion_of_subset n subset_rfl
    have q := (Ioo_subset_Ioo_iff (D.lt n)).mp (g.trans sdiff_subset)
    exact ⟨D.a n,D.b n,hn,q.1,q.2,g,patchOn D⟩

/-- Every closed set containing both ends of the unit interval has a patched function: use the
nearest points of the set on both sides. -/
theorem patchedExists (c : IsClosed S) (s : S ⊆ Icc 0 1) (h0 : (0:ℝ) ∈ S) (h1 : (1:ℝ) ∈ S) :
    ∃ F, Patched (Ioo 0 1 \ S) F := by
  classical
  refine ⟨fun x => if x ∈ Ioo 0 1 \ S then gapWave (sSup (S ∩ Iic x)) (sInf (S ∩ Ici x)) x else 0,
    fun x hx => if_neg hx,fun x hx => ?_⟩
  have k : IsCompact S := isCompact_Icc.of_isClosed_subset c s
  have l := (k.inter_right isClosed_Iic).isGreatest_sSup ⟨0,h0,hx.1.1.le⟩
  have u := (k.inter_right isClosed_Ici).isLeast_sInf ⟨1,h1,hx.1.2.le⟩
  set a := sSup (S ∩ Iic x)
  set b := sInf (S ∩ Ici x)
  have empty {z : ℝ} (hz : z ∈ Ioo a b) : z ∉ S := fun q => (le_total z x).elim
    (fun t => (l.2 ⟨q,t⟩).not_gt hz.1) (fun t => (u.2 ⟨q,t⟩).not_gt hz.2)
  have a0 := (s l.1.1).1
  have b1 := (s u.1.1).2
  have g : Ioo a b ⊆ Ioo 0 1 \ S := fun z hz => ⟨⟨a0.trans_lt hz.1,hz.2.trans_le b1⟩,empty hz⟩
  have ne {z : ℝ} (q : z ∈ S) : z ≠ x := fun e => hx.2 (e ▸ q)
  refine ⟨a,b,⟨lt_of_le_of_ne l.1.2 (ne l.1.1),lt_of_le_of_ne u.1.2 (ne u.1.1).symm⟩,a0,b1,g,?_⟩
  intro y hy
  have l' : IsGreatest (S ∩ Iic y) a := ⟨⟨l.1.1,hy.1.le⟩,fun z hz => by
    by_contra! q
    exact (lt_or_ge z b).elim (fun t => empty ⟨q,t⟩ hz.1) fun t => (hy.2.trans_le t).not_ge hz.2⟩
  have u' : IsLeast (S ∩ Ici y) b := ⟨⟨u.1.1,hy.2.le⟩,fun z hz => by
    by_contra! q
    exact (lt_or_ge a z).elim (fun t => empty ⟨t,q⟩ hz.1) fun t => (t.trans_lt hy.1).not_ge hz.2⟩
  simp only [if_pos (g hy),l'.csSup_eq,u'.csInf_eq]

/-- A closed set of positive measure without interior: remove a small open set containing the
rational points. -/
theorem fatSet : ∃ S : Set ℝ, IsClosed S ∧ S ⊆ Icc 0 1 ∧ (0:ℝ) ∈ S ∧ (1:ℝ) ∈ S ∧
    interior S = ∅ ∧ volume S ≠ 0 := by
  obtain ⟨V,hV,o,small⟩ := (range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt (μ := volume) 1
    (by rw [(countable_range _).measure_zero volume]; exact zero_lt_one)
  have fin : ({0,1} : Set ℝ).Finite := by simp
  refine ⟨{0,1} ∪ Icc 0 1 \ V,fin.isClosed.union (isClosed_Icc.sdiff o),?_,by simp,by simp,?_,?_⟩
  · rintro z ((rfl|rfl)|h)
    · simp
    · simp
    · exact h.1
  · by_contra k
    obtain ⟨z,⟨⟨q,rfl⟩,n⟩,hz⟩ := ((Rat.denseRange_cast (𝕜 := ℝ)).diff_finite fin).exists_mem_open
      isOpen_interior (nonempty_iff_ne_empty.mpr k)
    exact (interior_subset hz).elim n fun t => t.2 (hV ⟨q,rfl⟩)
  · intro z
    have t : volume (Icc (0:ℝ) 1) ≤ volume ({0,1} ∪ Icc 0 1 \ V) + volume V :=
      (measure_mono fun z hz => by by_cases v : z ∈ V <;> simp [v,hz]).trans (measure_union_le _ _)
    rw [z,zero_add,Real.volume_Icc] at t
    exact t.not_gt (by simpa using small)

end
end Abbott.UnderstandingAnalysis.Chapter07
