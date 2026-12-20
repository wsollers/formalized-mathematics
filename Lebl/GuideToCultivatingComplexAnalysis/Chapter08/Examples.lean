import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.OpenSets
import Mathlib.Logic.Denumerable

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Complex Chapter02 Chapter05
open scoped Topology

def latticePoint (x : ℤ × ℤ) : ℂ := x.1 + x.2 * I
def lattice := latticePoint ∘ (Denumerable.eqv (ℤ × ℤ)).symm

open Classical in
lemma copiesInjective {a : ℕ → ℂ} (h : Function.Injective a) (z : ℂ) :
    (copies a z).ncard = if z ∈ range a then 1 else 0 := by
  classical
  split
  · rename_i t
    obtain ⟨i,rfl⟩ := t
    have e : copies a (a i) = {i} := by ext j; simp [copies,h.eq_iff]
    simp [e]
  · rename_i t
    have e : copies a z = ∅ := Set.eq_empty_of_forall_notMem fun j hj => t ⟨j,hj⟩
    simp [e]

open Classical in
theorem exercise_8_2_2 :
    normalProduct (elementarySeq lattice id) univ ∧
    realizes univ (fun z => if z ∈ range latticePoint then 1 else 0)
      (canonical lattice id 1) := by
  have inj : Function.Injective latticePoint := by
    intro x y e
    apply Prod.ext
    · simpa [latticePoint] using congrArg re e
    · simpa [latticePoint] using congrArg im e
  have E : range lattice = range latticePoint := by
    rw [lattice,Set.range_comp,Equiv.range_eq_univ,image_univ]
  have h : escapes lattice := by
    intro K k
    obtain ⟨R,t⟩ := k.isBounded.exists_norm_le
    obtain ⟨N,w⟩ := exists_nat_gt R
    let J := Icc (-(N:ℤ)) (N:ℤ)
    have B : J.Finite := finite_Icc _ _
    refine ((B.prod B).preimage (Denumerable.eqv (ℤ × ℤ)).symm.injective.injOn).subset ?_
    intro i hi
    have r := (abs_re_le_norm (lattice i)).trans ((t _ hi.1).trans w.le)
    have u := (abs_im_le_norm (lattice i)).trans ((t _ hi.1).trans w.le)
    simp [lattice,Function.comp_def,latticePoint] at r u
    exact ⟨by exact_mod_cast abs_le.mp r,by exact_mod_cast abs_le.mp u⟩
  let μ : ℂ → ℕ := fun z => if z ∈ range latticePoint then 1 else 0
  have J : lists lattice μ := ⟨h,fun z _ => by
    erw [copiesInjective (inj.comp (Denumerable.eqv (ℤ × ℤ)).symm.injective),E]⟩
  have Z : μ 0 = 1 := if_pos ⟨(0,0),by simp [latticePoint]⟩
  simpa only [Z] using theorem_8_2_4 J (p201_l42 h)
abbrev GaussianLatticeProduct := exercise_8_2_2

def puncturedProduct (a : ℕ → ℂ) (i : ℕ) (z : ℂ) := Elementary (i+1) (a i / z)

lemma invertedFactor {a z : ℂ} (v : z ≠ 0) (m : ℕ) (e : a = z) :
    SimpleZero (fun x => Elementary m (a / x)) z := by
  subst a
  have D : AnalyticAt ℂ (fun x => Elementary m (z/x)) z :=
    (Differentiable.analyticAt (elementaryDiff m) _).comp
      (analyticAt_const.div analyticAt_id v)
  refine ⟨one_pos,D,D.analyticOrderAt_eq_natCast.mpr ⟨fun x => weight m (z/x)/x,
    by unfold weight correction; fun_prop (disch := assumption),
    div_ne_zero (exp_ne_zero _) v,?_⟩⟩
  filter_upwards [isOpen_ne.mem_nhds v] with x hx
  simp only [Elementary,definition_8_2_1,pow_one,smul_eq_mul,weight]
  field_simp <;> ring

theorem exercise_8_2_3 {a : ℕ → ℂ} (v : ∀ i, a i ≠ 0) (t : Tendsto a atTop (𝓝 0)) :
    normalProduct (puncturedProduct a) {0}ᶜ ∧
    realizes {0}ᶜ (fun z => (copies a z).ncard) (prodValue (puncturedProduct a)) := by
  have o : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have d (i) : Holomorphic (puncturedProduct a i) {0}ᶜ := fun z hz =>
    (elementaryDiff _ _).comp z ((differentiableAt_const _).div differentiableAt_fun_id hz)
  have H : normalProduct (puncturedProduct a) {0}ᶜ := by
    apply normalMajorant o d
    intro K s k
    obtain ⟨r,p,b⟩ := k.exists_cthickening_subset_open o s
    refine ⟨_,(summable_nat_add_iff 1).mpr halfSeries,?_⟩
    filter_upwards [t.eventually (ball_mem_nhds 0 (half_pos p))] with i hi
    intro z hz
    have q : r < ‖z‖ := by
      by_contra! l
      refine b (show (0:ℂ) ∈ cthickening r K from ?_) rfl
      rw [k.cthickening_eq_biUnion_closedBall p.le]
      exact mem_iUnion₂.mpr ⟨z,hz,by simpa [mem_closedBall] using l⟩
    have j : ‖a i/z‖ ≤ 1/2 := by
      rw [norm_div,div_le_iff₀ (p.trans q)]
      have : ‖a i‖ < r/2 := by simpa using mem_ball.mp hi
      linarith
    rw [norm_sub_rev]
    exact (lemma_8_2_3 (i+1) (j.trans (by norm_num))).trans
      (pow_le_pow_left₀ (norm_nonneg _) j _)
  refine ⟨H,(corollary_8_1_9 o d H).1,fun z hz => ?_⟩
  have k : (copies a z).Finite := by
    obtain ⟨N,b⟩ := eventually_atTop.mp (t.eventually (isOpen_ne.mem_nhds (Ne.symm hz)))
    exact (finite_Iio N).subset fun i hi => lt_of_not_ge fun w => b i w hi
  exact countProduct o d H hz k (fun i => by
    rw [puncturedProduct,elementaryZeroIff,div_eq_one_iff_eq hz]; rfl)
    fun i e => invertedFactor hz (i+1) e
abbrev InvertedCanonicalProduct := @exercise_8_2_3

def spiral (i : ℕ) : ℂ := Real.exp (((Denumerable.eqv ℤ).symm i : ℤ) : ℝ)
def spiralFactor := openFactor ({0}ᶜ : Set ℂ) spiral (fun _ => 0)

open Classical in
theorem exercise_8_2_11 :
    normalProduct spiralFactor {0}ᶜ ∧
    realizes {0}ᶜ (fun z => if ∃ n : ℤ, exp n = z then 1 else 0) (prodValue spiralFactor) := by
  let U := ({0}ᶜ : Set ℂ)
  let e := (Denumerable.eqv ℤ).symm
  have o : IsOpen U := isClosed_singleton.isOpen_compl
  have a (i) : ‖spiral i‖ = Real.exp (e i) := Complex.norm_of_nonneg (Real.exp_pos _).le
  have w (i) : Real.log ‖spiral i‖ = e i := by rw [a,Real.log_exp]
  have j : Function.Injective spiral := by
    intro i l t
    apply e.injective
    have b : (e i : ℝ) = e l := by rw [← w,← w,t]
    exact_mod_cast b
  have h : locallyFiniteList U spiral := by
    intro K s k
    have d : ContinuousOn (fun z : ℂ => Real.log ‖z‖) K :=
      continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.mpr (s hz)
    obtain ⟨R,b⟩ := (k.image_of_continuousOn d).isBounded.exists_norm_le
    obtain ⟨N,m⟩ := exists_nat_gt R
    refine ((finite_Icc (-(N:ℤ)) N).preimage e.injective.injOn).subset ?_
    intro i hi
    have t : ‖Real.log ‖spiral i‖‖ ≤ R := b _ (mem_image_of_mem _ hi)
    rw [w,Real.norm_eq_abs] at t
    exact_mod_cast abs_le.mp (t.trans m.le)
  have q (i) : (0:ℂ) ∉ U ∧ infDist (spiral i) Uᶜ = ‖spiral i-0‖ := by
    simp [U,infDist_singleton]
  have H := p206_l96 o h q
  have d := openFactorHolo q
  refine ⟨H,(corollary_8_1_9 o d H).1,fun z hz => ?_⟩
  have b : z ∈ range spiral ↔ ∃ n : ℤ, exp n = z := by
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨e i,by simp [spiral,e,ofReal_exp]⟩
    · rintro ⟨n,rfl⟩; exact ⟨e.symm n,by simp [spiral,e,ofReal_exp]⟩
  dsimp only
  rw [← b,← copiesInjective j z]
  exact countProduct o d H hz (h {z} (singleton_subset_iff.mpr hz) isCompact_singleton)
    (fun i => (openFactorZeros o q hz i).1) fun i => (openFactorZeros o q hz i).2
abbrev ExponentialLatticeProduct := exercise_8_2_11

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
