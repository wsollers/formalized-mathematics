import Lebl.BasicAnalysis1.Chapter07.Images
import Lebl.BasicAnalysis1.Chapter05.PowerTest
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric Chapter05
open scoped Topology
variable {a b c d : ℝ} {P : Type*} [MetricSpace P]

theorem p292_l51 (p : a ≤ b) (f g : Segment a b) :
    |area (stretch p f) a b-area (stretch p g) a b| ≤ dist f g * (b-a) := by
  have h := (lemma_5_2_7 p (stretchCont p f).continuousOn).sub
    (lemma_5_2_7 p (stretchCont p g).continuousOn)
  rw [← h.2]
  apply p185_l74 h.1
  intro t ht
  simpa [Real.dist_eq] using!
    (ContinuousMap.dist_apply_le_dist (f := f) (g := g) (projIcc a b p t))
abbrev UniformIntegralEstimate := @p292_l51 -- 292:51-67 Integrating differences costs at most interval length times uniform distance.

theorem totalAreaContinuous (p : a ≤ b) :
    Continuous (fun f : Segment a b => area (stretch p f) a b) := by
  apply UniformContinuous.continuous
  apply example_7_5_13
  exact ⟨b-a,fun f g => by rw [Real.dist_eq,mul_comm]; exact p292_l51 p f g⟩

theorem p292_l69 (p : a ≤ b) (F : Icc a b × P → ℝ) (h : Continuous F) :
    Continuous fun y => area (fun x => F (projIcc a b p x,y)) a b := by
  let f : P → Segment a b := fun y => ⟨fun x => F (x,y),h.comp (continuous_id.prodMk continuous_const)⟩
  exact (totalAreaContinuous p).comp (ContinuousMap.continuous_of_continuous_uncurry f
    (h.comp (continuous_snd.prodMk continuous_fst)))
abbrev IntegralWithGeneralParameter := @p292_l69 -- 292:69-71 Compactness is needed only on the integration interval, not on the parameter space.

theorem proposition_7_5_12 (p : a ≤ b) (F : Icc a b × Icc c d → ℝ) (h : Continuous F) :
    Continuous fun y => area (fun x => F (projIcc a b p x,y)) a b := p292_l69 p F h
abbrev IntegralOnRectangle := @proposition_7_5_12 -- 292:3-68 Integrating the first variable on a closed rectangle preserves continuity in the second.

theorem p292_l70 (p : a ≤ b) {F : ℝ × ℝ → ℝ} {y r : ℝ} (q : 0 < r)
    (h : ContinuousOn F (Icc a b ×ˢ Icc (y-r) (y+r))) :
    ContinuousAt (fun t => area (fun x => F (projIcc a b p x,t)) a b) y := by
  have k : ContinuousOn (fun t => area (fun x => F (projIcc a b p x,t)) a b)
      (Icc (y-r) (y+r)) := by
    rw [continuousOn_iff_continuous_restrict]
    exact proposition_7_5_12 (c := y-r) (d := y+r) p (fun z => F (z.1.val,z.2.val))
      (h.comp_continuous (by fun_prop) fun z => ⟨z.1.property,z.2.property⟩)
  exact k.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
abbrev LocalParameterWindow := @p292_l70 -- 292:69-71 A single closed parameter window around the center suffices for continuity there.

def transform (k : C(Slab × Slab,ℝ)) (f : UnitMaps) (x : Slab) :=
  area (fun y => k (x,projIcc 0 1 zero_le_one y)*stretch zero_le_one f y) 0 1

theorem exercise_7_5_9_a (k : C(Slab × Slab,ℝ)) (f : UnitMaps) :
    Continuous (transform k f) :=
  p292_l69 zero_le_one (fun z : Slab × Slab => k (z.2,z.1)*f z.1) (by fun_prop)
abbrev ContinuousKernelOutput := exercise_7_5_9_a -- 294:27-38 The integral operator of a continuous kernel has continuous values.

def kernelMap (k : C(Slab × Slab,ℝ)) (f : UnitMaps) : UnitMaps :=
  ⟨transform k f,exercise_7_5_9_a k f⟩
theorem exercise_7_5_9_b (k : C(Slab × Slab,ℝ)) : Continuous (kernelMap k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact p292_l69 zero_le_one (fun z : Slab × (UnitMaps × Slab) => k (z.2.2,z.1)*z.2.1 z.1)
    (by fun_prop)
abbrev ContinuousKernelOperator := exercise_7_5_9_b -- 294:39-39 Joint continuity including the input function gives continuity in the uniform metric.

def layer (x y : ℝ) := 2*x*y/(x^4+y^2)
theorem exercise_7_5_17_a (y : ℝ) : Continuous (fun x => layer x y) ∧
    ∀ a b : ℝ, a ≤ b → RI (fun x => layer x y) a b := by
  have h : Continuous (fun x => layer x y) := by
    by_cases e : y = 0
    · subst_vars; unfold layer; simp; exact continuous_const
    · apply Continuous.div (by fun_prop) (by fun_prop)
      exact fun x => ne_of_gt (add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero e))
  exact ⟨h,fun _ _ p => lemma_5_2_7 p h.continuousOn⟩
abbrev IntegrableHorizontalLayers := exercise_7_5_17_a -- 295:29-37 Horizontal sections are continuous and Riemann integrable on every compact interval.

theorem exercise_7_5_17_b (x : ℝ) : Continuous (layer x) := by
  by_cases e : x = 0
  · subst_vars; unfold layer; simp; exact continuous_const
  · unfold layer
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun y => ne_of_gt (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg y))
abbrev ContinuousVerticalLayers := exercise_7_5_17_b -- 295:38-38 Vertical sections are continuous too.

theorem exercise_7_5_17_c : ¬ContinuousAt (fun z : ℝ × ℝ => layer z.1 z.2) (0,0) := by
  intro h
  obtain ⟨δ,p,m⟩ := definition_7_5_1.mp h 1 zero_lt_one
  let t := min (δ/2) (1/2)
  have a : 0 < t := lt_min (by positivity) (by norm_num)
  have b : t < δ := lt_of_le_of_lt (min_le_left ..) (half_lt_self p)
  have c : t ≤ 1/2 := min_le_right ..
  have i := m (t,t^2) (by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos a,abs_of_nonneg (sq_nonneg t),max_lt_iff]
    exact ⟨b,by nlinarith⟩)
  have e : layer t (t^2) = 1/t := by
    unfold layer
    have : 0 < t^4 + (t^2)^2 := by positivity
    field_simp; ring
  rw [Real.dist_eq,e,show layer 0 0 = 0 by simp [layer],sub_zero,abs_of_pos (by positivity)] at i
  linarith [(div_lt_iff₀ a).mp i]
abbrev ParabolicObstruction := exercise_7_5_17_c -- 295:39-39 The values on a shrinking parabola grow without bound.

abbrev p295_l43 := Real.hasDerivAt_arctan
abbrev ArctangentDerivative := p295_l43 -- 295:43-50 The supplied derivative identifies the section primitive.

theorem layerArea (y : ℝ) (h : y ≠ 0) :
    area (fun x => layer x y) 0 1 = Real.arctan (1/y) := by
  have d (x : ℝ) : HasDerivAt (fun t => Real.arctan (t^2/y)) (layer x y) x := by
    convert! (((hasDerivAt_id' x).fun_pow 2).div_const y).arctan using 1
    have u : 0 < x^4+y^2 := add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero h)
    have v : 0 < 1+(x^2/y)^2 := by positivity
    unfold layer; field_simp; ring
  simpa using everywhere (exercise_7_5_17_a y).1 d 0 1

theorem exercise_7_5_17_d : ¬ContinuousAt (fun y => area (fun x => layer x y) 0 1) 0 := by
  intro h
  have k := proposition_7_5_2.mp h recip recipNull
  have i : SeqLim (fun n => area (fun x => layer x (recip n)) 0 1) (Real.pi/2) := by
    have a : Tendsto (fun n : ℕ => 1/recip n) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop b)] with n hn
      simpa [recip] using hn.trans (le_add_of_nonneg_right zero_le_one)
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp a).congr'
      (Eventually.of_forall fun n => (layerArea _ (recipPos n).ne').symm)
  have z : area (fun x => layer x 0) 0 1 = 0 := by
    rw [continuousBridge zero_le_one (exercise_7_5_17_a _).1.continuousOn]
    simp [layer]
  exact (half_pos Real.pi_pos).ne (z.symm.trans (tendsto_nhds_unique k i))
abbrev IntegralDiscontinuousAtZero := exercise_7_5_17_d -- 295:40-42 The integrated layers at positive reciprocal parameters tend to pi over two instead of zero.

theorem p291_l65 : (∃ F : ℝ → ℝ → ℝ, (∀ y, RI (fun x => F x y) 0 1) ∧
    (∀ x, Continuous (F x)) ∧ ¬ContinuousAt (fun y => area (fun x => F x y) 0 1) 0) ∧
    (∃ F : ℝ → ℝ → ℝ, ¬ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ y, RI (fun x => F x y) 0 1) ∧ Continuous (fun y => area (fun x => F x y) 0 1)) := by
  let g : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  have r : RI g 0 1 :=
    (exercise_5_2_3 (lemma_5_2_7 zero_le_one (continuous_const (y := (0:ℝ))).continuousOn)
      (g := g) (fun x hx => by simp [g,hx.1.ne'])).1
  refine ⟨⟨layer,fun y => (exercise_7_5_17_a y).2 _ _ zero_le_one,exercise_7_5_17_b,
    exercise_7_5_17_d⟩,fun x _ => g x,?_,fun _ => r,continuous_const⟩
  intro h
  have k := (h (0,0) (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨recipNull.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))),
      Eventually.of_forall fun n => ⟨(peak n).property,by simp⟩⟩)
  have e : SeqLim (fun n => g (recip n)) 0 :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => by simp [g,(recipPos n).ne'])
  exact zero_ne_one ((tendsto_nhds_unique e k).trans (by simp [g]))
abbrev JointContinuitySufficientNotNecessary := p291_l65 -- 291:58-67 Separate continuity can fail the integral test, while a fixed endpoint jump leaves a constant integral.

theorem trimmedContinuous {F : ℝ × P → ℝ} (p : a ≤ b)
    (h : ContinuousOn F (Icc a b ×ˢ univ)) :
    Continuous fun y => area (fun x => F (x,y)) a b := by
  have c : Continuous (fun z : Icc a b × P => F (z.1.val,z.2)) :=
    h.comp_continuous (by fun_prop) (fun z => ⟨z.1.property,mem_univ _⟩)
  refine (p292_l69 p _ c).congr fun y => ?_
  exact (p188_l43 (lemma_5_2_7 p
    (c.comp (continuous_projIcc.prodMk (continuous_const (y := y)))).continuousOn)
    (g := fun x => F (x,y)) (fun x hx => by simp [projIcc_of_mem _ hx])).2.symm

theorem exercise_7_5_18 {F : ℝ × Ioo c d → ℝ} (p : a < b)
    (h : ContinuousOn F (Ioo a b ×ˢ univ)) {M : ℝ} (m : 0 ≤ M)
    (w : ∀ x ∈ Ioo a b, ∀ y, |F (x,y)| ≤ M) :
    let G := fun y x => if x ∈ Ioo a b then F (x,y) else 0
    (∀ y, RI (G y) a b) ∧ Continuous (fun y => area (G y) a b) := by
  intro G
  have B (y) (x) : |G y x| ≤ M := by
    unfold G; split
    · exact w _ ‹_› y
    · simpa using m
  have C (y) (x) (i : x ∈ Ioo a b) : ContinuousAt (G y) x := by
    have l : ContinuousAt (fun z => F (z,y)) x :=
      (h.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (x,y) ∈ Ioo a b ×ˢ univ from ⟨i,mem_univ _⟩))).comp (f := fun z => (z,y))
        (continuousAt_id.prodMk continuousAt_const)
    exact l.congr (by filter_upwards [isOpen_Ioo.mem_nhds i] with z hz; simp only [G,if_pos hz])
  have I (y) : RI (G y) a b := by
    apply theorem_5_2_9 p.le ⟨-M,M,fun x _ => abs_le.mp (B y x)⟩
    apply (show ({a,b} : Set ℝ).Finite by simp).subset
    rintro x ⟨i,j⟩
    by_contra k
    simp at k
    exact j (C y x ⟨i.1.lt_of_ne (Ne.symm k.1),i.2.lt_of_ne k.2⟩).continuousWithinAt
  let T := fun (n : ℕ) y => area (G y) (a+recip n) (b-recip n)
  have tail : ∀ᶠ n in atTop, a+recip n ≤ b-recip n := by
    filter_upwards [recipNull.eventually (gt_mem_nhds (half_pos (sub_pos.mpr p)))] with n hn
    linarith
  have t : TendstoUniformly T (fun y => area (G y) a b) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε i => ?_
    have z : SeqLim (fun n => 2*M*recip n) 0 := by simpa using recipNull.const_mul (2*M)
    filter_upwards [tail,z.eventually (gt_mem_nhds i)] with n hn en
    intro y
    have l := show a ≤ a+recip n by linarith [recipPos n]
    have r := show b-recip n ≤ b by linarith [recipPos n]
    have u := proposition_5_2_2 (f := G y) l (hn.trans r)
    have v := proposition_5_2_2 (f := G y) hn r
    obtain ⟨A,D⟩ := u.1.mp (I y)
    have L := abs_le.mp (p185_l74 A (fun x _ => B y x))
    have R := abs_le.mp (p185_l74 (v.1.mp D).2 (fun x _ => B y x))
    unfold T
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [u.2 (I y),v.2 D,L.1,L.2,R.1,R.2]
  refine ⟨I,t.continuous (Eventually.frequently (tail.mono fun n hn => ?_))⟩
  apply trimmedContinuous (F := fun z => G z.2 z.1) hn
  have sub : Icc (a+recip n) (b-recip n) ×ˢ (univ : Set (Ioo c d)) ⊆ Ioo a b ×ˢ univ :=
    fun z hz => ⟨⟨by linarith [hz.1.1,recipPos n],by linarith [hz.1.2,recipPos n]⟩,hz.2⟩
  exact (h.mono sub).congr fun z hz => by simp only [G,if_pos (sub hz).1]
abbrev BoundedOpenRectangle := @exercise_7_5_18 -- 295:51-60 Extend at endpoints by zero, then uniformly approximate by integrals trimmed at reciprocal distances.

end Lebl.BasicAnalysis1.Chapter07
