import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Exhaustion

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Complex Chapter03 Chapter04
open scoped Topology Polynomial

def gap (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
lemma gapPos (n) : 0 < gap n := by unfold gap; positivity
lemma gapLimit : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def slabs (n : ℕ) (E : Set ℝ) := closedBall (0:ℂ) ((n:ℝ)+1) ∩ re ⁻¹' E

theorem p213_l03 (n : ℕ) {E : Set ℝ} (c : IsClosed E) :
    IsCompact (slabs n E) ∧ ∀ p ∉ slabs n E,
      ¬Bornology.IsBounded (connectedComponentIn (slabs n E)ᶜ p) := by
  refine ⟨(isCompact_closedBall ..).inter_right (c.preimage continuous_re),?_⟩
  intro p hp b
  let D := connectedComponentIn (slabs n E)ᶜ p
  obtain ⟨M,m⟩ := b.exists_norm_le
  let R := |M|+(n:ℝ)+2
  have l : (n:ℝ)+1 < R := by unfold R; linarith [abs_nonneg M]
  have j : M < R := by unfold R; linarith [le_abs_self M,Nat.cast_nonneg (α := ℝ) n]
  by_cases h : p ∈ closedBall (0:ℂ) ((n:ℝ)+1)
  · let g := fun t : ℝ => (p.re:ℂ)+t*I
    have u : range g ⊆ (slabs n E)ᶜ := by
      rintro _ ⟨t,rfl⟩ hz
      exact hp ⟨h,by simpa [g] using (show (g t).re ∈ E from hz.2)⟩
    have v : p ∈ range g := ⟨p.im,by simp [g]⟩
    have w := m _ ((isPreconnected_range (show Continuous g by unfold g; fun_prop)).subset_connectedComponentIn v u (mem_range_self R))
    have d := (abs_im_le_norm (g R)).trans w
    simp [g] at d; linarith [le_abs_self R]
  have y := outerConnected (0:ℂ) (by positivity : 0 ≤ (n:ℝ)+1)
  have r : ‖(R:ℂ)‖ = R := by simp [abs_of_pos (show 0 < R by unfold R; positivity)]
  have v := m _ (y.subset_connectedComponentIn h (compl_subset_compl.mpr inter_subset_left)
    (show (R:ℂ) ∈ (closedBall (0:ℂ) ((n:ℝ)+1))ᶜ by simpa [mem_closedBall,abs_of_pos (show 0 < R by unfold R; positivity)] using l))
  exact j.not_ge (r ▸ v)
abbrev CompactSlabsWithoutHoles := p213_l03

def strips (n : ℕ) := slabs n ({0} ∪ {x | gap n ≤ |x|})

theorem p213_l07 (n : ℕ) :
    IsCompact (strips n) ∧ IsConnected (strips n)ᶜ ∧
      (∃ A B C : Set ℂ, strips n = A ∪ B ∪ C ∧
        IsConnected A ∧ IsConnected B ∧ IsConnected C ∧
        IsClosed A ∧ IsClosed B ∧ IsClosed C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) := by
  obtain ⟨k,h⟩ := p213_l03 n (E := {0} ∪ {x | gap n ≤ |x|}) (isClosed_singleton.union
    (isClosed_le (continuous_const (y := gap n)) continuous_id.abs))
  have l := gapPos n
  let D := closedBall (0:ℂ) ((n:ℝ)+1)
  let A := D ∩ {z | z.re ≤ -gap n}
  let B := D ∩ {z | z.re = 0}
  let C := D ∩ {z | gap n ≤ z.re}
  have m : gap n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have d : Convex ℝ D := convex_closedBall _ _
  refine ⟨k,?_,A,B,C,?_,⟨⟨-1,by simp [A,D,mem_closedBall,m]⟩,
    (d.inter (convex_halfSpace_le reCLM.toLinearMap.isLinear _)).isPreconnected⟩,
    ⟨⟨0,by simp [B,D,mem_closedBall]; positivity⟩,
      (d.inter (convex_hyperplane reCLM.toLinearMap.isLinear _)).isPreconnected⟩,
    ⟨⟨1,by simp [C,D,mem_closedBall,m]⟩,
      (d.inter (convex_halfSpace_ge reCLM.toLinearMap.isLinear _)).isPreconnected⟩,
    isClosed_closedBall.inter (isClosed_le continuous_re continuous_const),
    isClosed_closedBall.inter (isClosed_eq continuous_re continuous_const),
    isClosed_closedBall.inter (isClosed_le continuous_const continuous_re),
    disjoint_left.mpr fun z a b => by simp only [A,B,C,mem_inter_iff,mem_setOf_eq] at a b; linarith,
    disjoint_left.mpr fun z a c => by simp only [A,B,C,mem_inter_iff,mem_setOf_eq] at a c; linarith,
    disjoint_left.mpr fun z b c => by simp only [A,B,C,mem_inter_iff,mem_setOf_eq] at b c; linarith⟩
  · obtain ⟨_,⟨⟨p,hp,rfl⟩,u⟩,q⟩ := p095_l68 k
    have e : (strips n)ᶜ = connectedComponentIn (strips n)ᶜ p := by
      refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
      erw [← q (connectedComponentIn (strips n)ᶜ z) ⟨⟨z,hz,rfl⟩,h z hz⟩]
      exact mem_connectedComponentIn hz
    rw [e]
    exact isConnected_connectedComponentIn_iff.mpr hp
  ext z
  have w : gap n ≤ |z.re| ↔ gap n ≤ z.re ∨ gap n ≤ -z.re := by
    rcases le_total 0 z.re with i|i
    · rw [abs_of_nonneg i]; constructor <;> intro a
      · exact .inl a
      exact a.resolve_right (by linarith)
    rw [abs_of_nonpos i]; constructor <;> intro a
    · exact .inr a
    exact a.resolve_left (by linarith)
  simp only [strips,slabs,A,B,C,D,mem_union,mem_inter,mem_preimage,mem_singleton_iff,
    mem_setOf_eq]
  change (_ ∧ (_ ∨ gap n ≤ |z.re|)) ↔ _
  rw [w]
  constructor
  · rintro ⟨i,a|b|c⟩
    · exact .inl (.inr ⟨i,a⟩)
    · exact .inr ⟨i,b⟩
    exact .inl (.inl ⟨i,by change z.re ≤ -gap n; linarith⟩)
  rintro ((⟨i,a⟩|⟨i,b⟩)|⟨i,c⟩)
  · exact ⟨i,.inr (.inr (by linarith [show z.re ≤ -gap n from a]))⟩
  · exact ⟨i,.inl b⟩
  exact ⟨i,.inr (.inl c)⟩
abbrev ThreeClosedConnectedStrips := p213_l07

theorem p213_l13 : Monotone strips ∧ (⋃ n, strips n) = univ := by
  constructor
  · intro i j h z hz
    have v : gap j ≤ gap i := one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast h : (i:ℝ) ≤ j) _)
    exact ⟨closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right h 1) hz.1,
      hz.2.imp_right fun b => v.trans b⟩
  apply eq_univ_of_forall
  intro z
  have b : ∀ᶠ n in atTop, z.re = 0 ∨ gap n ≤ |z.re| := by
    by_cases h : z.re = 0
    · exact Eventually.of_forall fun _ => .inl h
    exact (gapLimit.eventually (gt_mem_nhds (abs_pos.mpr h))).mono fun _ j => .inr j.le
  obtain ⟨i,m,t⟩ := (b.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ‖z‖))).exists
  exact mem_iUnion.mpr ⟨i,mem_closedBall_zero_iff.mpr (by linarith),m⟩
abbrev StripsCoverThePlane := p213_l13

theorem p213_l08 (E : ℕ → Set ℝ) (c : ∀ n, IsClosed (E n))
    (t : ∀ x, ∀ᶠ n in atTop, x ∈ E n) (f : ℝ → ℂ) (g : ℕ → ℝ → ℂ)
    (h : ∀ n x, x ∈ E n → ∀ᶠ y in 𝓝 x, g n y = f x) :
    ∃ P : ℕ → ℂ[X], ∀ z : ℂ, Tendsto (fun n => (P n).eval z) atTop (𝓝 (f z.re)) := by
  have a (n) : ∃ P : ℂ[X], ∀ z ∈ slabs n (E n), dist (f z.re) (P.eval z) < gap n := by
    let U := {z : ℂ | ∃ b, ∀ᶠ w in 𝓝 z, g n w.re = b}
    have o : IsOpen U := by
      apply isOpen_iff_mem_nhds.mpr
      rintro z ⟨b,hb⟩
      exact hb.eventually_nhds.mono fun _ u => ⟨b,u⟩
    have d : DifferentiableOn ℂ (fun z => g n z.re) U := by
      rintro z ⟨b,hb⟩
      exact (differentiableAt_const b).congr_of_eventuallyEq hb |>.differentiableWithinAt
    have s : slabs n (E n) ⊆ U := fun z hz =>
      ⟨f z.re,(continuous_re.tendsto z).eventually (h n _ hz.2)⟩
    obtain ⟨k,l⟩ := p213_l03 n (c n)
    obtain ⟨P,b⟩ := polyNear o k s d l (gapPos n)
    exact ⟨P,fun z hz => by rw [← (h n _ hz.2).self_of_nhds]; exact b z hz⟩
  choose P b using a
  refine ⟨P,fun z => Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  filter_upwards [gapLimit.eventually (gt_mem_nhds e),t z.re,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ‖z‖)] with n v i j
  rw [dist_comm]
  exact (b n z ⟨mem_closedBall_zero_iff.mpr (by linarith),i⟩).trans v
abbrev LocallyConstantSlabLimits := p213_l08

def spike (x : ℝ) : ℂ := if x = 0 then 1 else 0

lemma vertical : ∃ P : ℕ → ℂ[X], ∀ z : ℂ,
    Tendsto (fun n => (P n).eval z) atTop (𝓝 (spike z.re)) := by
  apply p213_l08 (fun n => {0} ∪ {x | gap n ≤ |x|})
    (fun n => isClosed_singleton.union (isClosed_le continuous_const continuous_id.abs)) _
    spike (fun n x => if |x| < gap n/2 then 1 else 0)
  · intro n x m
    rcases m with h|h
    · obtain rfl : x = 0 := h
      filter_upwards [Ioo_mem_nhds (neg_neg_of_pos (half_pos (gapPos n)))
        (half_pos (gapPos n))] with y hy
      simp [abs_lt.mpr hy,spike]
    change gap n ≤ |x| at h
    have v := gapPos n
    filter_upwards [(continuous_abs.tendsto x).eventually (lt_mem_nhds
      (show gap n/2 < |x| by linarith))] with y hy
    simp [spike,(abs_pos.mp (v.trans_le h)),not_lt.mpr hy.le]
  intro x
  by_cases h : x = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  exact (gapLimit.eventually (gt_mem_nhds (abs_pos.mpr h))).mono fun _ j => Or.inr j.le

theorem example_9_2_4 : ∃ P : ℕ → ℂ[X], ∀ z : ℂ,
    Tendsto (fun n => (P n).eval z) atTop (𝓝 (spike z.im)) := by
  obtain ⟨P,h⟩ := vertical
  exact ⟨fun n => (P n).comp (Polynomial.C (-I)*Polynomial.X),fun z => by
    simpa [Polynomial.eval_comp] using h (-I*z)⟩
abbrev IndicatorOfRealLine := example_9_2_4

theorem exercise_9_2_5 : ∃ P : ℕ → ℂ[X], ∀ z : ℂ,
    Tendsto (fun n => (P n).eval z) atTop (𝓝 (if z = 0 then 1 else 0)) := by
  obtain ⟨P,h⟩ := vertical
  obtain ⟨Q,j⟩ := example_9_2_4
  refine ⟨fun n => P n * Q n,fun z => ?_⟩
  have e : spike z.re * spike z.im = if z = 0 then 1 else 0 := by
    by_cases a : z.re = 0 <;> by_cases b : z.im = 0 <;>
      simp [spike,a,b,Complex.ext_iff]
  simpa only [Polynomial.eval_mul,e] using (h z).mul (j z)
abbrev IndicatorOfOrigin := exercise_9_2_5

lemma jumpAtZero {f : ℂ → ℂ} (h : f 0 = 1) (v : ∀ t : ℝ, 0 < t → f (t*I) = 0) :
    ¬ContinuousAt f 0 := by
  intro c
  have a : Tendsto (fun n => (gap n:ℂ)*I) atTop (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto _).comp gapLimit).mul_const I
  have j := tendsto_nhds_unique (c.tendsto.comp a)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (v _ (gapPos n)).symm))
  exact one_ne_zero (h.symm.trans j)

theorem p213_l16 (P : ℕ → ℂ[X]) : ¬CompactLimit (fun n z => (P n).eval z)
    (fun z => spike z.im) univ :=
  fun h => jumpAtZero (f := fun z => spike z.im) (by simp [spike])
    (fun t ht => by simp [spike,ht.ne']) ((p084_l07 isOpen_univ h
      (fun n => (P n).continuous.continuousOn)).continuousAt univ_mem)
abbrev NoCompactRealLineLimit := p213_l16

theorem p214_l18 (P : ℕ → ℂ[X]) {V : Set ℂ} (h : V ∈ 𝓝 0) :
    ¬TendstoUniformlyOn (fun n z => (P n).eval z)
      (fun z => if z = 0 then 1 else 0) atTop V :=
  fun t => jumpAtZero (f := fun z => if z = 0 then 1 else 0) (by simp)
    (fun t ht => by simp [ht.ne',I_ne_zero]) ((t.continuousOn
      (Eventually.of_forall fun n => (P n).continuous.continuousOn).frequently).continuousAt h)
abbrev NoUniformLimitAroundOrigin := @p214_l18

theorem exercise_9_2_6 : ∃ P : ℕ → ℂ[X], ∀ z : ℂ,
    Tendsto (fun n => (P n).eval z) atTop (𝓝 (⌊z.re⌋ : ℂ)) := by
  let E := fun n => ⋂ j : ℤ, (Ioo ((j:ℝ)-gap n) (j:ℝ))ᶜ
  have t (x : ℝ) : ∀ᶠ n in atTop, x ∈ E n := by
    filter_upwards [gapLimit.eventually (gt_mem_nhds
      (sub_pos.mpr (Int.lt_floor_add_one x)))] with n hn
    apply mem_iInter.mpr
    intro j h
    have u : ⌊x⌋+1 ≤ j := Int.add_one_le_iff.mpr (Int.floor_lt.mpr h.2)
    have b : (⌊x⌋:ℝ)+1 ≤ j := by exact_mod_cast u
    linarith [h.1]
  apply p213_l08 E (fun n => isClosed_iInter fun _ => isOpen_Ioo.isClosed_compl) t
    (fun x => (⌊x⌋:ℂ)) (fun n x => (⌊x+gap n/2⌋:ℂ))
  intro n x hx
  have a : x ≤ (⌊x⌋:ℝ)+1-gap n := by
    apply le_of_not_gt
    intro b
    apply mem_iInter.mp hx (⌊x⌋+1)
    push_cast
    exact ⟨b,Int.lt_floor_add_one _⟩
  have b := gapPos n
  filter_upwards [Ioo_mem_nhds (show (⌊x⌋:ℝ)-gap n/2 < x by linarith [Int.floor_le x])
    (show x < (⌊x⌋:ℝ)+1-gap n/2 by linarith)] with y hy
  rw [Int.floor_eq_iff.mpr (show (⌊x⌋:ℝ) ≤ y+gap n/2 ∧ y+gap n/2 < (⌊x⌋:ℝ)+1 by
    constructor <;> linarith [hy.1,hy.2])]
abbrev RealPartFloorLimit := exercise_9_2_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
