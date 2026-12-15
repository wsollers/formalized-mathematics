import Zorich.MathematicalAnalysis1.Chapter06.Criterion
import Zorich.MathematicalAnalysis1.Chapter04.Riemann

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory
variable {a b c d : ℝ} {f g : ℝ → ℝ}

-- 364:18-28 definition NullCover | Countable open covers; nonnegative extended sums allow empty padding and are independent of enumeration.
def definition_6_1_7 (s : Set ℝ) := ∀ ε : ℝ, 0 < ε → ∃ u v : ℕ → ℝ,
  s ⊆ ⋃ n, Ioo (u n) (v n) ∧ ∑' n, ENNReal.ofReal (v n-u n) ≤ ENNReal.ofReal ε

lemma cover_null {s : Set ℝ} (h : definition_6_1_7 s) : volume s = 0 := by
  by_contra! ne
  obtain ⟨ε,_,he,lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr ne)
  obtain ⟨u,v,hc,hv⟩ := h ε (ENNReal.ofReal_pos.mp he)
  exact lt.not_ge ((measure_mono hc).trans ((measure_iUnion_le _).trans (by simpa using hv)))

-- 364:18-28 claim NullCoverEquivalence | Recover open interval covers from the defining outer measure. Spend half the error on a cover and distribute the remaining half over enlargements of its half-open hulls.
theorem p364_l18 {s : Set ℝ} : definition_6_1_7 s ↔ volume s = 0 := by
  refine ⟨cover_null,fun h ε he => ?_⟩
  let η := ENNReal.ofReal (ε/2)
  have u : 0 < η := ENNReal.ofReal_pos.mpr (half_pos he)
  have D : StieltjesFunction.id.outer s < η := by
    rw [Real.volume_val,StieltjesFunction.measure] at h
    exact (show StieltjesFunction.id.outer s = 0 from h).trans_lt u
  rw [StieltjesFunction.outer,OuterMeasure.ofFunction_apply] at D
  simp only [iInf_lt_iff,exists_prop] at D
  obtain ⟨S,U,V⟩ := D
  obtain ⟨δ,p,q⟩ := ENNReal.exists_pos_sum_of_countable u.ne' ℕ
  have W (i : ℕ) : ∃ l r, S i ⊆ Ioo l r ∧
      ENNReal.ofReal (r-l) ≤ StieltjesFunction.id.length (S i)+δ i := by
    have H := ENNReal.lt_add_right ((ENNReal.le_tsum i).trans_lt (V.trans_le
      (show η ≤ ⊤ from le_top))).ne (ENNReal.coe_ne_zero.mpr (p i).ne')
    conv at H => lhs; rw [StieltjesFunction.length_eq]
    simp only [iInf_lt_iff,exists_prop,StieltjesFunction.id_apply] at H
    obtain ⟨l,r,sr,hr⟩ := H
    have C : ContinuousWithinAt (fun t => ENNReal.ofReal (t-l)) (Ioi r) r :=
      (ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousWithinAt
    obtain ⟨v,hv,rv⟩ := (((tendsto_order.mp C).2 _ hr).and self_mem_nhdsWithin).exists
    refine ⟨l,v,fun t ht => ?_,hv.le⟩
    have A := sr ⟨ht,notMem_botSet_of_lt (show t-1 < t by linarith)⟩
    exact ⟨A.1,A.2.trans_lt rv⟩
  choose l r k B using W
  refine ⟨l,r,U.trans (iUnion_mono k),(ENNReal.tsum_le_tsum B).trans ?_⟩
  rw [ENNReal.tsum_add]
  refine (add_le_add V.le q.le).trans ?_
  unfold η; rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le,add_halves]

-- 364:29-36 lemma FiniteNull | Includes a singleton as well as the empty set.
theorem lemma_6_1_2_a {s : Set ℝ} (h : s.Finite) : volume s = 0 := h.measure_zero _

-- 364:30-365:11 lemma CountableUnionNull | Finite families included by indexing with Fin n.
theorem lemma_6_1_2_b {ι : Type*} [Countable ι] {s : ι → Set ℝ}
    (h : ∀ i, volume (s i) = 0) : volume (⋃ i, s i) = 0 := measure_iUnion_null h

-- 364:32-365:13 lemma SubsetNull | No measurability hypothesis on the subset.
theorem lemma_6_1_2_c {s t : Set ℝ} (u : s ⊆ t) (h : volume t = 0) : volume s = 0 :=
  measure_mono_null u h

-- 364:33-365:30 lemma PositiveSegment | Positive length precludes an arbitrarily short cover.
theorem lemma_6_1_2_d (h : a < b) : ¬ definition_6_1_7 (Icc a b) :=
  fun u => (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' (by simpa using cover_null u)

-- 365:14-29 estimate CoverLength | Every finite open cover has total length at least the span.
theorem p365_l14 {n : ℕ} (u v : Fin n → ℝ) (h : Icc a b ⊆ ⋃ i, Ioo (u i) (v i)) :
    ENNReal.ofReal (b-a) ≤ ∑ i, ENNReal.ofReal (v i-u i) := by
  simpa [tsum_fintype] using (measure_mono (μ := volume) h).trans (measure_iUnion_le _)

-- 365:31-33 claim NullRationals | Countability suffices even though rationals are dense.
theorem p365_l31 : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _

-- 365:34-36 definition AlmostEverywhere | Restrict the predicate, not necessarily the measure space.
abbrev definition_6_1_8 (s : Set ℝ) (P : ℝ → Prop) := ∀ᵐ x ∂volume, x ∈ s → P x

-- 358:53-359:43 corollary ProperWithFiniteExceptions | Null exceptional sets suffice; specialize to finite sets without dividing by their cardinality.
theorem corollary_6_1_2 (hab : a < b) (h : Bounded f a b) {s : Set ℝ} (hs : s.Countable)
    (u : ∀ x ∈ Icc a b, x ∉ s → ContinuousWithinAt f (Icc a b) x) : Proper f a b := by
  apply (theorem_6_1 hab).mpr
  refine ⟨h,?_⟩
  filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ s} = 0 by simpa using hs.measure_zero volume)]
    with x hx hxb
  exact u x (Ioc_subset_Icc_self hxb) hx

-- 359:4-42 estimate BadCellsBudget | Good cells cost ε/2; k enlarged neighborhoods of radius 2δ₁ cost at most the remaining half.
theorem p359_l04 {C k δ ε u v : ℝ} (hc : 0 < C) (hk : 0 < k)
    (hd : δ ≤ ε/(8*C*k)) (hu : u < ε/2) (hv : v ≤ C*(4*δ*k)) : u+v < ε := by
  nlinarith [(le_div_iff₀ (by positivity : 0 < 8*C*k)).mp hd]

-- 359:44-79 corollary MonotoneProper | Either weak monotonicity direction, including constant functions.
theorem corollary_6_1_3 (hab : a < b)
    (h : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) : Proper f a b := by
  have B : Bounded f a b := by
    refine ⟨max |f a| |f b|,fun x hx => ?_⟩
    have u := abs_le.mp (le_max_left |f a| |f b|)
    have v := abs_le.mp (le_max_right |f a| |f b|)
    rcases h with h|h
    · exact abs_le.mpr ⟨u.1.trans (h (left_mem_Icc.mpr hab.le) hx hx.1),
        (h hx (right_mem_Icc.mpr hab.le) hx.2).trans v.2⟩
    · exact abs_le.mpr ⟨v.1.trans (h hx (right_mem_Icc.mpr hab.le) hx.2),
        (h (left_mem_Icc.mpr hab.le) hx hx.1).trans u.2⟩
  exact corollary_6_1_2 hab B (h.elim MonotoneOn.countable_not_continuousWithinAt
    AntitoneOn.countable_not_continuousWithinAt) (fun _ hx hn => by_contra fun u => hn ⟨hx,u⟩)

def dyadicCut (n : ℕ) := 1-(1/2:ℝ)^n
def dyadicStep (x : ℝ) := sSup (range dyadicCut ∩ Iic x)

-- 359:80-360:17 example DyadicStaircase | Levels 1−2⁻ⁿ, starting with n=0; every positive cut has a distinct left limit despite proper integrability.
theorem p359_l80 :
    MonotoneOn dyadicStep (Icc 0 1) ∧ Proper dyadicStep 0 1 ∧ dyadicStep 1 = 1 ∧
    ∀ n : ℕ, (∀ t ∈ Ico (dyadicCut n) (dyadicCut (n+1)), dyadicStep t = dyadicCut n) ∧
      ¬ ContinuousWithinAt dyadicStep (Icc 0 1) (dyadicCut (n+1)) := by
  have z : dyadicCut 0 = 0 := by simp [dyadicCut]
  have m : StrictMono dyadicCut := strictMono_nat_of_lt_succ fun n => by
    unfold dyadicCut; rw [pow_succ]; nlinarith [show 0 < (1/2:ℝ)^n by positivity]
  have u (n) : dyadicCut n < 1 := sub_lt_self _ (by positivity)
  have B (t) : BddAbove (range dyadicCut ∩ Iic t) := ⟨t,fun _ ht => ht.2⟩
  have H : MonotoneOn dyadicStep (Icc 0 1) := by
    intro x hx y _ l
    exact csSup_le_csSup (B y) ⟨_,mem_range_self 0,by simpa [z] using hx.1⟩
      (inter_subset_inter_right _ (Iic_subset_Iic.mpr l))
  have E (n : ℕ) (t) (ht : t ∈ Ico (dyadicCut n) (dyadicCut (n+1))) :
      dyadicStep t = dyadicCut n := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨mem_range_self n,ht.1⟩,?_⟩
    rintro _ ⟨⟨k,rfl⟩,l⟩
    exact m.monotone (Nat.le_of_lt_succ (m.lt_iff_lt.mp (lt_of_le_of_lt l ht.2)))
  refine ⟨H,corollary_6_1_3 zero_lt_one (.inl H),?_,fun n => ⟨E n,?_⟩⟩
  · refine le_antisymm (csSup_le ⟨_,mem_range_self 0,(u 0).le⟩ (fun _ h => h.2)) ?_
    have T : Tendsto dyadicCut atTop (𝓝 1) := by
      change Tendsto (fun n => dyadicCut n) atTop (𝓝 1)
      simpa [dyadicCut] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_sub 1
    exact le_of_tendsto T (Eventually.of_forall fun n => le_csSup (B 1) ⟨mem_range_self n,(u n).le⟩)
  intro c
  have L := m (Nat.lt_succ_self n)
  have D : ∀ᶠ t in 𝓝[<] (dyadicCut (n+1)), t ∈ Ico (dyadicCut n) (dyadicCut (n+1)) :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds L)).and self_mem_nhdsWithin
      |>.mono fun _ h => ⟨h.1.le,h.2⟩
  have A := c.mono_left (nhdsWithin_le_iff.mpr (D.mono fun _ h =>
    ⟨(show 0 ≤ dyadicCut n by rw [← z]; exact m.monotone (Nat.zero_le n)).trans h.1,
      (h.2.trans (u _)).le⟩))
  have R : Tendsto dyadicStep (𝓝[<] (dyadicCut (n+1))) (𝓝 (dyadicCut n)) :=
    tendsto_const_nhds.congr' (D.mono fun t ht => (E n t ht).symm)
  exact L.ne ((tendsto_nhds_unique R A).trans (E _ _ ⟨le_rfl,m (Nat.lt_succ_self _)⟩))

-- 362:30-31 proposition ProperAddition | Add sums before passing to the limit.
theorem proposition_6_1_4_a (h : Proper f a b) (k : Proper g a b) : Proper (f+g) a b := by
  obtain ⟨I,u⟩ := h.2
  obtain ⟨J,v⟩ := k.2
  refine ⟨h.1,I+J,p354_l23.mpr ?_⟩
  change Tendsto (fun q => definition_6_1_3 (f+g) q) _ _
  simpa [definition_6_1_3,add_mul,Finset.sum_add_distrib] using (p354_l23.mp u).add (p354_l23.mp v)

-- 362:32-32 proposition ProperScaling | Arbitrary real coefficient.
theorem proposition_6_1_4_b (h : Proper f a b) (c : ℝ) : Proper (c • f) a b := by
  obtain ⟨I,u⟩ := h.2
  refine ⟨h.1,c*I,p354_l23.mpr ?_⟩
  change Tendsto (fun q => definition_6_1_3 (c • f) q) _ _
  simpa [definition_6_1_3,mul_assoc,Finset.mul_sum] using (p354_l23.mp u).const_mul c

-- 362:33-33 proposition ProperModulus | Absolute values preserve boundedness and relative continuity.
theorem proposition_6_1_4_c (h : Proper f a b) : Proper (fun x => |f x|) a b := by
  apply (theorem_6_1 h.1).mpr
  exact ⟨by simpa [Bounded] using proposition_6_1_1 h,
    (spread_reg h).mono fun x hx hx' => (hx hx').abs⟩

-- 362:34-34 proposition ProperRestriction | Nondegenerate subsegment; degenerate orientations are introduced later.
theorem proposition_6_1_4_d (h : Proper f a b) (l : a ≤ c) (r : d ≤ b) (k : c < d) :
    Proper f c d := by
  obtain ⟨C,B⟩ := proposition_6_1_1 h
  exact (theorem_6_1 k).mpr ⟨⟨C,fun _ hx => B _ (Icc_subset_Icc l r hx)⟩,
    (spread_reg h).mono fun _ hx hx' => (hx (Ioc_subset_Ioc l r hx')).mono (Icc_subset_Icc l r)⟩

-- 362:35-35 proposition ProperProduct | The two exceptional sets may differ.
theorem proposition_6_1_4_e (h : Proper f a b) (k : Proper g a b) : Proper (f*g) a b := by
  obtain ⟨C,B⟩ := proposition_6_1_1 h
  obtain ⟨D,E⟩ := proposition_6_1_1 k
  refine (theorem_6_1 h.1).mpr ⟨⟨C*D,fun x hx => ?_⟩,?_⟩
  · rw [Pi.mul_apply,abs_mul]; exact mul_le_mul (B x hx) (E x hx) (abs_nonneg _) ((abs_nonneg _).trans (B x hx))
  · filter_upwards [spread_reg h,spread_reg k] with x u v hx
    exact (u hx).mul (v hx)

-- 363:4-13 estimate ModulusContraction | Cellwise difference cannot increase.
theorem p363_l04 (x y : ℝ) : abs (|x|-|y|) ≤ |x-y| := abs_abs_sub_abs_le_abs_sub x y

-- 363:33-67 estimate SquareSpreadBound | Factor before estimating squares on a bounded image.
theorem p363_l33 {x y C : ℝ} (u : |x| ≤ C) (v : |y| ≤ C) :
    |x^2-y^2| ≤ 2*C*|x-y| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le x y]) (abs_nonneg _)

-- 363:68-89 claim Polarization | Recover multiplication from differences of squares.
theorem p363_l68 (x y : ℝ) : x*y = ((x+y)^2-(x-y)^2)/4 := by ring

-- 363:90-364:13 claim IntegrableSubspace | Pointwise operations inherited from the ambient space of representatives.
def p363_l90 (hab : a < b) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Proper f a b}
  zero_mem' := corollary_6_1_1 hab continuousOn_const
  add_mem' := proposition_6_1_4_a
  smul_mem' c _ h := proposition_6_1_4_b h c

local notation "D" => Chapter04.example_4_1_11_rule
local notation "R" => Chapter04.example_4_1_12_rule

-- 366:25-57 example DirichletFailure | Independent dense tag choices give sums zero and b−a on every mesh.
theorem example_6_1_1 (hab : a < b) : Bounded D a b ∧ ¬ Proper D a b := by
  refine ⟨⟨1,by intros; unfold Chapter04.example_4_1_11_rule; split <;> norm_num⟩,fun h => ?_⟩
  obtain ⟨δ,hd,u⟩ := (p355_l13 hab).mp h _ (sub_pos.mpr hab)
  obtain ⟨q,hq⟩ := p353_l24 hab hd
  have pick (z : ℝ) (hz : z = 0 ∨ z = 1) :
      ∃ r : Tagged a b, r.p = q.p ∧ definition_6_1_3 D r = z*(b-a) := by
    have H (i) (hi : i < q.p.n) : ∃ x ∈ cell q.p i, D x = z := by
      have v := Chapter04.p177_l18 (q.p.inc i hi)
      have w : z ∈ D '' Ioo (q.p.x i) (q.p.x (i+1)) := hz.elim (fun e => e.symm ▸ v.1) (fun e => e.symm ▸ v.2)
      exact Set.image_mono Ioo_subset_Icc_self w
    choose! t ht he using H
    refine ⟨⟨q.p,t,ht⟩,rfl,?_⟩
    rw [← widths q.p,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => congrArg (· * dx q.p i) (he i (Finset.mem_range.mp hi))
  obtain ⟨p,hp,v⟩ := pick 1 (.inr rfl)
  obtain ⟨r,hr,w⟩ := pick 0 (.inl rfl)
  have t := u p r (by rwa [hp]) (by rwa [hr])
  simpa [v,w,abs_of_pos (sub_pos.mpr hab)] using t

lemma Rrange (x : ℝ) : R x ∈ Icc (0:ℝ) 1 := by
  by_cases h : Irrational x
  · simp [Chapter04.p177_l21.2 x h]
  obtain ⟨q,rfl⟩ := not_not.mp h
  rw [Chapter04.p177_l21.1]
  have hq : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
  exact ⟨by positivity,one_div_le_one_div_of_le one_pos hq |>.trans (by norm_num)⟩

-- 366:58-367:9 example RiemannProper | Countably many exceptions suffice, including zero.
theorem example_6_1_2 (hab : a < b) : Proper R a b :=
  corollary_6_1_2 hab ⟨1,fun x _ => by rw [abs_of_nonneg (Rrange x).1]; exact (Rrange x).2⟩
    (countable_range ((↑) : ℚ → ℝ)) fun x _ hx => (Chapter04.example_4_1_12 x hx).continuousWithinAt

-- 367:4-5 open p367_l04 | The reduced fraction 0/1 has value one, not its deleted limit zero; the exception at zero is spurious.
-- 367:10-15 example ContinuousOuter | The compact outer domain contains the whole inner range.
theorem example_6_1_3 (h : Proper f a b) (m : MapsTo f (Icc a b) (Icc c d))
    (g' : ContinuousOn g (Icc c d)) : Proper (g ∘ f) a b := by
  obtain ⟨C,u⟩ := isCompact_Icc.exists_bound_of_continuousOn g'
  exact (theorem_6_1 h.1).mpr ⟨⟨C,fun x hx => by simpa using u _ (m hx)⟩,
    (spread_reg h).mono fun _ k hx => (g' _ (m (Ioc_subset_Icc_self hx))).comp (k hx) m⟩

-- 367:16-22 counterexample DiscontinuousOuter | The nonzero indicator composed with reciprocal denominators on [1,2] gives Dirichlet.
theorem p367_l16 : ∃ G : ℝ → ℝ, Proper R 1 2 ∧ MapsTo R (Icc 1 2) (Icc 0 1) ∧
    Proper G 0 1 ∧ G ∘ R = D ∧ ¬ Proper (G ∘ R) 1 2 := by
  let G (x : ℝ) : ℝ := if x = 0 then 0 else 1
  have eq : G ∘ R = D := by
    ext x
    by_cases h : Irrational x
    · simp [G,Chapter04.p177_l21.2 x h,Chapter04.example_4_1_11_rule,h]
    obtain ⟨q,rfl⟩ := not_not.mp h
    have hq : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    simp [G,Chapter04.p177_l21.1,Chapter04.example_4_1_11_rule,h,hq]
  refine ⟨G,example_6_1_2 (by norm_num),fun _ _ => Rrange _,?_,eq,eq.symm ▸
    (example_6_1_1 (a := 1) (b := 2) (by norm_num)).2⟩
  apply corollary_6_1_2 zero_lt_one ⟨1,by intros; dsimp [G]; split <;> norm_num⟩ (countable_singleton 0)
  intro x _ hx
  exact (continuousAt_const.congr (Eventually.mono (isOpen_ne.mem_nhds hx)
    (fun y hy => (if_neg hy).symm))).continuousWithinAt

abbrev NullCover := @definition_6_1_7
abbrev FiniteNull := @lemma_6_1_2_a
abbrev CountableUnionNull := @lemma_6_1_2_b
abbrev SubsetNull := @lemma_6_1_2_c
abbrev PositiveSegment := @lemma_6_1_2_d
abbrev CoverLength := @p365_l14
abbrev NullRationals := @p365_l31
abbrev AlmostEverywhere := @definition_6_1_8
abbrev ProperWithFiniteExceptions := @corollary_6_1_2
abbrev NullCoverEquivalence := @p364_l18
abbrev DyadicStaircase := @p359_l80
abbrev BadCellsBudget := @p359_l04
abbrev MonotoneProper := @corollary_6_1_3
abbrev ProperAddition := @proposition_6_1_4_a
abbrev ProperScaling := @proposition_6_1_4_b
abbrev ProperModulus := @proposition_6_1_4_c
abbrev ProperRestriction := @proposition_6_1_4_d
abbrev ProperProduct := @proposition_6_1_4_e
abbrev ModulusContraction := @p363_l04
abbrev SquareSpreadBound := @p363_l33
abbrev Polarization := @p363_l68
abbrev IntegrableSubspace := @p363_l90
abbrev DirichletFailure := @example_6_1_1
abbrev RiemannProper := @example_6_1_2
abbrev ContinuousOuter := @example_6_1_3
abbrev DiscontinuousOuter := @p367_l16
end
end Zorich.MathematicalAnalysis1.Chapter06
