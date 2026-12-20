import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Deformation
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Metric Set InnerProductSpace Chapter01 Filter
open scoped ENNReal NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {z c : E}

-- At the supremum every strictly smaller displacement is allowed. There
-- is no assertion about the rim itself, or about finiteness of the radius.
lemma directional_fit {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal s ≤ p092_l42 U c z ↔ MapsTo (line z c) (ball 0 s) U := by
  constructor
  · intro le w hw
    have t := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr
      (mem_ball_zero_iff.mp hw)).trans_le le
    obtain ⟨r,hr⟩ := lt_iSup_iff.mp t
    obtain ⟨h,l⟩ := lt_iSup_iff.mp hr
    rw [← ENNReal.ofReal_coe_nnreal] at l
    exact h (mem_ball_zero_iff.mpr
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp l))
  · intro h
    let r : ℝ≥0 := ⟨s,hs⟩
    change ENNReal.ofReal (r : ℝ) ≤ _
    rw [ENNReal.ofReal_coe_nnreal]
    exact le_iSup_of_le r (le_iSup_of_le h le_rfl)

private lemma radius_bounds [FiniteDimensional ℂ E] (o : IsOpen U) (p : U ≠ univ) (hz : z ∈ U) :
    let ρ := infDist z (frontier U)
    0 < ρ ∧ (∀ v : {c : E // ‖c‖ = 1}, ENNReal.ofReal ρ ≤ p092_l42 U v.val z) ∧
      ∃ v : {c : E // ‖c‖ = 1}, p092_l42 U v.val z ≤ ENNReal.ofReal ρ := by
  dsimp only
  obtain ⟨y,hy,m⟩ := exists_mem_frontier_infDist_compl_eq_dist hz p
  have out : y ∉ U := fun h => hy.2 (by rw [o.interior_eq]; exact h)
  have eq : infDist z (frontier U) = infDist z Uᶜ := by
    apply le_antisymm
    · rw [m]; exact infDist_le_dist_of_mem hy
    · exact infDist_le_infDist_of_subset
        (fun _ ha hb => ha.2 (by rw [o.interior_eq]; exact hb)) ⟨y,hy⟩
  rw [eq]
  let ρ := infDist z Uᶜ
  have pos : 0 < ρ := (o.isClosed_compl.notMem_iff_infDist_pos
    (nonempty_compl.mpr p)).mp (notMem_compl_iff.mpr hz)
  have lo (v : {c : E // ‖c‖ = 1}) : ENNReal.ofReal ρ ≤ p092_l42 U v.val z := by
    apply (directional_fit pos.le).mpr
    intro w hw
    apply ball_infDist_compl_subset
    rw [mem_ball,dist_eq_norm,line,add_sub_cancel_left,norm_smul,v.property,mul_one]
    exact mem_ball_zero_iff.mp hw
  let v := (ρ : ℂ)⁻¹ • (y-z)
  have len : ‖v‖ = 1 := by
    rw [show v = (ρ : ℂ)⁻¹ • (y-z) by rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg pos.le,← dist_eq_norm,dist_comm,← m]
    exact inv_mul_cancel₀ pos.ne'
  have hit : line z v ρ = y := by
    have ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    rw [line,show v = (ρ : ℂ)⁻¹ • (y-z) by rfl,smul_inv_smul₀ ne]
    abel
  have hi : p092_l42 U v z ≤ ENNReal.ofReal ρ := by
    refine iSup_le fun r => iSup_le fun sub => ?_
    rw [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_le_ofReal_iff pos.le]
    by_contra! l
    apply out
    rw [← hit]
    exact sub (mem_ball_zero_iff.mpr (by simpa [abs_of_pos pos] using l))
  exact ⟨pos,lo,⟨v,len⟩,hi⟩

private lemma radius_extrema {ι : Type*} {r : ℝ} (f : ι → ℝ≥0∞) (pos : 0 < r)
    (lo : ∀ i, ENNReal.ofReal r ≤ f i) (v : ι) (hi : f v ≤ ENNReal.ofReal r) :
    ENNReal.ofReal r = (⨅ i, f i) ∧
      (↑(-Real.log r) : EReal) = ⨆ i, -ENNReal.log (f i) := by
  refine ⟨le_antisymm (le_iInf lo) ((iInf_le _ v).trans hi),?_⟩
  rw [EReal.coe_neg,← ENNReal.log_ofReal_of_pos pos]
  exact le_antisymm (le_iSup_of_le v (EReal.neg_le_neg_iff.mpr (ENNReal.log_le_log hi)))
    (iSup_le fun w => EReal.neg_le_neg_iff.mpr (ENNReal.log_le_log (lo w)))

theorem p092_l49 [FiniteDimensional ℂ E] (o : IsOpen U) (p : U ≠ univ) (hz : z ∈ U) :
    ENNReal.ofReal (infDist z (frontier U)) =
      (⨅ c : {c : E // ‖c‖ = 1}, p092_l42 U c.val z) ∧
    (↑(-Real.log (infDist z (frontier U))) : EReal) =
      ⨆ c : {c : E // ‖c‖ = 1}, -ENNReal.log (p092_l42 U c.val z) := by
  obtain ⟨pos,lo,v,hi⟩ := radius_bounds o p hz
  exact radius_extrema (fun w : {c : E // ‖c‖ = 1} => p092_l42 U w.val z) pos lo v hi
abbrev DirectionalDistanceEnvelope := @p092_l49

theorem p093_l15 (U : Set E) (z c : E) (w : ℂ) :
    -ENNReal.log (p092_l42 U c z) ≤ (w.re : EReal) ↔
      ∀ t ∈ Chapter00.UnitDisc, z + (t * Complex.exp (-w)) • c ∈ U := by
  have pos := Real.exp_pos (-w.re)
  have eq : ‖Complex.exp (-w)‖ = Real.exp (-w.re) := by rw [Complex.norm_exp,Complex.neg_re]
  rw [EReal.neg_le,← EReal.coe_neg,← Real.log_exp (-w.re),← ENNReal.log_ofReal_of_pos pos,
    ENNReal.log_le_log_iff,directional_fit pos.le]
  constructor
  · intro m t ht
    apply m
    rw [mem_ball,dist_zero_right,norm_mul,eq]
    exact mul_lt_of_lt_one_left pos (mem_ball_zero_iff.mp ht)
  · intro m t ht
    have a : t / Complex.exp (-w) ∈ Chapter00.UnitDisc := by
      rw [Chapter00.UnitDisc,mem_ball,dist_zero_right,norm_div,eq,div_lt_one pos]
      exact mem_ball_zero_iff.mp ht
    simpa only [div_mul_cancel₀ _ (Complex.exp_ne_zero _)] using! m _ a
abbrev ExponentialTranslationTest := @p093_l15

-- A strict upper bound admits a slightly larger *closed* parameter
-- disc. This is also valid when the original radius is infinite.
private lemma directional_usc (o : IsOpen U) (c : E) :
    UpperSemicontinuousOn (fun z => -ENNReal.log (p092_l42 U c z)) U := by
  intro x _ b hb
  obtain ⟨d,hd,db⟩ := EReal.exists_between_coe_real hb
  obtain ⟨a,ha,ad⟩ := EReal.exists_between_coe_real hd
  have pos := Real.exp_pos (-a)
  have fit : MapsTo (line x c) (ball 0 (Real.exp (-a))) U := by
    apply (directional_fit pos.le).mp
    rw [← ENNReal.log_le_log_iff,ENNReal.log_ofReal_of_pos pos,Real.log_exp,EReal.coe_neg]
    exact EReal.neg_le.mp ha.le
  have lt : Real.exp (-d) < Real.exp (-a) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (EReal.coe_lt_coe_iff.mp ad))
  have near : ∀ᶠ z in 𝓝 x, ∀ t ∈ closedBall (0:ℂ) (Real.exp (-d)), line z c t ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    have k : Continuous (fun q : E × ℂ => line q.1 c q.2) := by unfold line; fun_prop
    exact k.continuousAt.preimage_mem_nhds (o.mem_nhds (fit (closedBall_subset_ball lt ht)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds near] with z hz
  apply lt_of_le_of_lt _ db
  rw [EReal.neg_le,← EReal.coe_neg,← Real.log_exp (-d),← ENNReal.log_ofReal_of_pos
    (Real.exp_pos _),ENNReal.log_le_log_iff,directional_fit (Real.exp_pos _).le]
  exact fun t ht => hz t (ball_subset_closedBall ht)

theorem p093_l49 {n : ℕ} {V : Set (Space n)} (o : IsOpen V) (d : discProperty V)
    (c : Space n) : p084_l03 V (fun z => -ENNReal.log (p092_l42 V c z)) := by
  have nt (z) (hz : z ∈ V) : -ENNReal.log (p092_l42 V c z) ≠ ⊤ := by
    obtain ⟨s,hs,k⟩ := Metric.mem_nhds_iff.mp ((line_diff z c).continuous.continuousAt
      (x := 0) |>.preimage_mem_nhds (o.mem_nhds (by simpa [line] using hz)))
    have bound := ENNReal.log_le_log ((directional_fit hs.le).mpr
      (show MapsTo (line z c) (ball 0 s) V from fun _ ht => k ht))
    rw [ENNReal.log_ofReal_of_pos hs] at bound
    exact ((EReal.neg_le_neg_iff.mpr bound).trans_lt (by rw [← EReal.coe_neg]; exact EReal.coe_lt_top _)).ne
  have usc := directional_usc o c
  refine ⟨nt,usc,fun a b => p082_l21 (fun _ hz => nt _ hz)
    (usc.comp (line_diff a b).continuous.continuousOn (fun _ hz => hz)) ?_⟩
  intro y r hr sub W w inc g hg edge z hz
  obtain ⟨δ,hd,fit⟩ := (isCompact_closedBall y r).exists_thickening_subset_open w inc
  rw [thickening_closedBall hd hr.le] at fit
  obtain ⟨F,hF,e⟩ := (hg.mono fit).exists_analyticOnNhd_ball_re_eq
  have ext : closedBall y r ⊆ ball y (δ+r) := closedBall_subset_ball (lt_add_of_pos_left _ hd)
  let A (u : ℂ) := y + (r : ℂ)*u
  have distA (u) : dist (A u) y = r * ‖u‖ := by
    simp [A,dist_eq_norm,norm_mul,abs_of_pos hr]
  have closed : MapsTo A (closure Chapter00.UnitDisc) (closedBall y r) := by
    intro u hu
    rw [mem_closedBall,distA]
    exact mul_le_of_le_one_right hr.le (by
      simpa using (show u ∈ closedBall 0 1 from closure_ball_subset_closedBall hu))
  rw [← e (ext (ball_subset_closedBall hz))]
  apply (p093_l15 V (line a b z) c (F z)).mpr
  intro t ht
  let P (s : ℝ) (u : ℂ) :=
    line a b (A u) + ((s:ℂ)*t*Complex.exp (-F (A u))) • c
  have da : Differentiable ℂ A := by unfold A; fun_prop
  have reg (u) (hu : u ∈ closure Chapter00.UnitDisc) : DifferentiableAt ℂ (F ∘ A) u :=
    (hF _ (ext (closed hu))).differentiableAt.comp u (da u)
  have cont (s) (u) (hu : u ∈ closure Chapter00.UnitDisc) :
      ContinuousAt (Function.uncurry P) (s,u) := by
    have k : ContinuousAt (fun q : ℝ × ℂ => F (A q.2)) (s,u) :=
      (reg u hu).continuousAt.comp (x := (s,u)) (f := Prod.snd) (g := F ∘ A) continuousAt_snd
    have ca := da.continuous
    unfold Function.uncurry P line
    exact (continuousAt_const.add ((ca.comp continuous_snd).continuousAt.smul continuousAt_const)).add
      ((((Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul_const t).mul k.neg.cexp).smul continuousAt_const)
  have hol (s) : DifferentiableOn ℂ (P s) Chapter00.UnitDisc := by
    intro u hu
    have k : DifferentiableAt ℂ (fun w => F (A w)) u := reg u (subset_closure hu)
    apply DifferentiableAt.differentiableWithinAt
    unfold P line
    exact (differentiableAt_const _ |>.add ((da u).smul_const b)).add ((k.neg.cexp.const_mul _).smul_const c)
  have init : MapsTo (P 0) (closure Chapter00.UnitDisc) V := by
    intro u hu
    simpa [P] using (show line a b (A u) ∈ V from sub (closed hu))
  have rim (s) (hs : s ∈ Icc (0:ℝ) 1) : MapsTo (P s) (frontier Chapter00.UnitDisc) V := by
    intro u hu
    have bnd : A u ∈ sphere y r := by
      rw [mem_sphere,distA,show ‖u‖ = 1 by rwa [Chapter00.p009_l21.2] at hu,mul_one]
    have major : -ENNReal.log (p092_l42 V c (line a b (A u))) ≤ ((F (A u)).re : EReal) := by
      rw [show (F (A u)).re = g (A u) from e (ext (sphere_subset_closedBall bnd))]
      exact edge _ bnd
    apply (p093_l15 V (line a b (A u)) c (F (A u))).mp major ((s:ℂ)*t)
    rw [Chapter00.UnitDisc,mem_ball,dist_zero_right,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_zero_iff.mp ht)
  let u := (z-y)/(r:ℂ)
  have az : A u = z := by
    dsimp only [A,u]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
    abel
  have hu : u ∈ Chapter00.UnitDisc := mem_ball_zero_iff.mpr (by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr,← dist_eq_norm]
    exact hz)
  simpa [P,az] using p093_l27 o d P cont hol init rim 1 (right_mem_Icc.mpr zero_le_one)
    (subset_closure hu)
abbrev DirectionalLogPlurisubharmonic := @p093_l49

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
