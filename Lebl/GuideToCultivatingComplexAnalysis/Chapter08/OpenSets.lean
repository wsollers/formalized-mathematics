import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Plane

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Complex Chapter02 Chapter05
open scoped Topology
variable {U : Set ℂ} {a b : ℕ → ℂ} {μ : ℂ → ℕ}

theorem p205_l29 {S : Set ℂ} (o : IsOpen U) (j : U.Nonempty) (s : sparse U S) :
    ∃ p ∈ U, p ∉ S ∧ ∃ M : ℝ, ∀ x ∈ S, ‖(x-p)⁻¹‖ ≤ M := by
  obtain ⟨z,hz⟩ := j
  obtain ⟨p,v,w⟩ := ((s z hz).and
    ((o.eventually_mem hz).filter_mono nhdsWithin_le_nhds)).exists
  have t : ∀ᶠ x in 𝓝 p, x ∉ S := by
    filter_upwards [eventually_nhdsWithin_iff.mp (s p w)] with x hx
    by_cases l : x = p
    · rwa [l]
    exact hx l
  obtain ⟨r,u,h⟩ := Metric.mem_nhds_iff.mp t
  refine ⟨p,w,v,r⁻¹,fun x hx => ?_⟩
  rw [norm_inv,← dist_eq_norm]
  have l : r ≤ dist x p := le_of_not_gt fun b => h (mem_ball.mpr b) hx
  simpa only [one_div] using one_div_le_one_div_of_le u l
abbrev BoundedInvertedDivisor := @p205_l29

def p205_l39 (U : Set ℂ) := {z ∈ U | infDist z Uᶜ < 1 / (‖z‖+1)}
abbrev Collar := p205_l39

theorem p205_l48 (o : IsOpen U) (u : U ≠ univ) {z : ℂ} (hz : z ∈ U) :
    infDist z Uᶜ = infDist z (frontier U) := by
  obtain ⟨w,hw,e⟩ := exists_mem_frontier_infDist_compl_eq_dist hz u
  have s : frontier U ⊆ Uᶜ := fun _ h v => h.2 (by rwa [o.interior_eq])
  exact le_antisymm (infDist_le_infDist_of_subset s ⟨w,hw⟩)
    ((infDist_le_dist_of_mem hw).trans e.ge)
abbrev DistanceToBoundary := @p205_l48

def locallyFiniteList (U : Set ℂ) (a : ℕ → ℂ) :=
  ∀ K ⊆ U, IsCompact K → {i | a i ∈ K}.Finite

lemma escapeCore (h : locallyFiniteList U a) {δ : ℝ} (p : 0 < δ) (R : ℝ) :
    ∀ᶠ i in atTop, ‖a i‖ ≤ R → infDist (a i) Uᶜ < δ := by
  let K := closedBall (0:ℂ) R ∩ {z | δ ≤ infDist z Uᶜ}
  have k : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt Uᶜ))
  have s : K ⊆ U := by
    intro z hz
    by_contra l
    have v := infDist_le_dist_of_mem (x := z) (show z ∈ Uᶜ from l)
    exact p.not_ge ((hz.2.trans v).trans (dist_self _).le)
  filter_upwards [eventuallyOutside (h K s k)] with i hi
  intro q
  exact lt_of_not_ge fun j => hi ⟨by simpa [mem_closedBall] using q,j⟩

theorem p206_l04 (o : IsOpen U) (u : Uᶜ.Nonempty) (a : ℕ → ℂ) :
    ∃ b : ℕ → ℂ, ∀ i, b i ∉ U ∧ infDist (a i) Uᶜ = ‖a i-b i‖ := by
  choose b v e using fun i => o.isClosed_compl.exists_infDist_eq_dist u (a i)
  exact ⟨b,fun i => ⟨v i,by rw [e i,dist_eq_norm]⟩⟩
abbrev NearestExteriorPoints := @p206_l04

theorem p206_l09 (h : locallyFiniteList U a)
    (v : ∀ i, b i ∉ U ∧ infDist (a i) Uᶜ = ‖a i-b i‖) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, a i ∈ Collar U → ‖a i - b i‖ < ε := by
  filter_upwards [escapeCore h p (1 / ε)] with i hi
  intro t
  rw [← (v i).2]
  rcases le_or_gt ‖a i‖ (1/ε) with l|l
  · exact hi l
  apply lt_trans t.2
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [(div_lt_iff₀ p).mp l]
abbrev BoundaryDistancesVanish := @p206_l09

theorem p206_l98 (h : locallyFiniteList U a) {R : ℝ} (p : 0 < R) :
    ∀ᶠ i in atTop, a i ∈ U → a i ∉ Collar U → R < ‖a i‖ := by
  filter_upwards [escapeCore h (show 0 < 1/(R+1) by positivity) R] with i hi
  intro j k
  exact lt_of_not_ge fun q => k ⟨j,(hi q).trans_le
    (one_div_le_one_div_of_le (by positivity) (by linarith))⟩
abbrev InteriorListEscapes := @p206_l98

open Classical in
def openFactor (U : Set ℂ) (a b : ℕ → ℂ) (i : ℕ) (z : ℂ) : ℂ :=
  if a i ∈ U then
    if a i ∈ Collar U then Elementary (i+1) ((a i-b i)/(z-b i))
    else if a i = 0 then z else Elementary (i+1) (z/a i)
  else 1

lemma openFactorHolo (v : ∀ i, b i ∉ U ∧ infDist (a i) Uᶜ = ‖a i-b i‖) (i) :
    Holomorphic (openFactor U a b i) U := by
  classical
  intro z hz
  have j := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (v i).1)
  unfold openFactor
  split_ifs
  · exact (elementaryDiff _ _).comp z ((differentiableAt_const _).div
      (differentiableAt_fun_id.sub_const _) j)
  · exact differentiableAt_fun_id
  · exact (elementaryDiff _ _).comp z (differentiableAt_fun_id.div_const _)
  exact differentiableAt_const _

lemma openFactorZeros (o : IsOpen U)
    (v : ∀ i, b i ∉ U ∧ infDist (a i) Uᶜ = ‖a i-b i‖) {z} (hz : z ∈ U) (i) :
    (openFactor U a b i z = 0 ↔ a i = z) ∧ (a i = z → SimpleZero (openFactor U a b i) z) := by
  classical
  have j := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (v i).1)
  have d := analytic o (openFactorHolo (a := a) v i) z hz
  constructor
  · unfold openFactor
    split_ifs with ha c e
    · rw [elementaryZeroIff,div_eq_one_iff_eq j,sub_left_inj]
    · rw [e,eq_comm]
    · rw [elementaryZeroIff,div_eq_one_iff_eq e,eq_comm]
    simp [ne_of_mem_of_not_mem hz ha |>.symm]
  intro e
  have ha : a i ∈ U := e.symm ▸ hz
  by_cases c : a i ∈ Collar U
  · refine ⟨one_pos,d,d.analyticOrderAt_eq_natCast.mpr ?_⟩
    refine ⟨fun w => weight (i+1) ((a i-b i)/(w-b i))/(w-b i),
      by unfold weight correction; fun_prop (disch := assumption),
      div_ne_zero (exp_ne_zero _) j,?_⟩
    filter_upwards [isOpen_ne.mem_nhds (ne_of_mem_of_not_mem hz (v i).1)] with w hw
    simp only [openFactor,ha,c,if_true,Elementary,definition_8_2_1,pow_one,smul_eq_mul,weight]
    rw [e]
    have m := sub_ne_zero.mpr hw
    field_simp; ring
  by_cases t : a i = 0
  · refine ⟨one_pos,d,?_⟩
    have w : z = 0 := e.symm.trans t
    unfold openFactor
    simp only [ha,c,if_true,if_false]
    simpa only [t,if_true,w,Nat.cast_one] using!
      (analyticOrderAt_id (𝕜 := ℂ))
  unfold openFactor
  simp only [ha,c,t,if_true,if_false]
  rw [← e]
  exact (p200_l12 (i+1) t).1

theorem p206_l37 (o : IsOpen U) (h : locallyFiniteList U a)
    (v : ∀ i, b i ∉ U ∧ infDist (a i) Uᶜ = ‖a i-b i‖)
    {K} (s : K ⊆ U) (k : IsCompact K) :
    ∀ᶠ i in atTop, ∀ z ∈ K, a i ∈ Collar U → ‖(a i-b i)/(z-b i)‖ < 1/2 := by
  obtain ⟨r,p,t⟩ := k.exists_cthickening_subset_open o s
  filter_upwards [p206_l09 h v (half_pos p)] with i hi
  intro z hz c
  have q : r < ‖z-b i‖ := by
    by_contra! l
    apply (v i).1
    apply t
    rw [k.cthickening_eq_biUnion_closedBall p.le]
    exact mem_iUnion₂.mpr ⟨z,hz,by simpa [mem_closedBall,dist_comm,← dist_eq_norm] using l⟩
  rw [norm_div,div_lt_iff₀ (p.trans q)]
  linarith [hi c]
abbrev CollarRatioControl := @p206_l37

theorem p206_l96 (o : IsOpen U) (h : locallyFiniteList U a)
    (v : ∀ i, b i ∉ U ∧ infDist (a i) Uᶜ = ‖a i-b i‖) :
    normalProduct (openFactor U a b) U := by
  classical
  apply normalMajorant o (openFactorHolo v)
  intro K s k
  obtain ⟨r,p,t⟩ := k.isBounded.subset_ball_lt 0 0
  refine ⟨_,(summable_nat_add_iff 1).mpr halfSeries,?_⟩
  filter_upwards [p206_l37 o h v s k,p206_l98 h (R := 2*r) (by positivity)] with i B C
  intro z hz
  have A (w : ℂ) (hw : ‖w‖ < 1/2) :
      ‖Elementary (i+1) w - 1‖ ≤ (1/2 : ℝ)^(i+1+1) := by
    rw [norm_sub_rev]
    exact (lemma_8_2_3 _ (by linarith : ‖w‖ ≤ 1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw.le _)
  by_cases u : a i ∈ U
  · by_cases c : a i ∈ Collar U
    · simpa only [openFactor,u,c,if_true] using A _ (B z hz c)
    have l := C u c
    have w : 0 < ‖a i‖ := by linarith
    simp only [openFactor,u,c,if_true,if_false,norm_pos_iff.mp w]
    apply A
    rw [norm_div,div_lt_iff₀ w]
    have : ‖z‖ < r := by simpa using mem_ball.mp (t hz)
    linarith
  simp [openFactor,u]
abbrev OpenCanonicalConvergence := @p206_l96

theorem theorem_8_2_7 (o : IsOpen U) (j : divisorData U μ) :
    ∃ f, realizes U μ f := by
  by_cases u : U = univ
  · subst U
    obtain ⟨a,_,_,_,q⟩ := p201_l03 j
    exact ⟨_,q⟩
  obtain ⟨p,hp⟩ := nonempty_compl.mpr u
  obtain ⟨a,_,e,t⟩ := enumCopies j p
  have h : locallyFiniteList U a := fun K s k => (t K s k).subset fun i hi =>
    ⟨hi,ne_of_mem_of_not_mem (s hi) hp⟩
  obtain ⟨b,v⟩ := p206_l04 o ⟨p,hp⟩ a
  have d := openFactorHolo v
  have H := p206_l96 o h v
  refine ⟨_,(corollary_8_1_9 o d H).1,fun z hz => ?_⟩
  obtain ⟨l,w⟩ := e z hz (ne_of_mem_of_not_mem hz hp)
  rw [← w]
  exact countProduct o d H hz l (fun i => (openFactorZeros o v hz i).1)
    fun i => (openFactorZeros o v hz i).2
abbrev WeierstrassOpenProduct := @theorem_8_2_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
