import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Singularities
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Laurent

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Complex Set Filter Metric Chapter02 Chapter03 Chapter04
open scoped Topology
variable {p : ℂ} {R r : ℝ} {c : ℤ → ℂ} {f g : ℂ → ℂ} {k : ℕ}

def coeff (f : ℂ → ℂ) (p : ℂ) (j : ℤ) :=
  limUnder (𝓝[>] (0 : ℝ)) (fun s => moment f p s j)

lemma smallCircle {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ sphere p r, P z := by
  obtain ⟨s,a,b⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds a)] with r hr e
  intro z hz
  exact b (mem_ball.mpr ((mem_sphere.mp hz).trans_lt e)) (sub_ne_zero.mp (away hr hz))

lemma discOfIso (d : Isolated f p) :
    ∃ R > 0, Holomorphic f (ball p R \ {p}) := by
  obtain ⟨s,a,b⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp d)
  exact ⟨s,a,fun z hz => b hz.1 hz.2⟩

lemma momentStable (h : 0 < R) (d : Holomorphic f (ball p R \ {p})) (l : 0 < r)
    (b : r < R) : coeff f p = moment f p r := by
  have D : Holomorphic f (Ann p 0 (↑R)) := by rwa [(p104_l03 (r := 0)).1]
  ext j
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds h)] with s hs e
  exact congrFun (p106_l75 le_rfl ⟨l,WithTop.coe_lt_coe.mpr b⟩
    ⟨hs,WithTop.coe_lt_coe.mpr e⟩ D) j

lemma coeffCircle (d : Isolated f p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), coeff f p = moment f p r := by
  obtain ⟨R,h,D⟩ := discOfIso d
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds h)] with r hr e
  exact momentStable h D hr e

lemma coefficientSeries (h : 0 < R) (d : Holomorphic f (ball p R \ {p})) :
    Laurent (coeff f p) p f (ball p R \ {p}) := by
  have D : Holomorphic f (Ann p 0 (↑R)) := by rwa [(p104_l03 (r := 0)).1]
  obtain ⟨⟨c,a,_⟩,e⟩ := theorem_4_4_2 le_rfl (WithTop.coe_lt_coe.mpr h) D
  rw [momentStable h d (half_pos h) (half_lt_self h),
    ← e c a _ ⟨half_pos h,WithTop.coe_lt_coe.mpr (half_lt_self h)⟩]
  rwa [(p104_l03 (r := 0)).1] at a

lemma uniqueSeries (h : 0 < R) (d : Holomorphic f (ball p R \ {p}))
    (l : Laurent c p f (ball p R \ {p})) : c = coeff f p := by
  have a := coefficientSeries h d
  rw [← (p104_l03 (r := 0)).1] at d l a
  exact (theorem_4_4_2 le_rfl (WithTop.coe_lt_coe.mpr h) d).1.unique l a

lemma coeffCongr (e : f =ᶠ[𝓝[≠] p] g) : coeff f p = coeff g p := by
  ext j
  unfold coeff limUnder
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [smallCircle e,self_mem_nhdsWithin] with r E hr
  unfold moment
  congr 1
  exact circleIntegral.integral_congr (le_of_lt (show 0 < r from hr))
    fun z hz => by rw [E z hz]

lemma shiftCoeff (d : Isolated f p) (k : ℕ) (j : ℤ) :
    coeff (clearPower f p k) p j = coeff f p (j-k) := by
  obtain ⟨r,a,b,h⟩ := ((coeffCircle (clearIso (k := k) d)).and
    ((coeffCircle d).and self_mem_nhdsWithin)).exists
  have l : 0 < r := h
  rw [a,b,moment,moment]
  congr 1
  apply circleIntegral.integral_congr l.le
  intro z hz
  simp only [clearPower,show j-(k:ℤ)+1 = j+1-k by omega,zpow_sub₀ (away l hz),
    zpow_natCast,div_div_eq_mul_div,mul_comm]

lemma regularCoeff (a : AnalyticAt ℂ g p) (j : ℕ) : coeff g p j = taylor g p j := by
  obtain ⟨R,h,b⟩ := Metric.mem_nhds_iff.mp a.eventually_analyticAt
  have d : Holomorphic g (ball p R) := fun z hz => (show AnalyticAt ℂ g z from b hz).differentiableAt
  rw [momentStable h (fun z hz => d z hz.1) (half_pos h) (half_lt_self h),
    (theorem_3_3_1 ((p027_l15 isOpen_ball).mp d)).2 _ (half_pos h) (half_lt_self h)]
  unfold moment; rw [← Nat.cast_add_one]; simp only [zpow_natCast]

lemma regularNegative (a : AnalyticAt ℂ g p) (j : ℕ) : coeff g p (-(j:ℤ)-1) = 0 := by
  obtain ⟨R,h,b⟩ := Metric.mem_nhds_iff.mp a.eventually_analyticAt
  have s : closedBall p (R/2) ⊆ ball p R := closedBall_subset_ball (half_lt_self h)
  have d : Holomorphic g (ball p R) := fun z hz => (show AnalyticAt ℂ g z from b hz).differentiableAt
  have D : DifferentiableOn ℂ (fun z => g z * (z-p)^j) (closedBall p (R/2)) :=
    fun z hz => ((d _ (s hz)).mul ((differentiableAt_fun_id.sub_const p).pow j)).differentiableWithinAt
  rw [momentStable h (fun z hz => d z hz.1) (half_pos h) (half_lt_self h)]
  simp only [moment,sub_add_cancel,zpow_neg,zpow_natCast,div_inv_eq_mul]
  rw [DiffContOnCl.circleIntegral_eq_zero (half_pos h).le
    ⟨D.mono ball_subset_closedBall,D.continuousOn.mono closure_ball_subset_closedBall⟩,mul_zero]

def definition_5_2_6 (c : ℤ → ℂ) (p z : ℂ) := ∑' n, negPart c p n z
abbrev PrincipalPart := definition_5_2_6

theorem p128_l19 (h : 0 < R) (l : Laurent c p f (ball p R \ {p})) :
    Removable (fun z => f z - PrincipalPart c p z) p := by
  let s := R/2
  have v := half_pos h
  have y : p+(s:ℂ) ∈ ball p R \ {p} := by
    have b := radiusWitness p v.le
    exact ⟨by rw [mem_ball,dist_eq_norm,b]; exact half_lt_self h,
      sub_ne_zero.mp (norm_pos_iff.mp (b.symm ▸ v))⟩
  have a := posBound (l.2 _ y) (isCompact_closedBall p (s/2)) (by
    intro z hz
    rw [radiusWitness p v.le,← dist_eq_norm]
    exact (mem_closedBall.mp hz).trans_lt (half_lt_self v))
  let G := series (posPart c p)
  have d : AnalyticAt ℂ G p := by
    obtain ⟨u,hu,b⟩ := a
    have D : DifferentiableOn ℂ G (ball p (s/2)) := by
      exact Complex.differentiableOn_tsum_of_summable_norm hu
        (fun n => by unfold Chapter04.posPart; fun_prop) isOpen_ball
        (fun n z hz => b n z (ball_subset_closedBall hz))
    exact D.analyticAt (ball_mem_nhds p (half_pos v))
  refine ⟨G,d,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds p h),
    self_mem_nhdsWithin] with z hz n
  have i : z ∈ ball p R \ {p} := ⟨hz,n⟩
  obtain ⟨a,b,u,v,e⟩ := l.2 z i
  obtain ⟨m,k⟩ := l.1 {z} (singleton_subset_iff.mpr i) isCompact_singleton
  have A := tendsto_nhds_unique u (m.uniform.tendsto_at (mem_singleton z))
  have B := tendsto_nhds_unique v (k.uniform.tendsto_at (mem_singleton z))
  rw [e,A,B]
  exact add_sub_cancel_right _ _
abbrev SubtractPrincipalPart := @p128_l19

theorem proposition_5_2_5_i (d : Isolated f p) :
    Removable f p ↔ ∀ j : ℤ, j < 0 → coeff f p j = 0 := by
  constructor
  · rintro ⟨g,a,e⟩ j h
    rw [coeffCongr e,show j = -↑(-j-1).toNat-1 by omega]
    exact regularNegative a _
  intro n
  obtain ⟨R,h,D⟩ := discOfIso d
  have b := p128_l19 h (coefficientSeries h D)
  have z (j : ℕ) := n (-(j:ℤ)-1) (by omega)
  simpa [PrincipalPart,definition_5_2_6,Chapter04.negPart,z] using b
abbrev RemovableLaurentCriterion := @proposition_5_2_5_i

lemma truncateIff (d : Isolated f p) (k : ℕ) :
    BoundedNear (clearPower f p k) p ↔ ∀ j : ℤ, j < -(k:ℤ) → coeff f p j = 0 := by
  rw [boundedExtension (clearIso d),proposition_5_2_5_i (clearIso d)]
  simp_rw [shiftCoeff d]
  exact ⟨fun h j l => by simpa using h (j+k) (by omega),fun h j l => h _ (by omega)⟩

theorem proposition_5_2_5_ii (d : Isolated f p) (h : 0 < k) :
    PoleOfOrder f p k ↔ (∀ j : ℤ, j < -(k:ℤ) → coeff f p j = 0) ∧
      coeff f p (-(k:ℤ)) ≠ 0 := by
  constructor
  · intro b
    have t := (truncateIff d k).mp b.2.1
    refine ⟨t,fun e => ?_⟩
    have a : k ≤ k-1 := b.2.2 ((truncateIff d (k-1)).mpr (by
      intro j l
      by_cases v : j = -(k:ℤ)
      · rwa [v]
      exact t _ (by omega)))
    omega
  rintro ⟨t,e⟩
  have m := (truncateIff d k).mpr t
  refine ⟨(corollary_5_2_3_ii d m).resolve_left (fun l =>
    e ((proposition_5_2_5_i d).mp l _ (by omega))),m,?_⟩
  intro n hn
  exact le_of_not_gt fun l => e ((truncateIff d n).mp hn _ (by omega))
abbrev LeadingNegativeMode := @proposition_5_2_5_ii

theorem proposition_5_2_5_iii (d : Isolated f p) :
    Essential f p ↔ {j : ℤ | j < 0 ∧ coeff f p j ≠ 0}.Infinite := by
  constructor
  · intro h b
    obtain ⟨a,l⟩ := b.bddBelow
    have v := (truncateIff d (-a).toNat).mpr (by
      intro j hj
      by_contra n
      have : a ≤ j := l (show j ∈ {j : ℤ | j < 0 ∧ coeff f p j ≠ 0} from ⟨by omega,n⟩)
      omega)
    exact h.2.2 ((corollary_5_2_3_ii d v).resolve_left h.2.1)
  intro n
  refine ⟨d,fun e => n (finite_empty.subset fun j hj =>
    (hj.2 ((proposition_5_2_5_i d).mp e _ hj.1)).elim),fun e => ?_⟩
  obtain ⟨k,u,b,_⟩ := corollary_5_2_3_i e
  exact n ((finite_Ico (-(k:ℤ)) 0).subset fun j hj =>
    ⟨le_of_not_gt fun l => hj.2 ((proposition_5_2_5_ii d u).mp b |>.1 _ l),hj.1⟩)
abbrev InfinitePrincipalSupport := @proposition_5_2_5_iii

theorem exercise_5_2_13 (h : 0 < R) (d : Holomorphic f (ball p R \ {p}))
    (l : Laurent c p f (ball p R \ {p})) :
    (Removable f p ↔ ∀ j : ℤ, j < 0 → c j = 0) ∧
    (∀ k : ℕ, 0 < k → (PoleOfOrder f p k ↔
      (∀ j : ℤ, j < -(k:ℤ) → c j = 0) ∧ c (-(k:ℤ)) ≠ 0)) ∧
    (Essential f p ↔ {j : ℤ | j < 0 ∧ c j ≠ 0}.Infinite) := by
  rw [uniqueSeries h d l]
  have a := puncture isOpen_ball (mem_ball_self h) d
  exact ⟨proposition_5_2_5_i a,fun _ => proposition_5_2_5_ii a,proposition_5_2_5_iii a⟩
abbrev ClassifyFromAnyExpansion := @exercise_5_2_13

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
