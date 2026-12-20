import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Singularities
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Laurent
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Metric Filter Complex Function
open scoped Topology Real Classical
variable {a : ℂ} {r : ℝ} {f : ℂ → ℂ} {c : ℤ → ℂ}

def SeriesOn (f : ℂ → ℂ) (a : ℂ) (r : ℝ) (c : ℤ → ℂ) :=
  ∀ K ⊆ ball a r \ {a}, IsCompact K → HasSumUniformlyOn (fun k z => c k * (z-a)^k) f K

private lemma expand (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a})) :
    ∃ c, SeriesOn f a r c := by
  let B (_ : Fin 1) := ball (0:ℂ) r
  let E (z : ℂ) : Chapter01.Space 1 := fun _ => z
  let V := {z | z - E a ∈ Chapter01.Laurent.region B Finset.univ}
  have b : Chapter01.Laurent.shape B := fun _ => .inr ⟨r,hr,rfl⟩
  have o : IsOpen V := (Chapter01.Laurent.region_open b _).preimage (by fun_prop)
  have v (z : Chapter01.Space 1) : z ∈ V ↔ z 0 ∈ ball a r \ {a} := by
    simp [V,E,B,Chapter01.Laurent.region,Fin.forall_fin_one,mem_ball_iff_norm,dist_eq_norm,sub_ne_zero]
  have h : Chapter01.definition_1_1_2 V (fun z => f (z 0)) :=
    Chapter01.of_joint o (d.comp (by fun_prop) (fun x hx => (v x).mp hx))
  obtain ⟨C,_,q⟩ := Chapter01.exercise_1_2_4 (E a) B Finset.univ b _ h
  let e : ℤ ≃ (Fin 1 → ℤ) := ⟨fun k _ => k,fun w => w 0,fun _ => rfl,
    fun w => funext fun i => congrArg w (Subsingleton.elim 0 i)⟩
  refine ⟨C ∘ e,fun K s t => ?_⟩
  have L := q _ (show E '' K ⊆ V from image_subset_iff.mpr fun z hz =>
    (v _).mpr (s hz)) (t.image (by unfold E; fun_prop))
  have P : HasSumUniformlyOn (fun α z => C α * Chapter01.p019_l03 (E z - E a) α) f K := by
    rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
    exact (L.tendstoUniformlyOn.comp E).mono (subset_preimage_image E K)
  unfold HasSumUniformlyOn at P ⊢
  simpa [comp_def,e,E,Chapter01.p019_l03,Fin.prod_univ_one] using e.hasSum_iff.mpr P

theorem proposition_B_23 (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a})) :
    ∃ c, SeriesOn f a r c ∧ ∀ K ⊆ ball a r \ {a}, IsCompact K →
      ∃ M : ℤ → ℝ, Summable M ∧ ∀ k, ∀ z ∈ K, ‖c k * (z-a)^k‖ ≤ M k := by
  obtain ⟨c,h⟩ := expand hr d
  refine ⟨c,h,fun K s t => ?_⟩
  rcases K.eq_empty_or_nonempty with e|b
  · exact ⟨0,summable_zero,by simp [e]⟩
  have l := h K s t
  have cont : ContinuousOn (fun z : ℂ => ‖z-a‖) K := by fun_prop
  obtain ⟨x,hx,p⟩ := t.exists_isMinOn b cont
  obtain ⟨y,hy,q⟩ := t.exists_isMaxOn b cont
  refine ⟨_,((l.hasSum hx).summable.norm.add (l.hasSum hy).summable.norm),fun k z hz => ?_⟩
  simp only [Pi.add_apply,norm_mul,norm_zpow]
  rcases le_total 0 k with m|m
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ m (norm_nonneg _) (q hz)) (norm_nonneg _))
  have a' := zpow_le_zpow_left₀ (neg_nonneg.mpr m) (norm_nonneg _) (p hz)
  have pos : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (s hx).2)
  have v := one_div_le_one_div_of_le (show 0 < ‖x-a‖ ^ (-k) by positivity) a'
  simp only [one_div,zpow_neg,inv_inv] at v
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left v (norm_nonneg _)) (by positivity)
abbrev AbsolutelyNormalLaurentExpansion := @proposition_B_23

lemma Contour.integral_limit {ι : Type*} {l : Filter ι} (A : Contour) {F : ι → ℂ → ℂ}
    (c : ContinuousOn f A.K) (d : ∀ i, ContinuousOn (F i) A.K)
    (h : TendstoUniformlyOn F f l A.K) : Tendsto (fun i => A.J (F i)) l (𝓝 (A.J f)) := by
  obtain ⟨L,p,b⟩ := A.estimate
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2/L) (by positivity)] with i hi
  rw [dist_comm,dist_eq_norm_sub,← A.sub c (d i)]
  exact (b _ _ (by positivity : 0 ≤ ε/2/L) (fun w hw => by
    simpa [dist_eq_norm_sub] using (hi w hw).le)).trans_lt
      (by rw [mul_div_cancel₀ _ p.ne']; exact half_lt_self hε)

theorem proposition_B_23_contour (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a}))
    (s : SeriesOn f a r c) (A : Contour) (b : A.K ⊆ ball a r \ {a}) (n : A.index a = 1)
    (k : ℤ) : c k = period⁻¹ * A.J (fun w => f w / (w-a)^(k+1)) := by
  let R := ringPath a (half_pos hr)
  have sub : R.K ⊆ ball a r \ {a} := by
    change (ringPath _ _).K ⊆ _
    rw [ring_trace]; exact circle_subset (half_pos hr) (half_lt_self hr)
  have dz (j : ℤ) : DifferentiableOn ℂ (fun z => (z-a)^j) (ball a r \ {a}) :=
    (differentiableOn_id.sub_const a).zpow (.inl fun _ hz => sub_ne_zero.mpr hz.2)
  let G (z : ℂ) := f z / (z-a)^(k+1)
  have g : DifferentiableOn ℂ G (ball a r \ {a}) := d.div (dz _) fun _ hz =>
    zpow_ne_zero _ (sub_ne_zero.mpr hz.2)
  rw [puncture_integral A b g (half_pos hr) (half_lt_self hr),n,one_mul,← ring_integral a (half_pos hr)]
  let term (j : ℤ) (w : ℂ) := c j * (w-a)^(j-(k+1))
  let H (S : Finset ℤ) (w : ℂ) := ∑ j ∈ S, term j w
  have cont (j) : ContinuousOn (term j) R.K :=
    continuousOn_const.mul ((dz _).continuousOn.mono sub)
  have lim : TendstoUniformlyOn H G atTop R.K := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε p => ?_
    have m : 0 < (r/2)^(k+1) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (s _ sub R.compact).tendstoUniformlyOn
      (ε * (r/2)^(k+1)) (mul_pos p m)] with S h
    intro w hw
    have v : ‖w-a‖ = r/2 := by
      rw [← dist_eq_norm_sub]; exact mem_sphere.mp (ring_trace a (half_pos hr) ▸ hw)
    have e : H S w = (∑ j ∈ S, c j * (w-a)^j) / (w-a)^(k+1) := by
      simp only [H,term,zpow_sub₀ (sub_ne_zero.mpr (sub hw).2),mul_div_assoc,Finset.sum_div]
    unfold G
    rw [dist_eq_norm_sub,e,← sub_div,norm_div,norm_zpow,v,div_lt_iff₀ m]
    simpa only [dist_eq_norm_sub] using h w hw
  have l := R.integral_limit (g.continuousOn.mono sub)
    (fun S => continuousOn_finsetSum S fun j _ => cont j) lim
  have t : ∀ᶠ S in (atTop : Filter (Finset ℤ)), R.J (H S) = c k * period := by
    filter_upwards [eventually_ge_atTop ({k} : Finset ℤ)] with S h
    unfold H
    rw [R.sum S term (fun j _ => cont j),
      Finset.sum_eq_single_of_mem k (h (by simp))]
    · simp only [term,show k-(k+1) = -1 by ring,zpow_neg_one]
      unfold R
      rw [Contour.scale,ring_integral,
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self (half_pos hr))]
    intro j _ ne
    unfold term R
    rw [Contour.scale,ring_integral,circleIntegral.integral_sub_zpow_of_ne
      (show j-(k+1) ≠ -1 by omega),mul_zero]
  have q : R.J G = c k * period := tendsto_nhds_unique l (tendsto_const_nhds.congr' (t.mono fun _ h => h.symm))
  change c k = period⁻¹ * R.J G
  rw [q,mul_comm (c k),inv_mul_cancel_left₀ period_ne]
abbrev LaurentIntegralOnIndexOneContour := @proposition_B_23_contour

private lemma first_limit (hr : 0 < r) (s : SeriesOn f a r c) (k : ℕ)
    (e : ∀ j < -(k:ℤ), c j = 0) :
    Tendsto (fun z => (z-a)^k * f z) (𝓝[≠] a) (𝓝 (c (-(k:ℤ)))) := by
  let b := a + (↑(r/2) : ℂ)
  have hb : b ∈ ball a r \ {a} := by
    have p := half_pos hr
    simp [b,mem_ball_iff_norm,abs_of_pos p,abs_of_pos hr,hr.ne',p.ne',half_lt_self hr]
  have sum (z) (hz : z ∈ ball a r \ {a}) :
      HasSum (fun j => c j * (z-a)^(j+(k:ℤ))) ((z-a)^k * f z) := by
    apply ((s {z} (singleton_subset_iff.mpr hz) isCompact_singleton).hasSum
      (mem_singleton z)).mul_left ((z-a)^k) |>.congr_fun
    intro j
    rw [zpow_add₀ (sub_ne_zero.mpr hz.2),zpow_natCast]; ring
  let H (z : ℂ) (j : ℤ) := c j * (z-a)^(j+(k:ℤ))
  let L (j : ℤ) := if j = -(k:ℤ) then c j else 0
  have t : Tendsto (fun z => ∑' j, H z j) (𝓝[≠] a) (𝓝 (∑' j, L j)) := by
    refine tendsto_tsum_of_dominated_convergence (sum b hb).summable.norm ?_ ?_
    · intro j
      rcases lt_trichotomy j (-(k:ℤ)) with l|l|l
      · simp [L,H,e j l,l.ne,tendsto_const_nhds]
      · simp [H,L,l,tendsto_const_nhds]
      have u : ContinuousAt (H · j) a := continuousAt_const.mul
        ((NormedField.continuousAt_zpow.mpr (.inr (by omega : 0 ≤ j+(k:ℤ)))).comp (x := a)
          (continuousAt_id.sub continuousAt_const))
      simpa [H,L,l.ne',zero_zpow _ (by omega : j+(k:ℤ) ≠ 0)] using
        (u.continuousWithinAt (s := {a}ᶜ)).tendsto
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hr))] with z hz
    intro j
    by_cases l : j < -(k:ℤ)
    · simp [H,e j l]
    simp only [H,norm_mul,norm_zpow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply zpow_le_zpow_left₀ (by omega) (norm_nonneg _)
    simpa [b,abs_of_pos (half_pos hr),abs_of_pos hr] using (mem_ball_iff_norm.mp hz).le
  have u : ∑' j, L j = c (-(k:ℤ)) := by
    rw [tsum_eq_single (-(k:ℤ)) (fun j h => by simp [L,h])]; simp [L]
  rw [u] at t
  apply t.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr),self_mem_nhdsWithin]
    with z hz ne using (sum z ⟨hz,ne⟩).tsum_eq

theorem proposition_B_23_i (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a}))
    (s : SeriesOn f a r c) (e : ∀ j < 0, c j = 0) : Removable (ball a r) f a :=
  extend_limit ⟨isOpen_ball,mem_ball_self hr,d⟩ (v := c 0)
    (by simpa using first_limit hr s 0 (by simpa using e))
abbrev ZeroPrincipalPart := @proposition_B_23_i

theorem proposition_B_23_ii (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a}))
    (s : SeriesOn f a r c) {k : ℕ} (p : 0 < k) (e : ∀ j < -(k:ℤ), c j = 0)
    (n : c (-(k:ℤ)) ≠ 0) : Pole f a ∧ PoleOrder f a k := by
  obtain ⟨g,h,t⟩ := extend_limit
    (show Isolated (ball a r) (fun z => (z-a)^k * f z) a from
      ⟨isOpen_ball,mem_ball_self hr,((differentiableOn_id.sub_const a).pow k).mul d⟩)
    (first_limit hr s k e)
  have q : ∀ᶠ z in 𝓝[≠] a, (z-a)^k * f z = g z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr),self_mem_nhdsWithin]
      with w hw v using (t ⟨hw,v⟩).symm
  have b := h.analyticOnNhd isOpen_ball a (mem_ball_self hr)
  have m : g a ≠ 0 := by
    rw [tendsto_nhds_unique (b.continuousAt.continuousWithinAt.tendsto)
      ((first_limit hr s k e).congr' q)]
    exact n
  refine ⟨?_,p,g,b,m,q⟩
  have l : Tendsto (fun z => (z-a)^k / g z) (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have u : ContinuousAt (fun z => (z-a)^k / g z) a :=
        ((continuousAt_id.sub continuousAt_const).pow _).div b.continuousAt m
      simpa [zero_pow p.ne'] using (u.continuousWithinAt (s := {a}ᶜ)).tendsto
    filter_upwards [self_mem_nhdsWithin,(b.continuousAt.eventually_ne m).filter_mono
      nhdsWithin_le_nhds] with z hz t using div_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hz)) t
  apply (tendsto_inv₀_nhdsNE_zero.comp l).congr'
  filter_upwards [q,self_mem_nhdsWithin] with z hz t
  rw [comp_apply,inv_div,← hz,mul_div_cancel_left₀ _ (pow_ne_zero k (sub_ne_zero.mpr t))]
abbrev LeadingNegativePower := @proposition_B_23_ii

theorem p211_l26 (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a}))
    (s : SeriesOn f a r c) (t : {j : ℤ | j < 0 ∧ c j ≠ 0}.Finite)
    (n : {j : ℤ | j < 0 ∧ c j ≠ 0}.Nonempty) : Pole f a := by
  obtain ⟨j,hj,b⟩ := t.isCompact.exists_isMinOn n continuousOn_id
  have hj0 := hj.1
  let k := (-j).toNat
  have q : -(k:ℤ) = j := by unfold k; omega
  apply (proposition_B_23_ii hr d s (k := k) (by omega) _ (by rw [q]; exact hj.2)).1
  intro i hi
  rw [q] at hi
  exact by_contra fun h => hi.not_ge (b ⟨hi.trans hj.1,h⟩)
abbrev FiniteNonzeroPrincipalPart := @p211_l26

theorem p211_l27_counterexample :
    SeriesOn (fun _ => 0) 0 1 (fun _ => 0) ∧
    {j : ℤ | j < 0 ∧ (0:ℂ) ≠ 0}.Finite ∧ ¬ Pole (fun _ => 0) 0 := by
  refine ⟨fun K _ _ => ?_,by simp,fun t => ?_⟩
  · rw [hasSumUniformlyOn_iff_tendstoUniformlyOn,Metric.tendstoUniformlyOn_iff]
    exact fun ε p => Eventually.of_forall fun _ _ _ => by simpa using p
  obtain ⟨_,h⟩ := (t.eventually (Bornology.eventually_ne_cobounded 0)).exists
  exact h rfl
abbrev EmptyPrincipalPartIsNotAPole := p211_l27_counterexample

theorem proposition_B_23_iii (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a}))
    (s : SeriesOn f a r c) (n : {j : ℤ | j < 0 ∧ c j ≠ 0}.Infinite) :
    Essential (ball a r) f a := by
  have h : Isolated (ball a r) f a := ⟨isOpen_ball,mem_ball_self hr,d⟩
  have bad (k : ℕ) (t : Removable (ball a r) (fun z => (z-a)^k * f z) a) : False := by
    obtain ⟨g,b,q⟩ := t
    apply n
    apply (Set.finite_Icc (-(k:ℤ)) 0).subset
    rintro j ⟨hj,m⟩
    refine ⟨le_of_not_gt fun l => m ?_,hj.le⟩
    let A := ringPath a (half_pos hr)
    have u : A.K ⊆ ball a r \ {a} := by
      unfold A; rw [ring_trace]; exact circle_subset (half_pos hr) (half_lt_self hr)
    let i := -(j+1) - k
    have ni : 0 ≤ i := by unfold i; omega
    have D : DifferentiableOn ℂ (fun w => g w * (w-a)^i) (ball a r) :=
      b.mul ((differentiableOn_id.sub_const _).zpow (.inr ni))
    have v := p206_l49 A isOpen_ball (u.trans sdiff_subset)
      (fun _ hz => A.index_ball (u.trans sdiff_subset) hz) D
    have E : A.J (fun w => g w * (w-a)^i) = A.J (fun w => f w / (w-a)^(j+1)) := by
      refine A.congr (D.continuousOn.mono (u.trans sdiff_subset)) (fun w hw => ?_)
      rw [q (u hw)]
      dsimp only
      rw [mul_comm ((w-a)^k),mul_assoc,← zpow_natCast,
        ← zpow_add₀ (sub_ne_zero.mpr (u hw).2),show (k:ℤ)+i = -(j+1) by unfold i; ring,
        zpow_neg,div_eq_mul_inv]
    rw [proposition_B_23_contour hr d s A u (ring_index_in _ _ (mem_ball_self (half_pos hr))) j,
      ← E,v,mul_zero]
  exact ⟨h,fun t => bad 0 (by simpa using t),fun p => by
    obtain ⟨k,_,_,e⟩ := proposition_B_22_ii h p; exact bad k e⟩
abbrev InfinitePrincipalPart := @proposition_B_23_iii

def p211_l24 (c : ℤ → ℂ) (a z : ℂ) := ∑' n : ℕ, c (-(n:ℤ)-1) * (z-a)^(-(n:ℤ)-1)
abbrev PrincipalPart := p211_l24

def p211_l29 (f : ℂ → ℂ) (a : ℂ) :=
  period⁻¹ * limUnder (𝓝[>] (0:ℝ)) (fun ρ => ∮ w in C(a,ρ), f w)
abbrev Residue := p211_l29

theorem p211_l30 (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a}))
    (A : Contour) (s : A.K ⊆ ball a r \ {a}) (n : A.index a = 1) :
    Residue f a = period⁻¹ * A.J f := by
  apply congrArg (period⁻¹ * ·)
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
  simpa [n] using puncture_integral A s d hρ.1 hρ.2
abbrev ResidueIntegral := @p211_l30

theorem p211_l29_coefficient (hr : 0 < r) (d : DifferentiableOn ℂ f (ball a r \ {a}))
    (s : SeriesOn f a r c) : Residue f a = c (-1) := by
  have v : (ringPath a (half_pos hr)).K ⊆ ball a r \ {a} := by
    rw [ring_trace]; exact circle_subset (half_pos hr) (half_lt_self hr)
  have n := ring_index_in a (half_pos hr) (mem_ball_self (half_pos hr))
  rw [p211_l30 hr d _ v n,proposition_B_23_contour hr d s _ v n]
  simp
abbrev ResidueIsMinusOneCoefficient := @p211_l29_coefficient

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
