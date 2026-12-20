import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Pompeiu

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Filter MeasureTheory Metric Bornology Chapter01 Chapter02 Chapter03
open scoped Real
open scoped Topology ComplexConjugate
variable {U V S : Set ℂ} {A : List (ℤ × Track univ)} {p : ℂ} {f : ℂ → ℂ}

def JordanTrace (S : Set ℂ) :=
  ∃ γ : ℝ → ℂ, ∃ a b, SimpleLoop γ a b ∧ γ '' Icc a b = S
def Framed (U : Set ℂ) :=
  ∃ B : Finset (Set ℂ), (∀ S ∈ B, JordanTrace S) ∧
    (∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T) ∧ frontier U = ⋃ S ∈ B, S
def definition_4_7_1 (U : Set ℂ) :=
  IsBounded U ∧ IsOpen U ∧ Framed U ∧ frontier U ⊆ closure (closure U)ᶜ
abbrev PiecewiseBoundary := definition_4_7_1

def p118_l37 (S T : Set ℂ) :=
  (∃ z ∈ Sᶜ, T = connectedComponentIn Sᶜ z) ∧ IsBounded T
abbrev JordanInterior := p118_l37
abbrev p118_l38 := Exterior
abbrev JordanExterior := p118_l38

def p120_l07 (U : Set ℂ) (A : List (ℤ × Track univ)) :=
  Cycle A ∧ trace A = frontier U ∧ (∀ z ∈ U, Winding A z = 1) ∧
    ∀ z ∉ closure U, Winding A z = 0
abbrev OrientedBoundary := p120_l07

lemma filledOfBoundary (o : IsOpen U) (h : OrientedBoundary U A) :
    UnitCycle A ∧ Filled A = U := by
  have e : trace A = closure U \ U := by rw [h.2.1,frontier,o.interior_eq]
  have k (z) (hz : z ∉ trace A) (j : z ∉ U) : Winding A z = 0 :=
    h.2.2.2 z (fun w => hz (e.symm ▸ (show z ∈ closure U \ U from ⟨w,j⟩)))
  refine ⟨⟨h.1,fun z hz => (em (z ∈ U)).elim (fun t => .inr (h.2.2.1 z t))
    (fun j => .inl (k z hz j))⟩,?_⟩
  ext z
  exact ⟨fun hz => by_contra fun j => zero_ne_one ((k z hz.1 j).symm.trans hz.2),
    fun hz => ⟨by rw [e]; exact fun m => m.2 hz,h.2.2.1 z hz⟩⟩

theorem p121_l11 (o : IsOpen U) (h : OrientedBoundary U A) (v : IsOpen V)
    (m : closure U ⊆ V) (d : Holomorphic f V) :
    Along A f = 0 ∧ ∀ z ∈ U, f z = τ⁻¹ * CauchySum A f z := by
  obtain ⟨a,e⟩ := filledOfBoundary o h
  have t : Filled A ∪ trace A ⊆ V := by
    rw [e,h.2.1]; exact (union_subset subset_closure frontier_subset_closure).trans m
  refine ⟨corollary_4_6_2 a v t d,fun z hz => ?_⟩
  have k : z ∈ Filled A := e.symm ▸ hz
  simpa only [k.2,one_mul] using theorem_4_2_2 v d a.1 (subset_union_right.trans t)
    (nullFilled a t) (m (subset_closure hz)) k.1
abbrev BoundaryCauchyFormulas := @p121_l11

theorem theorem_4_7_5_reduction (o : IsOpen U) (h : OrientedBoundary U A) (g : ShortGreen A)
    (v : IsOpen V) (m : closure U ⊆ V) (d : ContDiffOn ℝ 1 f V) :
    Along A f = 2*I * ∫ z in U, Dbar f z := by
  have e := (filledOfBoundary o h).2
  rw [← e]
  exact g V f v (by rw [e,h.2.1]; exact (union_subset subset_closure frontier_subset_closure).trans m) d
abbrev BoundaryGreenReduction := @theorem_4_7_5_reduction

theorem p121_l26 (k : IsBounded U) (o : IsOpen U) (d : ContDiffOn ℝ 1 f U)
    {M N : ℝ} (x : ∀ z ∈ U, ‖X f z‖ ≤ M) (y : ∀ z ∈ U, ‖Y f z‖ ≤ N) :
    IntegrableOn (Dbar f) U := by
  apply IntegrableOn.of_bound k.measure_lt_top
    ((partialContinuous o d).2.aestronglyMeasurable o.measurableSet) ((M+N)/2)
  filter_upwards [ae_restrict_mem o.measurableSet] with z hz
  rw [Dbar,p032_l18,norm_div,Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_add_le _ _).trans (add_le_add (x z hz) (by simpa [norm_mul] using y z hz))
abbrev BoundedPartialsIntegrable := @p121_l26

def exercise_4_7_7_local (U : Set ℂ) := IsOpen U ∧
  (∀ p ∈ frontier U, ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧ ∃ γ : ℝ → ℂ, ∃ a b,
    RegularPath γ a b ∧ InjOn γ (Icc a b) ∧ W ∩ frontier U = γ '' Ioo a b) ∧
  frontier U ⊆ closure (closure U)ᶜ
abbrev LocalBoundaryCharts := exercise_4_7_7_local

def cusp (t : ℝ) : ℂ := if t ≤ 0 then -t else t + (t:ℂ)^2*I

private lemma realD (t : ℝ) : HasDerivAt ofReal 1 t := by
  simpa using (hasDerivAt_id' t).ofReal_comp

lemma cuspLeft {t : ℝ} (h : t ≤ 0) : cusp t = -(t:ℂ) := by simp [cusp,h]
lemma cuspRight {t : ℝ} (h : 0 ≤ t) : cusp t = (t:ℂ)+(t:ℂ)^2*I := by
  rcases h.eq_or_lt with rfl|e <;> simp [cusp, *]

lemma cuspRegular : RegularPath cusp (-1) 1 := by
  apply Pieces.join (b := 0)
  · have h : RegularPath (fun t => -(t:ℂ)) (-1) 0 :=
      .arc (by norm_num) (fun _ => -1) (by fun_prop) continuousOn_const
        (fun t _ => (realD t).neg) (by simp)
    exact h.congr fun t ht => (cuspLeft ht.2).symm
  · have h : RegularPath (fun t => (t:ℂ)+(t:ℂ)^2*I) 0 1 := by
      refine .arc one_pos (fun t => 1 + 2*(t:ℂ)*I) (by fun_prop) (by fun_prop) ?_ ?_
      · intro t _
        simpa using! (realD t).add (((realD t).pow 2).mul_const I)
      · intro _ t _ e
        simpa using congrArg Complex.re e
    exact h.congr fun t ht => (cuspRight ht.1).symm

lemma cuspInj : Function.Injective cusp := by
  intro x y h
  have e := congrArg Complex.re h
  have d := congrArg Complex.im h
  rcases le_total x 0 with a|a <;> rcases le_total y 0 with b|b
  · rw [cuspLeft a,cuspLeft b] at e; simpa using e
  · rw [cuspLeft a,cuspRight b] at e d; simp [pow_two] at e d; nlinarith
  · rw [cuspRight a,cuspLeft b] at e d; simp [pow_two] at e d; nlinarith
  · rw [cuspRight a,cuspRight b] at e; simpa [pow_two] using e

theorem exercise_4_7_2 : RegularPath cusp (-1) 1 ∧ InjOn cusp (Icc (-1) 1) ∧
    ∀ A B : ℝ, ∀ W ∈ 𝓝 (cusp 0),
      ¬ InjOn (fun z : ℂ => A*z.re+B*z.im) (W ∩ cusp '' Icc (-1) 1) := by
  refine ⟨cuspRegular,cuspInj.injOn,fun A B W h k => ?_⟩
  have d := (p052_l28 cuspRegular).continuousAt
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) one_pos)
  have L : ∀ᶠ t in 𝓝 (0:ℝ), cusp t ∈ W ∧ t ∈ Icc (-1) 1 :=
    inter_mem (d.preimage_mem_nhds h) (Icc_mem_nhds (by norm_num) one_pos)
  have J {x y} (l : cusp x ∈ W ∧ x ∈ Icc (-1) 1) (r : cusp y ∈ W ∧ y ∈ Icc (-1) 1)
      (eq : A*(cusp x).re+B*(cusp x).im = A*(cusp y).re+B*(cusp y).im) : x = y :=
    cuspInj (k ⟨l.1,mem_image_of_mem _ l.2⟩ ⟨r.1,mem_image_of_mem _ r.2⟩ eq)
  by_cases a : A = 0
  · obtain ⟨t,ht,u⟩ := ((L.filter_mono (nhdsWithin_le_nhds : 𝓝[<] 0 ≤ 𝓝 (0:ℝ))).and
      self_mem_nhdsWithin).exists
    exact (show t < 0 from u).ne (J ht L.self_of_nhds
      (by rw [cuspLeft (show t ≤ 0 from le_of_lt u),cuspLeft le_rfl]; simp [a]))
  let g := fun t : ℝ => -(t+(B/A)*t^2)
  have T : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [g] using (show Continuous g by unfold g; fun_prop).tendsto 0
  have D : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+(B/A)*t :=
    (show IsOpen {t : ℝ | 0 < 1+(B/A)*t} from isOpen_lt continuous_const
      (by fun_prop)).eventually_mem (by simp)
  obtain ⟨t,⟨l,r,v⟩,u⟩ := (((L.and ((T.eventually L).and D)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] 0 ≤ 𝓝 (0:ℝ))).and self_mem_nhdsWithin).exists
  have b : 0 < t := u
  have c : g t < 0 := by unfold g; nlinarith [mul_pos b v]
  exact (c.trans b).ne (J r l (by
    rw [cuspLeft c.le,cuspRight b.le]; simp [pow_two,g]; field_simp))
abbrev CuspDefeatsProjections := exercise_4_7_2

def folded (t : ℝ) : ℂ := -(|t|:ℝ)

theorem exercise_4_7_3 : RegularPath folded (-1) 1 ∧ ¬ InjOn folded (Icc (-1) 1) ∧
    folded 0 = 0 ∧ ∀ W ∈ 𝓝 (0:ℂ), ∀ x y,
      let S := W \ folded '' Icc (-1) 1
      0 ∈ closure (connectedComponentIn S x) → 0 ∈ closure (connectedComponentIn S y) →
      connectedComponentIn S x = connectedComponentIn S y := by
  refine ⟨?_,?_,by simp [folded],?_⟩
  · apply Pieces.join (b := 0)
    · have t : RegularPath (fun x => (x:ℂ)) (-1) 0 :=
        .arc (by norm_num) (fun _ => 1) (by fun_prop) continuousOn_const
          (fun t _ => realD t) (by simp)
      exact t.congr fun x hx => by simp [folded,abs_of_nonpos hx.2]
    · have t : RegularPath (fun x => -(x:ℂ)) 0 1 :=
        .arc one_pos (fun _ => -1) (by fun_prop) continuousOn_const
          (fun t _ => (realD t).neg) (by simp)
      exact t.congr fun x hx => by simp [folded,abs_of_nonneg hx.1]
  · intro k
    have e := k (left_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) (right_mem_Icc.mpr
      (by norm_num : (-1:ℝ) ≤ 1)) (by simp [folded])
    norm_num at e
  intro W h x y S u v
  obtain ⟨r,b,c⟩ := Metric.mem_nhds_iff.mp h
  let s := min r 1 / 2
  have l : 0 < s := by unfold s; positivity
  have d : s < r ∧ s < 1 := by unfold s; constructor <;> linarith [min_le_left r 1,min_le_right r 1]
  let T := ball (0:ℂ) s ∩ Slit
  have t : T ⊆ S := by
    rintro z ⟨a,k⟩
    refine ⟨c (ball_subset_ball d.1.le a),?_⟩
    rintro ⟨q,_,rfl⟩
    simp [folded,Slit,p091_l15,mem_slitPlane_iff,abs_nonneg] at k
    exact (abs_nonneg _).not_gt k
  have j (z) (hz : z ∈ S) (a : z ∈ ball (0:ℂ) s) : z ∈ T := by
    refine ⟨a,?_⟩
    by_contra q
    simp only [Slit,p091_l15,mem_slitPlane_iff,not_or,not_lt,not_not] at q
    have i : |z.re| < 1 := (abs_re_le_norm _).trans_lt
      ((by simpa [mem_ball] using a : ‖z‖ < s).trans d.2)
    apply hz.2
    refine ⟨z.re,⟨(abs_lt.mp i).1.le,(abs_lt.mp i).2.le⟩,?_⟩
    apply Complex.ext <;> simp [folded,abs_of_nonpos q.1,q.2]
  have p : (↑(s/2) : ℂ) ∈ ball (0:ℂ) s := by
    simp [mem_ball,abs_of_pos l,half_lt_self l]
  have J : StarConvex ℝ ((s/2:ℝ):ℂ) Slit := by
    intro z hz a b ha hb e
    rw [Slit,p091_l15,mem_slitPlane_iff] at hz ⊢
    simp only [real_smul,add_re,mul_re,add_im,mul_im,ofReal_re,ofReal_im,zero_mul,
      sub_zero,mul_zero,add_zero,zero_add]
    rcases hb.eq_or_lt with rfl|g
    · left; nlinarith
    rcases hz with h|h
    · left; exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos g h)
    · right; exact mul_ne_zero g.ne' h
  have P : IsPreconnected T := (exercise_3_2_15
    (U := T) ⟨_,⟨p,ofReal_mem_slitPlane.mpr (half_pos l)⟩,
      ((convex_ball _ _).starConvex p).inter J⟩).isPreconnected
  obtain ⟨w,a,m⟩ := mem_closure_iff_nhds.mp u _ (ball_mem_nhds _ l)
  obtain ⟨q,b,n⟩ := mem_closure_iff_nhds.mp v _ (ball_mem_nhds _ l)
  rw [connectedComponentIn_eq m,connectedComponentIn_eq n]
  exact connectedComponentIn_eq (P.subset_connectedComponentIn
    (j _ (connectedComponentIn_subset _ _ m) a) t (j _ (connectedComponentIn_subset _ _ n) b))
abbrev FoldedTipDoesNotSeparate := exercise_4_7_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
