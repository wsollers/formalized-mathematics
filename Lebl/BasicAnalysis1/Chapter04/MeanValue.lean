import Lebl.BasicAnalysis1.Chapter04.DerivativeExercises
import Lebl.BasicAnalysis1.Chapter03.Uniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

variable {I : Set ℝ} {f F g G : ℝ → ℝ} {a b c d x y : ℝ}

theorem definition_4_2_1 (_ : c ∈ I) :
    (IsLocalMaxOn f I c ↔ ∃ δ > 0, ∀ x ∈ I, |x-c| < δ → f x ≤ f c) ∧
    (IsLocalMinOn f I c ↔ ∃ δ > 0, ∀ x ∈ I, |x-c| < δ → f c ≤ f x) := by
  have key (p : ℝ → Prop) : (∀ᶠ x in 𝓝[I] c, p x) ↔
      ∃ δ > 0, ∀ x ∈ I, |x-c| < δ → p x := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    simp only [Real.dist_eq]
    exact exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h x m hδ => h hδ m, fun h x hδ m => h x m hδ⟩
  exact ⟨key (fun x => f x ≤ f c),key (fun x => f c ≤ f x)⟩
abbrev RelativeExtremumRadii := @definition_4_2_1

theorem p162_l10 :
    ∃ f g : ℝ → ℝ, f =ᶠ[𝓝 0] g ∧ IsLocalMax f 0 ∧ IsLocalMax g 0 ∧
      IsMaxOn f univ 0 ∧ ¬ IsMaxOn g univ 0 := by
  let f := fun x : ℝ => -(x^2)
  let g := fun x : ℝ => if x < 1 then f x else 1
  have h : ∀ᶠ x in 𝓝 (0:ℝ), f x = g x := by
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)]
      with x hx using (if_pos hx).symm
  have w (x : ℝ) : f x ≤ f 0 := by simpa [f] using neg_nonpos.mpr (sq_nonneg x)
  refine ⟨f,g,h,Eventually.of_forall w,?_,isMaxOn_iff.mpr (fun x _ => w x),fun k => ?_⟩
  · change ∀ᶠ x in 𝓝 (0:ℝ), g x ≤ g 0
    filter_upwards [h] with x hx using by rw [← hx,← h.self_of_nhds]; exact w x
  · have v := isMaxOn_iff.mp k 1 (mem_univ _)
    norm_num [g,f] at v
abbrev LocalDataCannotDetectAbsolutePeaks := p162_l10

theorem lemma_4_2_2 (hc : c ∈ Ioo a b) (df : HasDerivWithinAt f d (Ioo a b) c)
    (he : IsLocalExtrOn f (Ioo a b) c) : d = 0 :=
  (he.isLocalExtr (isOpen_Ioo.mem_nhds hc)).hasDerivAt_eq_zero
    (df.hasDerivAt (isOpen_Ioo.mem_nhds hc))
abbrev StationaryInteriorExtremum := @lemma_4_2_2

theorem p162_l18 (h : IsLocalMaxOn f I c) :
    ∀ᶠ x in 𝓝[I] c, (c < x → slope f c x ≤ 0) ∧ (x < c → 0 ≤ slope f c x) := by
  have t : ∀ᶠ x in 𝓝[I] c, f x ≤ f c := h
  filter_upwards [t] with x hx
  rw [slope_def_field]
  exact ⟨fun he => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr he.le),
    fun he => div_nonneg_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr he.le)⟩
abbrev SecantSignsAtPeak := @p162_l18

theorem p162_l40 (hc : c ∈ Ioo a b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u v : ℕ → ℝ, (∀ i, u i ∈ Ioo a b ∩ Ioo c (c+δ) ∧ v i ∈ Ioo a b ∩ Ioo (c-δ) c) ∧
      Tendsto u atTop (𝓝 c) ∧ Tendsto v atTop (𝓝 c) := by
  have l := lt_min hc.2 (lt_add_of_pos_right c hδ)
  have r := max_lt hc.1 (sub_lt_self c hδ)
  obtain ⟨u,hu,tu⟩ := proposition_3_1_2.mp (clusterIoo l ⟨le_rfl,l.le⟩)
  obtain ⟨v,hv,tv⟩ := proposition_3_1_2.mp (clusterIoo r ⟨r.le,le_rfl⟩)
  refine ⟨u,v,fun n => ?_,tu,tv⟩
  obtain ⟨hl,hr⟩ := (hu n).1
  obtain ⟨kl,kr⟩ := (hv n).1
  exact ⟨⟨⟨hc.1.trans hl, (lt_min_iff.mp hr).1⟩,hl,(lt_min_iff.mp hr).2⟩,
    ⟨⟨(max_lt_iff.mp kl).1,kr.trans hc.2⟩,(max_lt_iff.mp kl).2,kr⟩⟩
abbrev SamplesOnEachSide := @p162_l40

def p163_l15 (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) :=
  c ∈ I ∧ (¬ DifferentiableWithinAt ℝ f I c ∨ HasDerivWithinAt f 0 I c)
abbrev CriticalPoint := p163_l15

theorem p163_l17 (hc : c ∈ I) (hi : I ∈ 𝓝 c) (he : IsLocalExtrOn f I c) :
    CriticalPoint f I c := by
  refine ⟨hc, or_iff_not_imp_left.mpr fun h => ?_⟩
  have t := ((not_not.mp h).differentiableAt hi).hasDerivAt
  rw [(he.isLocalExtr hi).deriv_eq_zero] at t
  exact t.hasDerivWithinAt
abbrev InteriorExtremaAreCritical := @p163_l17

theorem p163_l18 (ab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    let C := {x | x = a ∨ x = b ∨ CriticalPoint f (Icc a b) x}
    (∃ x ∈ C, MinimumAt f (Icc a b) x) ∧ ∃ x ∈ C, MaximumAt f (Icc a b) x := by
  have cand (x : ℝ) (hx : x ∈ Icc a b) (he : IsLocalExtrOn f (Icc a b) x) :
      x = a ∨ x = b ∨ CriticalPoint f (Icc a b) x := by
    rcases hx.1.eq_or_lt with h|h
    · exact .inl h.symm
    rcases hx.2.eq_or_lt with z|z
    · exact .inr (.inl z)
    exact .inr (.inr (p163_l17 hx (Icc_mem_nhds h z) he))
  obtain ⟨⟨u,hu,m⟩,⟨v,hv,M⟩⟩ := theorem_3_3_2 ab hf
  exact ⟨⟨u,cand u hu (.inl m.localize),hu,m⟩,⟨v,cand v hv (.inr M.localize),hv,M⟩⟩
abbrev CompactExtremumCandidates := @p163_l18

theorem p163_l23 (ab : a < b) (h : ContinuousOn f (Icc a b)) (e : f a = f b) :
    ∃ c ∈ Ioo a b, IsExtrOn f (Icc a b) c := exists_Ioo_extr_on_Icc ab h e
abbrev EqualEndsGiveInteriorExtremum := @p163_l23

abbrev InteriorD (f F : ℝ → ℝ) (a b : ℝ) := ∀ x ∈ Ioo a b, HasDerivAt f (F x) x

theorem theorem_4_2_3 (ab : a < b) (h : ContinuousOn f (Icc a b)) (df : InteriorD f F a b)
    (e : f a = f b) : ∃ c ∈ Ioo a b, F c = 0 :=
  exists_hasDerivAt_eq_zero ab h e df
abbrev RolleStationaryPoint := @theorem_4_2_3

theorem p163_l38 (ab : a < b) (h : ContinuousOn f (Icc a b)) (e : f a = f b) :
    ((∃ x ∈ Icc a b, f a < f x) → ∃ c ∈ Ioo a b, IsMaxOn f (Icc a b) c) ∧
    ((∃ x ∈ Icc a b, f x < f a) → ∃ c ∈ Ioo a b, IsMinOn f (Icc a b) c) ∧
    ((¬ ∃ x ∈ Icc a b, f a < f x) → (¬ ∃ x ∈ Icc a b, f x < f a) →
      ∀ x ∈ Icc a b, f x = f a) := by
  have inside {c : ℝ} (m : c ∈ Icc a b) (ne : f c ≠ f a) : c ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne m.1 ?_,lt_of_le_of_ne m.2 ?_⟩
    · exact fun k => ne (congrArg f k.symm)
    · exact fun k => ne ((congrArg f k).trans e.symm)
  obtain ⟨⟨u,mu,l⟩,⟨v,mv,r⟩⟩ := theorem_3_3_2 ab.le h
  refine ⟨?_,?_,fun hi lo x hx => le_antisymm (le_of_not_gt fun k => hi ⟨x,hx,k⟩)
    (le_of_not_gt fun k => lo ⟨x,hx,k⟩)⟩
  · rintro ⟨x,hx,k⟩
    exact ⟨v,inside mv (k.trans_le (isMaxOn_iff.mp r x hx)).ne',r⟩
  · rintro ⟨x,hx,k⟩
    exact ⟨u,inside mu ((isMinOn_iff.mp l x hx).trans_lt k).ne,l⟩
abbrev RolleExtremumAlternatives := @p163_l38

theorem p164_l03 (k : ∀ x ∈ Icc a b, f x = d) :
    DerivativesOn f (fun _ => 0) (Icc a b) :=
  fun x hx => (hasDerivWithinAt_const x (Icc a b) d).congr_of_mem k hx
abbrev FlatOnClosedInterval := @p164_l03

theorem p164_l07 : ContinuousOn (abs : ℝ → ℝ) (Icc (-1) 1) ∧ |(-1:ℝ)| = |(1:ℝ)| ∧
    ¬ DifferentiableAt ℝ abs (0:ℝ) ∧ ∀ c ∈ Ioo (-1:ℝ) 1, ¬ HasDerivAt abs 0 c := by
  refine ⟨continuous_abs.continuousOn,by norm_num,example_4_1_5.2.2,fun c _ h => ?_⟩
  rcases lt_trichotomy c 0 with u|u|u
  · linarith [h.unique (hasDerivAt_abs_neg u)]
  · subst c; exact example_4_1_5.2.2 h.differentiableAt
  · exact zero_ne_one (h.unique (hasDerivAt_abs_pos u))
abbrev CornerDefeatsRolle := p164_l07

theorem p164_l16 (ab : a < b) (h : ContinuousOn f (Icc a b)) (df : InteriorD f F a b) :
    ∃ c ∈ Ioo a b, F c = (f b-f a)/(b-a) := exists_hasDerivAt_eq_slope f F ab h df
abbrev TangentParallelToChord := @p164_l16

theorem p164_l27 (ab : a < b) (h : ContinuousOn f (Icc a b)) (df : InteriorD f F a b) :
    let m := (f b-f a)/(b-a)
    let g := fun x => f x-f b-m*(x-b)
    g a = 0 ∧ g b = 0 ∧ ContinuousOn g (Icc a b) ∧ InteriorD g (fun x => F x-m) a b := by
  dsimp only
  refine ⟨?_,by ring, (h.sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)),fun x hx => ?_⟩
  · have k := sub_ne_zero.mpr ab.ne'
    field_simp; ring
  · simpa [Pi.sub_def] using! ((df x hx).sub_const (f b)).sub
      (((hasDerivAt_id' x).sub_const b).const_mul ((f b-f a)/(b-a)))
abbrev SubtractSecantForRolle := @p164_l27

theorem theorem_4_2_4 (ab : a < b) (h : ContinuousOn f (Icc a b)) (df : InteriorD f F a b) :
    ∃ c ∈ Ioo a b, f b-f a = F c*(b-a) := by
  obtain ⟨l,r,t,d⟩ := p164_l27 ab h df
  obtain ⟨c,hc,he⟩ := theorem_4_2_3 ab t d (l.trans r.symm)
  exact ⟨c,hc,((eq_div_iff (sub_ne_zero.mpr ab.ne')).mp (sub_eq_zero.mp he)).symm⟩
abbrev MeanValueIncrement := @theorem_4_2_4

theorem p165_l10 (f g : ℝ → ℝ) (a b : ℝ) :
    let h := fun x => (f x-f b)*(g b-g a) - (f b-f a)*(g x-g b)
    h a = 0 ∧ h b = 0 := by dsimp; constructor <;> ring
abbrev CauchyAuxiliaryEndpoints := p165_l10

theorem theorem_4_2_5 (ab : a < b) (hf : ContinuousOn f (Icc a b)) (df : InteriorD f F a b)
    (hg : ContinuousOn g (Icc a b)) (dg : InteriorD g G a b) :
    ∃ c ∈ Ioo a b, (f b-f a)*G c = F c*(g b-g a) := by
  obtain ⟨u,v⟩ := p165_l10 f g a b
  obtain ⟨c,m,z⟩ := theorem_4_2_3 (F := fun x => F x*(g b-g a)-(f b-f a)*G x) ab
    (f := fun x => (f x-f b)*(g b-g a) - (f b-f a)*(g x-g b))
    (((hf.sub continuousOn_const).mul continuousOn_const).sub
      (continuousOn_const.mul (hg.sub continuousOn_const)))
    (fun x hx => (((df x hx).sub_const _).mul_const _).sub
      (((dg x hx).sub_const _).const_mul _)) (u.trans v.symm)
  exact ⟨c,m,(sub_eq_zero.mp z).symm⟩
abbrev CauchyMeanValueIdentity := @theorem_4_2_5

theorem exercise_4_2_15 (ab : a < b) (hf : ContinuousOn f (Icc a b)) (df : InteriorD f F a b)
    (hg : ContinuousOn g (Icc a b)) (dg : InteriorD g G a b) :
    ∃ c ∈ Ioo a b, (f b-f a)*G c = F c*(g b-g a) := theorem_4_2_5 ab hf df hg dg
abbrev GeneralMeanValueByRolle := @exercise_4_2_15

theorem p165_l19 (ab : a < b) (h : ContinuousOn f (Icc a b)) (df : InteriorD f F a b) :
    ∃ t ∈ Ioo a b, |F t| = |f b-f a|/(b-a) := by
  obtain ⟨t,m,e⟩ := p164_l16 ab h df
  exact ⟨t,m,by rw [e,abs_div,abs_of_pos (sub_pos.mpr ab)]⟩
abbrev AttainedAverageTravelSpeed := @p165_l19

theorem onSegment (df : DerivativesOn f F I) (sub : Icc a b ⊆ I) :
    ContinuousOn f (Icc a b) ∧ InteriorD f F a b :=
  ⟨(HasDerivWithinAt.continuousOn df).mono sub,fun z hz =>
    (df z (sub (Ioo_subset_Icc_self hz))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hz.1 hz.2) sub)⟩

theorem segmentIncrement (hi : I.OrdConnected) (df : DerivativesOn f F I)
    (hx : x ∈ I) (hy : y ∈ I) (xy : x < y) :
    ∃ z ∈ Ioo x y, z ∈ I ∧ f y - f x = F z * (y-x) := by
  have sub := hi.out hx hy
  have h := onSegment df sub
  obtain ⟨z,m,e⟩ := theorem_4_2_4 xy h.1 h.2
  exact ⟨z,m,sub (Ioo_subset_Icc_self m),e⟩

theorem proposition_4_2_6 (hi : I.OrdConnected) (df : DerivativesOn f (fun _ => 0) I)
    (hx : x ∈ I) (hy : y ∈ I) : f x = f y := by
  have h {u v} (hu : u ∈ I) (hv : v ∈ I) (lt : u < v) : f v = f u := by
    obtain ⟨_,_,_,e⟩ := segmentIncrement hi df hu hv lt
    simpa [sub_eq_zero] using e
  rcases lt_trichotomy x y with t|t|t
  · exact (h hx hy t).symm
  · rw [t]
  · exact h hy hx t
abbrev ZeroDerivativeConstant := @proposition_4_2_6

end Lebl.BasicAnalysis1.Chapter04
