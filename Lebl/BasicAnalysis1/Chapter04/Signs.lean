import Lebl.BasicAnalysis1.Chapter04.MeanValue
import Lebl.BasicAnalysis1.Chapter03.Monotone

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology
variable {I : Set ℝ} {f F : ℝ → ℝ} {a b c x y : ℝ}

abbrev p165_l39 := Chapter03.definition_3_6_1
abbrev MonotonicityConventions := p165_l39

theorem intervalCluster (hi : Chapter01.BookInterval I) (hx : x ∈ I) : Cluster I x := by
  obtain ⟨⟨a,ha,b,hb,ne⟩,ord⟩ := intervalOrd.mp hi
  have aux (y) (hy : y ∈ I) (hne : x ≠ y) : Cluster I x := by
    rcases hne.lt_or_gt with h|h
    · exact clusterMono (Ioo_subset_Icc_self.trans (ord.out hx hy))
        (clusterIoo h ⟨le_rfl,h.le⟩)
    · exact clusterMono (Ioo_subset_Icc_self.trans (ord.out hy hx))
        (clusterIoo h ⟨h.le,le_rfl⟩)
  by_cases eq : x = a
  · exact aux b hb (eq.symm ▸ ne)
  exact aux a ha eq

theorem proposition_4_2_7 (hi : Chapter01.BookInterval I) (df : DerivativesOn f F I) :
    (MonotoneOn f I ↔ ∀ x ∈ I, 0 ≤ F x) ∧ (AntitoneOn f I ↔ ∀ x ∈ I, F x ≤ 0) := by
  refine ⟨⟨fun hm x hx => (df x hx).nonneg_of_monotoneOn (intervalCluster hi hx) hm, ?_⟩,
    ⟨fun hm x hx => (df x hx).nonpos_of_antitoneOn (intervalCluster hi hx) hm, ?_⟩⟩
  · intro h x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|lt
    · exact le_rfl
    obtain ⟨z,_,m,e⟩ := segmentIncrement (intervalOrd.mp hi).2 df hx hy lt
    exact sub_nonneg.mp (e.symm ▸ mul_nonneg (h z m) (sub_nonneg.mpr lt.le))
  · intro h x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|lt
    · exact le_rfl
    obtain ⟨z,_,m,e⟩ := segmentIncrement (intervalOrd.mp hi).2 df hx hy lt
    exact sub_nonpos.mp (e.symm ▸ mul_nonpos_of_nonpos_of_nonneg (h z m) (sub_nonneg.mpr lt.le))
abbrev WeakOrderByDerivative := @proposition_4_2_7

theorem p166_l03 (h : MonotoneOn f I) (hx : x ∈ I) (hc : c ∈ I) (_ : x ≠ c) :
    0 ≤ (f x-f c)/(x-c) := by
  rcases le_total x c with l|l
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (h hx hc l)) (sub_nonpos.mpr l)
  exact div_nonneg (sub_nonneg.mpr (h hc hx l)) (sub_nonneg.mpr l)
abbrev MonotoneSecantsNonnegative := @p166_l03

theorem exercise_4_2_1 (hi : Chapter01.BookInterval I) (df : DerivativesOn f F I) :
    AntitoneOn f I ↔ ∀ x ∈ I, F x ≤ 0 := (proposition_4_2_7 hi df).2
abbrev DecreasingCriterion := @exercise_4_2_1

theorem proposition_4_2_8 (hi : I.OrdConnected) (df : DerivativesOn f F I) :
    ((∀ x ∈ I, 0 < F x) → StrictMonoOn f I) ∧ ((∀ x ∈ I, F x < 0) → StrictAntiOn f I) := by
  constructor <;> intro h x hx y hy hxy <;>
    obtain ⟨z,_,m,e⟩ := segmentIncrement hi df hx hy hxy
  · exact sub_pos.mp (e.symm ▸ mul_pos (h z m) (sub_pos.mpr hxy))
  · exact sub_neg.mp (e.symm ▸ mul_neg_of_neg_of_pos (h z m) (sub_pos.mpr hxy))
abbrev StrictOrderByDerivative := @proposition_4_2_8

theorem exercise_4_2_6 (hi : I.OrdConnected) (df : DerivativesOn f F I)
    (h : ∀ x ∈ I, 0 < F x) : StrictMonoOn f I := (proposition_4_2_8 hi df).1 h
abbrev PositiveSlopeStrictIncrease := @exercise_4_2_6

theorem p166_l23 : StrictMono (fun x : ℝ => x^3) ∧ HasDerivAt (fun x : ℝ => x^3) 0 0 :=
  ⟨(show Odd 3 by decide).strictMono_pow,by simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 3⟩
abbrev StrictIncreaseFlatAtOrigin := p166_l23

private theorem minTest (hc : c ∈ Ioo a b) (cf : ContinuousOn f (Ioo a b))
    (l : InteriorD f F a c) (r : InteriorD f F c b)
    (hl : ∀ x ∈ Ioo a c, F x ≤ 0) (hr : ∀ x ∈ Ioo c b, 0 ≤ F x) :
    IsMinOn f (Ioo a b) c := by
  rw [isMinOn_iff]
  intro x hx
  rcases lt_trichotomy x c with h|rfl|h
  · obtain ⟨z,m,e⟩ := theorem_4_2_4 (F := F) h
      (cf.mono (ordConnected_Ioo.out hx hc))
      (fun y hy => l y ⟨hx.1.trans hy.1,hy.2⟩)
    linarith [mul_nonpos_of_nonpos_of_nonneg (hl z ⟨hx.1.trans m.1,m.2⟩) (sub_nonneg.mpr h.le)]
  · exact le_rfl
  · obtain ⟨z,m,e⟩ := theorem_4_2_4 (F := F) h
      (cf.mono (ordConnected_Ioo.out hc hx))
      (fun y hy => r y ⟨hy.1,hy.2.trans hx.2⟩)
    linarith [mul_nonneg (hr z ⟨m.1,m.2.trans hx.2⟩) (sub_nonneg.mpr h.le)]

theorem exercise_4_2_2 (hc : c ∈ Ioo a b) (cf : ContinuousOn f (Ioo a b))
    (l : InteriorD f F a c) (r : InteriorD f F c b)
    (hl : ∀ x ∈ Ioo a c, 0 ≤ F x) (hr : ∀ x ∈ Ioo c b, F x ≤ 0) :
    IsMaxOn f (Ioo a b) c := by
  have h := minTest (F := fun x => -F x) hc cf.neg
    (fun x m => (l x m).neg) (fun x m => (r x m).neg)
    (fun x m => neg_nonpos.mpr (hl x m)) (fun x m => neg_nonneg.mpr (hr x m))
  simpa [isMinOn_iff,isMaxOn_iff] using h
abbrev FirstDerivativeMaximum := @exercise_4_2_2

theorem proposition_4_2_9 (hc : c ∈ Ioo a b) (cf : ContinuousOn f (Ioo a b))
    (l : InteriorD f F a c) (r : InteriorD f F c b) :
    ((∀ x ∈ Ioo a c, F x ≤ 0) → (∀ x ∈ Ioo c b, 0 ≤ F x) → IsMinOn f (Ioo a b) c) ∧
    ((∀ x ∈ Ioo a c, 0 ≤ F x) → (∀ x ∈ Ioo c b, F x ≤ 0) → IsMaxOn f (Ioo a b) c) :=
  ⟨minTest hc cf l r, exercise_4_2_2 hc cf l r⟩
abbrev FirstDerivativeTest := @proposition_4_2_9

theorem p166_l27 (hc : c ∈ Ioo a b) (h : IsExtrOn f (Ioo a b) c) : IsLocalExtr f c :=
  h.isLocalExtr (isOpen_Ioo.mem_nhds hc)
abbrev RestrictionGivesLocalTest := @p166_l27

theorem p167_l17 (ab : a < b) (df : DerivativesOn f F (Icc a b))
    (ha : 0 < F a) (hb : F b < 0) :
    ∃ c ∈ Ioo a b, IsMaxOn f (Icc a b) c ∧ F c = 0 := by
  have cl : Cluster (Icc a b) a := clusterMono Ioo_subset_Icc_self (clusterIoo ab ⟨le_rfl,ab.le⟩)
  have cr : Cluster (Icc a b) b := clusterMono Ioo_subset_Icc_self (clusterIoo ab ⟨ab.le,le_rfl⟩)
  haveI : (punct (Icc a b) a).NeBot := accPt_principal_iff_nhdsWithin.mp cl
  haveI : (punct (Icc a b) b).NeBot := accPt_principal_iff_nhdsWithin.mp cr
  obtain ⟨x,mx,px⟩ := (eventually_mem_nhdsWithin.and
    ((definition_4_1_1.mp (df a ⟨le_rfl,ab.le⟩)).eventually (lt_mem_nhds ha))).exists
  obtain ⟨y,my,py⟩ := (eventually_mem_nhdsWithin.and
    ((definition_4_1_1.mp (df b ⟨ab.le,le_rfl⟩)).eventually (gt_mem_nhds hb))).exists
  have ax : a < x := lt_of_le_of_ne mx.1.1 (Ne.symm mx.2)
  have yb : y < b := lt_of_le_of_ne my.1.2 my.2
  have hx : f a < f x := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ax)).mp px)
  have hy : f b < f y := by
    have h := mul_pos_of_neg_of_neg (show (f y-f b)/(y-b) < 0 from py) (sub_neg.mpr yb)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr yb.ne)] at h
    exact sub_pos.mp h
  obtain ⟨c,hc,hm⟩ := (theorem_3_3_2 ab.le (HasDerivWithinAt.continuousOn df)).2
  have ac := (hx.trans_le (isMaxOn_iff.mp hm x mx.1)).ne
  have bc := (hy.trans_le (isMaxOn_iff.mp hm y my.1)).ne
  have m : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 (fun e => ac (congrArg f e)),
    lt_of_le_of_ne hc.2 (fun e => bc (congrArg f e.symm))⟩
  have t := Icc_mem_nhds m.1 m.2
  exact ⟨c,m,hm,(hm.isLocalMax t).hasDerivAt_eq_zero ((df c hc).hasDerivAt t)⟩
abbrev OppositeEndpointSlopesInteriorPeak := @p167_l17

theorem theorem_4_2_11 (ab : a < b) (df : DerivativesOn f F (Icc a b))
    (hy : F a < y ∧ y < F b ∨ F b < y ∧ y < F a) :
    ∃ c ∈ Ioo a b, F c = y := by
  have lin (x) := (example_4_1_3 y 0 x).2
  rcases hy with h|h
  · obtain ⟨c,m,_,e⟩ := p167_l17 (F := fun x => y-F x) (f := fun x => y*x+0-f x) ab
      (fun x hx => (lin x).hasDerivWithinAt.sub (df x hx))
      (sub_pos.mpr h.1) (sub_neg.mpr h.2)
    exact ⟨c,m,(sub_eq_zero.mp e).symm⟩
  · obtain ⟨c,m,_,e⟩ := p167_l17 (F := fun x => F x-y) (f := fun x => f x-(y*x+0)) ab
      (fun x hx => (df x hx).sub (lin x).hasDerivWithinAt)
      (sub_pos.mpr h.2) (sub_neg.mpr h.1)
    exact ⟨c,m,sub_eq_zero.mp e⟩
abbrev DarbouxForRelativeDerivatives := @theorem_4_2_11

theorem exercise_4_2_7 (df : DerivativesOn f F (Ioo a b))
    (nz : ∀ x ∈ Ioo a b, F x ≠ 0) (hc : c ∈ Ioo a b) (hp : 0 < F c) :
    ∀ x ∈ Ioo a b, 0 < F x := by
  intro x hx
  by_contra! h
  have lt := lt_of_le_of_ne h (nz x hx)
  have step {u v} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (uv : u < v)
      (z : F u < 0 ∧ 0 < F v ∨ F v < 0 ∧ 0 < F u) : False := by
    have sub := ordConnected_Ioo.out hu hv
    obtain ⟨w,m,e⟩ := theorem_4_2_11 (f := f) uv (fun t ht => (df t (sub ht)).mono sub) z
    exact nz w (sub (Ioo_subset_Icc_self m)) e
  rcases lt_trichotomy x c with k|rfl|k
  · exact step hx hc k (.inl ⟨lt,hp⟩)
  · exact lt.asymm hp
  · exact step hc hx k (.inr ⟨lt,hp⟩)
abbrev DerivativeSignPersists := @exercise_4_2_7

def p169_l26 (I : Set ℝ) :=
  {f : ℝ → ℝ | DifferentiableOn ℝ f I ∧ ContinuousOn (derivWithin f I) I}
abbrev ContinuouslyDifferentiableClass := p169_l26

end Lebl.BasicAnalysis1.Chapter04
