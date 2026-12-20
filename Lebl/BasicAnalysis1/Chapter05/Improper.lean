import Lebl.BasicAnalysis1.Chapter05.Logarithm
import Lebl.BasicAnalysis1.Chapter05.Symmetry

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter Real
open scoped Topology
variable {a b c x y L M : ℝ} {f g : ℝ → ℝ}

def Ray (f : ℝ → ℝ) (a : ℝ) := ∀ b, a ≤ b → RI f a b
def HasTail (f : ℝ → ℝ) (a L : ℝ) := Ray f a ∧ Tendsto (area f a) atTop (𝓝 L)
def HasHead (f : ℝ → ℝ) (b L : ℝ) :=
  (∀ a, a ≤ b → RI f a b) ∧ Tendsto (fun t => area f t b) atBot (𝓝 L)
def AtRight (f : ℝ → ℝ) (a b L : ℝ) :=
  a < b ∧ (∀ x ∈ Ico a b, RI f a x) ∧ Tendsto (area f a) (𝓝[<] b) (𝓝 L)
def AtLeft (f : ℝ → ℝ) (a b L : ℝ) :=
  a < b ∧ (∀ x ∈ Ioc a b, RI f x b) ∧ Tendsto (fun x => area f x b) (𝓝[>] a) (𝓝 L)
def definition_5_5_1 := (AtRight,HasTail,AtLeft,HasHead)
abbrev OneEndedImproperLimits := definition_5_5_1

theorem p214_l42 (e : a < b) (h : Bd f a b) (k : ∀ x ∈ Ico a b, RI f a x) :
    RI f a b ∧ AtRight f a b (area f a b) := by
  obtain ⟨u,v,w,l,r⟩ := exhaust e
  have i := (lemma_5_2_8 h (u := fun _ => a) (v := v)
    (fun n => ⟨le_rfl,(w n).1.le.trans (w n).2.1.le,(w n).2.2.le⟩)
    tendsto_const_nhds r (fun n => k _ ⟨(w n).1.le.trans (w n).2.1.le,(w n).2.2⟩)).1
  refine ⟨i,e,k,((theorem_5_3_3 i).1 b (right_mem_Icc.mpr e.le)).tendsto.mono_left ?_⟩
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT_of_mem ⟨e,le_rfl⟩))
abbrev BoundedImproperAgrees := @p214_l42

theorem Ray.sub (h : Ray f a) (i : a ≤ b) : Ray f b :=
  fun x hx => ((proposition_5_2_2 i hx).1.mp (h _ (i.trans hx))).2
theorem Ray.split (h : Ray f a) (i : a ≤ b) (j : b ≤ c) :
    area f a c = area f a b + area f b c :=
  (proposition_5_2_2 i j).2 (h _ (i.trans j))

theorem proposition_5_5_3 (h : Ray f a) (i : a ≤ b) (L : ℝ) :
    HasTail f a L ↔ HasTail f b (L-area f a b) := by
  constructor
  · intro t
    refine ⟨h.sub i,(t.2.sub_const _).congr' ?_⟩
    filter_upwards [eventually_ge_atTop b] with c j
    rw [h.split i j,add_sub_cancel_left]
  intro t
  refine ⟨h,?_⟩
  have s := t.2.const_add (area f a b)
  rw [add_sub_cancel] at s
  exact s.congr' ((eventually_ge_atTop b).mono fun _ j => (h.split i j).symm)
abbrev TailTranslation := @proposition_5_5_3

theorem Ray.extend (h : Ray f a) (i : a ≤ b) (t : HasTail f b L) :
    HasTail f a (area f a b + L) :=
  (proposition_5_5_3 h i _).mpr (by simpa using t)

theorem RI.nonneg (h : RI f a b) (w : ∀ t ∈ Icc a b, 0 ≤ f t) : 0 ≤ area f a b := by
  have z := example_5_1_11 h.1 0
  simpa [z.2] using z.1.mono h w

theorem Ray.increasing (h : Ray f a) (w : ∀ t ≥ a, 0 ≤ f t) :
    MonotoneOn (area f a) (Ici a) := by
  intro x hx y _ e
  rw [h.split hx e]
  exact le_add_of_nonneg_right ((h.sub hx y e).nonneg fun t ht => w _ (le_trans hx ht.1))

theorem proposition_5_5_4_i (h : Ray f a) (w : ∀ t ≥ a, 0 ≤ f t) :
    (∀ L, HasTail f a L ↔ IsLUB (area f a '' Ici a) L) ∧
    (¬ BddAbove (area f a '' Ici a) → Tendsto (area f a) atTop atTop) := by
  have m := h.increasing w
  constructor
  · intro L
    constructor
    · intro t
      refine ⟨?_,fun u hu => le_of_tendsto t.2 ?_⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact ge_of_tendsto t.2 ((eventually_ge_atTop x).mono fun _ j =>
          m hx (le_trans hx j) j)
      exact (eventually_ge_atTop a).mono fun _ j => hu ⟨_,j,rfl⟩
    intro k
    refine ⟨h,tendsto_order.mpr ⟨fun u hu => ?_,fun v hv => ?_⟩⟩
    · have s : ∃ x ∈ Ici a, u < area f a x := by
        by_contra! n
        exact hu.not_ge (k.2 (by rintro _ ⟨x,hx,rfl⟩; exact n x hx))
      obtain ⟨x,hx,i⟩ := s
      exact (eventually_ge_atTop x).mono fun _ j => i.trans_le (m hx (le_trans hx j) j)
    exact (eventually_ge_atTop a).mono fun _ j => lt_of_le_of_lt (k.1 ⟨_,j,rfl⟩) hv
  intro k
  apply tendsto_atTop.mpr
  intro u
  obtain ⟨_,⟨x,hx,rfl⟩,i⟩ := not_bddAbove_iff.mp k u
  exact (eventually_ge_atTop x).mono fun _ j => i.le.trans (m hx (le_trans hx j) j)
abbrev PositiveIntegralSupremum := @proposition_5_5_4_i

theorem positiveConverges (h : Ray f a) (w : ∀ t ≥ a, 0 ≤ f t)
    (k : BddAbove (area f a '' Ici a)) : ∃ L, HasTail f a L :=
  ⟨_,((proposition_5_5_4_i h w).1 _).mpr
    (isLUB_csSup ⟨_,a,mem_Ici.mpr le_rfl,rfl⟩ k)⟩

theorem proposition_5_5_4_ii (h : Ray f a) (w : ∀ t ≥ a, 0 ≤ f t)
    {u : ℕ → ℝ} (t : Tendsto u atTop atTop) (L : ℝ) :
    HasTail f a L ↔ Tendsto (fun n => area f a (u n)) atTop (𝓝 L) := by
  refine ⟨fun k => k.2.comp t,fun r => ((proposition_5_5_4_i h w).1 L).mpr ⟨?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ge_of_tendsto r ((t.eventually (eventually_ge_atTop x)).mono fun _ j =>
      h.increasing w hx (le_trans hx j) j)
  intro b hb
  exact le_of_tendsto r ((t.eventually (eventually_ge_atTop a)).mono fun _ j => hb ⟨_,j,rfl⟩)
abbrev PositiveCofinalCutoffs := @proposition_5_5_4_ii

theorem tailCauchy (h : Ray f a) :
    (∃ L, HasTail f a L) ↔
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ b c : ℝ, M ≤ b → b < c → |area f b c| < ε := by
  constructor
  · rintro ⟨L,_,t⟩ ε k
    obtain ⟨u,i⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp t _ (half_pos k)).and
      (eventually_ge_atTop a))
    refine ⟨u,fun b c l r => ?_⟩
    have j := (i _ l).2
    have d := dist_triangle_right (area f a c) (area f a b) L
    rw [Real.dist_eq,h.split j r.le,add_sub_cancel_left] at d
    rw [← h.split j r.le] at d
    linarith [(i _ l).1,(i _ (l.trans r.le)).1]
  intro k
  suffices Cauchy (map (area f a) atTop) by
    obtain ⟨L,t⟩ := cauchy_map_iff_exists_tendsto.mp this
    exact ⟨L,h,t⟩
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε i => ?_⟩
  obtain ⟨u,j⟩ := k ε i
  refine ⟨area f a '' Ici (max a u), mem_map.mpr
    (mem_of_superset (Ici_mem_atTop _) (subset_preimage_image _ _)),?_⟩
  have d {x y : ℝ} (hx : max a u ≤ x) (hy : x < y) :
      dist (area f a y) (area f a x) < ε := by
    rw [Real.dist_eq,h.split (le_trans (le_max_left _ _) hx) hy.le,add_sub_cancel_left]
    exact j _ _ ((le_max_right _ _).trans hx) hy
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rcases lt_trichotomy x y with e|rfl|e
  · rw [dist_comm]; exact d hx e
  · simpa using i
  exact d hy e

theorem exercise_5_5_8 (h : Ray f 0) :
    (∃ L, HasTail f 0 L) ↔
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ b c : ℝ, M ≤ b → b < c → |area f b c| < ε :=
  tailCauchy h
abbrev CauchyCriterionForTails := @exercise_5_5_8

theorem p216_l116 (u : RI f a b) (v : RI g a b) (w : ∀ t ∈ Icc a b, |f t| ≤ g t) :
    |area f a b| ≤ area g a b :=
  (exercise_5_2_15 u).2.trans ((exercise_5_2_15 u).1.mono v w)
abbrev DominationOnTruncations := @p216_l116

theorem proposition_5_5_5_i (h : Ray f a) (w : ∀ t ≥ a, |f t| ≤ g t) (k : HasTail g a M) :
    ∃ L, HasTail f a L ∧ |L| ≤ M := by
  have s : ∃ L, HasTail f a L := by
    refine (tailCauchy h).mpr fun ε i => ?_
    obtain ⟨u,j⟩ := (tailCauchy k.1).mp ⟨M,k⟩ ε i
    refine ⟨max a u,fun b c l r => ?_⟩
    obtain ⟨p,q⟩ := max_le_iff.mp l
    exact lt_of_le_of_lt (p216_l116 (h.sub p _ r.le) (k.1.sub p _ r.le)
      (fun t ht => w t (p.trans ht.1))) ((le_abs_self _).trans_lt (j b c q r))
  obtain ⟨L,t⟩ := s
  refine ⟨L,t,le_of_tendsto_of_tendsto t.2.abs k.2 ?_⟩
  filter_upwards [eventually_ge_atTop a] with b i
  exact p216_l116 (h b i) (k.1 b i) fun _ j => w _ j.1
abbrev ImproperComparison := @proposition_5_5_5_i

theorem proposition_5_5_5_ii (h : Ray f a) (w : ∀ t ≥ a, |f t| ≤ g t)
    (n : ¬ ∃ L, HasTail f a L) : ¬ ∃ M, HasTail g a M := by
  rintro ⟨_,k⟩
  obtain ⟨L,t,_⟩ := proposition_5_5_5_i h w k
  exact n ⟨L,t⟩
abbrev ComparisonContrapositive := @proposition_5_5_5_ii

def LocalOn (f : ℝ → ℝ) (s : Set ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y → RI f x y
def Iterated (f : ℝ → ℝ) (s : Set ℝ) (l r : Filter ℝ) (L : ℝ) :=
  LocalOn f s ∧ ∃ g : ℝ → ℝ, (∀ x ∈ s, Tendsto (area f x) r (𝓝 (g x))) ∧ Tendsto g l (𝓝 L)
def definition_5_5_8 (f : ℝ → ℝ) (a b : ℝ) :=
  (Iterated f (Ioo a b) (𝓝[>] a) (𝓝[<] b), Iterated f univ atBot atTop,
    Iterated f (Ioi a) (𝓝[>] a) atTop, Iterated f (Iio b) atBot (𝓝[<] b))
abbrev TwoEndedImproperLimits := definition_5_5_8
abbrev Whole (f : ℝ → ℝ) := Iterated f univ atBot atTop
def ReverseWhole (f : ℝ → ℝ) (L : ℝ) :=
  LocalOn f univ ∧ ∃ g : ℝ → ℝ, (∀ y, Tendsto (fun x => area f x y) atBot (𝓝 (g y))) ∧
    Tendsto g atTop (𝓝 L)

theorem LocalOn.add (h : LocalOn f univ) (x y z : ℝ) :
    area f x z = area f x y + area f y z := by
  let l := min (min x y) z
  let r := max (max x y) z
  exact exercise_5_2_8 (h l trivial r trivial (by unfold l r; grind))
    (by unfold l r; exact ⟨by grind,by grind⟩)
    (by unfold l r; exact ⟨by grind,by grind⟩)
    (by unfold l r; exact ⟨by grind,by grind⟩)

theorem wholeSplit (h : LocalOn f univ) (a : ℝ) :
    Whole f L ↔ ∃ l r, HasHead f a l ∧ HasTail f a r ∧ l+r = L := by
  constructor
  · rintro ⟨_,g,k,t⟩
    have w (x : ℝ) : g x = area f x a + g a :=
      tendsto_nhds_unique (k x trivial) (((k a trivial).const_add _).congr'
        (Eventually.of_forall fun _ => (h.add _ _ _).symm))
    refine ⟨L-g a,g a,⟨fun x => h x trivial a trivial,(t.sub_const _).congr' ?_⟩,
      ⟨fun x => h a trivial x trivial,k a trivial⟩,sub_add_cancel _ _⟩
    exact Eventually.of_forall fun x => by dsimp only; rw [w x,add_sub_cancel_right]
  rintro ⟨l,r,i,j,rfl⟩
  exact ⟨h,fun x => area f x a+r,fun x _ =>
    (j.2.const_add _).congr' (Eventually.of_forall fun _ => (h.add _ _ _).symm),i.2.add_const r⟩

theorem proposition_5_5_10 (h : LocalOn f univ) (L : ℝ) :
    (Whole f L ↔ ReverseWhole f L) ∧
    (Whole f L → Tendsto (fun t => area f (-t) t) atTop (𝓝 L)) := by
  rw [wholeSplit h 0]
  constructor
  · constructor
    · rintro ⟨l,r,i,j,rfl⟩
      exact ⟨h,fun y => l+area f 0 y,fun y =>
        (i.2.add_const _).congr' (Eventually.of_forall fun _ => (h.add _ _ _).symm),j.2.const_add l⟩
    rintro ⟨_,g,k,t⟩
    have w (y : ℝ) : g y = g 0+area f 0 y :=
      tendsto_nhds_unique (k y) (((k 0).add_const _).congr'
        (Eventually.of_forall fun _ => (h.add _ _ _).symm))
    refine ⟨g 0,L-g 0,⟨fun x => h x trivial 0 trivial,k 0⟩,
      ⟨fun x => h 0 trivial x trivial,(t.sub_const _).congr' ?_⟩,by ring⟩
    exact Eventually.of_forall fun y => by dsimp only; rw [w y,add_sub_cancel_left]
  rintro ⟨l,r,i,j,rfl⟩
  exact ((i.2.comp tendsto_neg_atTop_atBot).add j.2).congr'
    (Eventually.of_forall fun t => (h.add (-t) 0 t).symm)
abbrev SwitchIndependentLimits := @proposition_5_5_10

end Lebl.BasicAnalysis1.Chapter05
