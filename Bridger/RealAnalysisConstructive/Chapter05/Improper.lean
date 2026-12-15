import Bridger.RealAnalysisConstructive.Chapter05.Primitives

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology Chapter01 Chapter02 Chapter04

variable {f g F : ℝ → ℝ} {a b c d e L : ℝ} {S : Set ℝ} {l : Filter ℝ}

def definition_5_3_5 (f : ℝ → ℝ) (S : Set ℝ) := ¬ UC f S
abbrev ImproperOn := definition_5_3_5

def p194_l54 (f : ℝ → ℝ) (S : Set ℝ) := ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → UC f (Icc u v)
abbrev LocalUC := p194_l54

lemma localOfCont (s : OrdConnected S) (h : ContinuousOn f S) : LocalUC f S :=
  fun _ i _ j => ucSegment s h i j

lemma localRestrict {T : Set ℝ} (k : LocalUC f S) (r : T ⊆ S) : LocalUC f T :=
  fun _ i _ j => k (r i) (r j)

def Osc (F : ℝ → ℝ) (e : ℝ) (T : Set ℝ) :=
  ∀ x ∈ T, ∀ y ∈ T, |F x-F y| < e

def TailSmall (l : Filter ℝ) (F : ℝ → ℝ) :=
  ∀ e > 0, ∃ T ∈ l, Osc F e T

def definition_5_3_6_1 (f : ℝ → ℝ) (a : ℝ) :=
  ∀ e > 0, ∃ A, Osc (area f a) e (Ioi A ∩ Ici a)
abbrev CauchyAtInfinity := definition_5_3_6_1

def definition_5_3_6_2 (f : ℝ → ℝ) (a c : ℝ) :=
  ∀ e > 0, ∃ δ > 0, Osc (area f a) e (Ioo (c-δ) c ∩ Ico a c)
abbrev CauchyAtRightEnd := definition_5_3_6_2

def definition_5_3_6_3 (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ e > 0, ∃ B, ∀ u ∈ Ioi B ∩ Ici a, |area f a u-L| < e
abbrev LimitAtInfinity := definition_5_3_6_3

def definition_5_3_6_4 (f : ℝ → ℝ) (a c L : ℝ) :=
  ∀ e > 0, ∃ δ > 0, ∀ u ∈ Ioo (c-δ) c ∩ Ico a c, |area f a u-L| < e
abbrev LimitAtRightEnd := definition_5_3_6_4

abbrev Upper (f : ℝ → ℝ) (a L : ℝ) := Tendsto (area f a) atTop (𝓝 L)
abbrev Lower (f : ℝ → ℝ) (b L : ℝ) := Tendsto (fun x => area f x b) atBot (𝓝 L)
abbrev Ends (f : ℝ → ℝ) (a c L : ℝ) := Tendsto (area f a) (𝓝[<] c) (𝓝 L)
abbrev Starts (f : ℝ → ℝ) (c b L : ℝ) := Tendsto (fun x => area f x b) (𝓝[>] c) (𝓝 L)
abbrev Converges (l : Filter ℝ) (F : ℝ → ℝ) := ∃ L, Tendsto F l (𝓝 L)
abbrev AtRight (f : ℝ → ℝ) (a : ℝ) := ∃ L, Upper f a L
abbrev AtLeft (f : ℝ → ℝ) (b : ℝ) := ∃ L, Lower f b L

lemma oscBasis {p : ℝ → Prop} {T : ℝ → Set ℝ} (k : l.HasBasis p T) (i : S ∈ l) :
    TailSmall l F ↔ ∀ e > 0, ∃ x, p x ∧ Osc F e (T x ∩ S) := by
  constructor
  · intro h e q
    obtain ⟨U,u,t⟩ := h e q
    obtain ⟨x,v,w⟩ := k.mem_iff.mp u
    exact ⟨x,v,fun _ a _ b => t _ (w a.1) _ (w b.1)⟩
  · intro h e q
    obtain ⟨x,v,t⟩ := h e q
    exact ⟨_,inter_mem (k.mem_of_mem v) i,t⟩

lemma limitBasis {p : ℝ → Prop} {T : ℝ → Set ℝ} (k : l.HasBasis p T) (i : S ∈ l) :
    Tendsto F l (𝓝 L) ↔ ∀ e > 0, ∃ x, p x ∧ ∀ u ∈ T x ∩ S, |F u-L| < e := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq]
  constructor
  · intro h e q
    obtain ⟨x,v,w⟩ := k.eventually_iff.mp (h e q)
    exact ⟨x,v,fun _ a => w a.1⟩
  · intro h e q
    obtain ⟨x,v,t⟩ := h e q
    filter_upwards [k.mem_of_mem v,i] with u j w
    exact t u ⟨j,w⟩

lemma topCauchy : CauchyAtInfinity f a ↔ TailSmall atTop (area f a) := by
  rw [oscBasis atTop_basis_Ioi (Ici_mem_atTop a)]
  simp [CauchyAtInfinity,definition_5_3_6_1]

lemma topLimit : LimitAtInfinity f a L ↔ Upper f a L := by
  unfold Upper; rw [limitBasis atTop_basis_Ioi (Ici_mem_atTop a)]
  simp [LimitAtInfinity,definition_5_3_6_3]

lemma endCauchy (o : a < c) : CauchyAtRightEnd f a c ↔ TailSmall (𝓝[<] c) (area f a) := by
  rw [oscBasis (nhdsLT_basis c) (Ico_mem_nhdsLT o)]
  constructor
  · intro h e q
    obtain ⟨d,p,t⟩ := h e q
    exact ⟨c-d,sub_lt_self _ p,t⟩
  · intro h e q
    obtain ⟨x,r,t⟩ := h e q
    exact ⟨c-x,sub_pos.mpr r,by rwa [sub_sub_cancel]⟩

lemma endLimit (o : a < c) : LimitAtRightEnd f a c L ↔ Ends f a c L := by
  unfold Ends; rw [limitBasis (nhdsLT_basis c) (Ico_mem_nhdsLT o)]
  constructor
  · intro h e q
    obtain ⟨d,p,t⟩ := h e q
    exact ⟨c-d,sub_lt_self _ p,t⟩
  · intro h e q
    obtain ⟨x,r,t⟩ := h e q
    exact ⟨c-x,sub_pos.mpr r,by rwa [sub_sub_cancel]⟩

def p195_l32 (F : ℝ → ℝ) (l : Filter ℝ) : Set Panel :=
  {I | ∃ e > 0, ∃ T ∈ l, Osc F e T ∧ ∃ u ∈ T, I = (F u-e,F u+e)}
abbrev CutoffPanels := p195_l32

theorem p195_l34 [l.NeBot] (k : TailSmall l F) : Fine (CutoffPanels F l) := by
  intro e q
  obtain ⟨T,t,h⟩ := k (e/3) (by positivity)
  obtain ⟨x,i⟩ := Filter.nonempty_of_mem t
  exact ⟨_,⟨e/3,by positivity,T,t,h,x,i,rfl⟩,by simp only [span]; linarith⟩
abbrev CutoffFineness := @p195_l34

theorem p195_l35 [l.NeBot] : Coherent (CutoffPanels F l) := by
  rintro _ ⟨e,q,S,i,h,x,j,rfl⟩ _ ⟨d,r,T,k,u,y,w,rfl⟩
  obtain ⟨z,s,t⟩ := Filter.nonempty_of_mem (inter_mem i k)
  change F x-e ≤ F y+d
  linarith [(abs_lt.mp (h x j z s)).2,(abs_lt.mp (u z t y w)).2]
abbrev CutoffConsistency := @p195_l35

theorem p195_l40 [l.NeBot] (k : TailSmall l F) :
    ∃ X : Number, Tendsto F l (𝓝 (val X)) := by
  refine ⟨complete _ (p195_l34 k) p195_l35,Metric.tendsto_nhds.mpr ?_⟩
  intro e q
  obtain ⟨T,t,h⟩ := k _ (half_pos q)
  filter_upwards [t] with x i
  obtain ⟨u,v⟩ := commonValue (p195_l34 k) p195_l35 (F x-e/2,F x+e/2)
    ⟨e/2,half_pos q,T,t,h,x,i,rfl⟩
  rw [Real.dist_eq]
  apply abs_lt.mpr; constructor <;> dsimp at * <;> linarith
abbrev CutoffCompletion := @p195_l40

lemma smallIff [l.NeBot] : TailSmall l F ↔ Converges l F := by
  constructor
  · intro h; obtain ⟨X,t⟩ := p195_l40 h; exact ⟨_,t⟩
  · rintro ⟨x,t⟩ e p
    refine ⟨{y | dist (F y) x < e/2},Metric.tendsto_nhds.mp t _ (half_pos p),?_⟩
    intro u i v j
    rw [← Real.dist_eq]
    exact (dist_triangle_right _ _ x).trans_lt (by
      change dist (F u) x < e/2 at i
      change dist (F v) x < e/2 at j
      linarith)

theorem proposition_5_3_8_infinite :
    CauchyAtInfinity f a ↔ ∃ L, LimitAtInfinity f a L := by
  simp only [topCauchy,topLimit]; exact smallIff
abbrev InfiniteCutoffCriterion := @proposition_5_3_8_infinite

theorem proposition_5_3_8_finite (o : a < c) :
    CauchyAtRightEnd f a c ↔ ∃ L, LimitAtRightEnd f a c L := by
  simp only [endCauchy o,endLimit o]; exact smallIff
abbrev FiniteCutoffCriterion := @proposition_5_3_8_finite

theorem remark_5_3_7_infinite :
    (∀ e > 0, ∃ A, Osc (fun x => area f x b) e (Iio A ∩ Iic b)) ↔
    ∃ L, ∀ e > 0, ∃ B, ∀ u ∈ Iio B ∩ Iic b, |area f u b-L| < e := by
  have t := smallIff (l := atBot) (F := fun x => area f x b)
  simp only [Converges,oscBasis atBot_basis_Iio (Iic_mem_atBot b),
    limitBasis atBot_basis_Iio (Iic_mem_atBot b),true_and] at t
  exact t
abbrev NegativeInfinityCriterion := @remark_5_3_7_infinite

theorem remark_5_3_7_finite (o : c < b) :
    (∀ e > 0, ∃ d > 0, Osc (fun x => area f x b) e (Ioo c (c+d) ∩ Ioc c b)) ↔
    ∃ L, Starts f c b L := by
  rw [← show Converges (𝓝[>] c) (fun x => area f x b) = (∃ L, Starts f c b L) from rfl,
    ← smallIff,oscBasis (nhdsGT_basis c) (Ioc_mem_nhdsGT o)]
  constructor
  · intro h e p
    obtain ⟨d,q,t⟩ := h e p
    exact ⟨_,lt_add_of_pos_right c q,t⟩
  · intro h e p
    obtain ⟨y,q,t⟩ := h e p
    exact ⟨y-c,sub_pos.mpr q,by rwa [add_sub_cancel]⟩
abbrev LowerEndpointCriterion := @remark_5_3_7_finite

theorem exercise_5_3_1 (o : c < b) :
    Starts f c b L ↔ ∀ e > 0, ∃ d > 0, ∀ u ∈ Ioo c (c+d) ∩ Ioc c b,
      |area f u b-L| < e := by
  unfold Starts
  rw [limitBasis (nhdsGT_basis c) (Ioc_mem_nhdsGT o)]
  constructor
  · intro h e p
    obtain ⟨y,q,t⟩ := h e p
    exact ⟨y-c,sub_pos.mpr q,by rwa [add_sub_cancel]⟩
  · intro h e p
    obtain ⟨d,q,t⟩ := h e p
    exact ⟨_,lt_add_of_pos_right c q,t⟩
abbrev LowerEndpointValue := @exercise_5_3_1

theorem notation_5_3_9 [l.NeBot] (k : TailSmall l F) : ∃! L, Tendsto F l (𝓝 L) := by
  obtain ⟨L,t⟩ := smallIff.mp k
  exact ⟨L,t,fun _ u => tendsto_nhds_unique u t⟩
abbrev UniqueImproperValue := @notation_5_3_9

def definition_5_3_10 (l : Filter ℝ) (F : ℝ → ℝ) :=
  Tendsto F l atBot ∨ Tendsto F l atTop
abbrev Diverges := definition_5_3_10

end
end Bridger.RealAnalysisConstructive.Chapter05
