import Mathlib.Data.Set.Finite.Lattice
import Tao.Analysis1.Chapter11.StepLaws
import Mathlib.Data.EReal.Basic

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical
variable {I J : Set ℝ} {α f g h : ℝ → ℝ} {M x y t u ε : ℝ}

def definition_11_3_1 (I : Set ℝ) (f g : ℝ → ℝ) := ∀ x ∈ I, f x ≤ g x
abbrev Below := definition_11_3_1

theorem exercise_11_3_1 (a : Below I g f) :
    (Below I h g → Below I h f) ∧ (Below I f g → EqOn f g I) :=
  ⟨fun b x m => (b x m).trans (a x m),fun b x m => le_antisymm (b x m) (a x m)⟩
abbrev MajorizationIsOrder := @exercise_11_3_1

theorem exercise_11_3_2_add (a : Below I g f) (h : ℝ → ℝ) : Below I (g+h) (f+h) :=
  fun x m => add_le_add_left (a x m) _
abbrev TranslateMajorants := @exercise_11_3_2_add
theorem exercise_11_3_2_mul :
    ∃ f g h : ℝ → ℝ, Below (Icc 0 1) g f ∧ ¬ Below (Icc 0 1) (g*h) (f*h) := by
  refine ⟨fun _ => 1,fun _ => 0,fun _ => -1,fun _ _ => zero_le_one,fun k => ?_⟩
  have := k 0 (by norm_num); norm_num at this
abbrev NegativeMultiplierReverses := exercise_11_3_2_mul
theorem exercise_11_3_2_scalar :
    ∃ (f g : ℝ → ℝ) (c : ℝ), Below (Icc 0 1) g f ∧
      ¬ Below (Icc 0 1) (fun x => c*g x) (fun x => c*f x) := by
  refine ⟨fun _ => 1,fun _ => 0,-1,fun _ _ => zero_le_one,fun k => ?_⟩
  have := k 0 (by norm_num); norm_num at this
abbrev NegativeScalarReverses := exercise_11_3_2_scalar

def Bound (I : Set ℝ) (f : ℝ → ℝ) := ∃ M, ∀ x ∈ I, |f x| ≤ M
theorem Bound.sub (b : Bound I f) (s : J ⊆ I) : Bound J f :=
  ⟨_,fun x m => b.choose_spec x (s m)⟩
theorem Bound.pos (b : Bound I f) : ∃ M, 0 < M ∧ ∀ x ∈ I, |f x| ≤ M :=
  ⟨max 1 b.choose,zero_lt_one.trans_le (le_max_left _ _),
   fun x m => (b.choose_spec x m).trans (le_max_right _ _)⟩
theorem Bound.hi (b : Bound I f) : BddAbove (f '' I) := by
  refine ⟨b.choose,?_⟩
  rintro _ ⟨x,m,rfl⟩; exact (abs_le.mp (b.choose_spec x m)).2
theorem Bound.lo (b : Bound I f) : BddBelow (f '' I) := by
  refine ⟨-b.choose,?_⟩
  rintro _ ⟨x,m,rfl⟩; exact (abs_le.mp (b.choose_spec x m)).1

theorem PC.bound (h : PC I f) : Bound I f := by
  obtain ⟨P,p,v⟩ := h
  obtain ⟨M,t⟩ := (P.finite_toSet.image (fun J => |f (tag J)|)).bddAbove
  refine ⟨M,fun x m => ?_⟩
  obtain ⟨J,j,k⟩ := p.cover _ m
  obtain ⟨c,e⟩ := v J j
  exact t ⟨J,j,by dsimp only; rw [e _ (tag_mem ⟨x,k⟩),e x k]⟩

def minors (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :=
  {t | ∃ g, PC I g ∧ Below I g f ∧ pc α I g = t}
def majors (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :=
  {t | ∃ g, PC I g ∧ Below I f g ∧ pc α I g = t}
def lower (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) := sSup (minors α I f)
def upper (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) := sInf (majors α I f)
def p311_l42 (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) := (lower α I f, upper α I f)
abbrev StieltjesEnvelopes := p311_l42
def definition_11_3_2 := p311_l42 id
abbrev RiemannEnvelopes := definition_11_3_2

structure Has (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop where
  box : Box I
  pos : PositiveOn α I
  bound : Bound I f
  low : lower α I f = t
  high : upper α I f = t

def p311_l61 (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) := ∃ t, Has α I f t
abbrev StieltjesIntegrable := p311_l61
def definition_11_3_4 := StieltjesIntegrable id
abbrev RiemannIntegrable := definition_11_3_4
abbrev RI := Has id
theorem Has.unique (a : Has α I f x) (b : Has α I f y) : x = y := a.low.symm.trans b.low

theorem separated (w : PositiveOn α I) (a : x ∈ minors α I f) (b : y ∈ majors α I f) : x ≤ y := by
  obtain ⟨g,k,u,rfl⟩ := a
  obtain ⟨h,l,v,rfl⟩ := b
  exact pc_mono w k l (fun z m => (u z m).trans (v z m))

theorem inhabitedBounds (i : Box I) (b : Bound I f) (α : ℝ → ℝ) :
    (minors α I f).Nonempty ∧ (majors α I f).Nonempty :=
  ⟨⟨_,_,pcC i (-b.choose),fun x m => (abs_le.mp (b.choose_spec x m)).1,rfl⟩,
   ⟨_,_,pcC i b.choose,fun x m => (abs_le.mp (b.choose_spec x m)).2,rfl⟩⟩

theorem envelopes (i : Box I) (w : PositiveOn α I) (b : Bound I f) :
    IsLUB (minors α I f) (lower α I f) ∧ IsGLB (majors α I f) (upper α I f) ∧
    lower α I f ≤ upper α I f := by
  obtain ⟨⟨x,u⟩,⟨y,v⟩⟩ := inhabitedBounds i b α
  have l : IsLUB (minors α I f) (lower α I f) :=
    isLUB_csSup ⟨x,u⟩ ⟨y,fun _ m => separated w m v⟩
  have r : IsGLB (majors α I f) (upper α I f) :=
    isGLB_csInf ⟨y,v⟩ ⟨x,fun _ m => separated w u m⟩
  exact ⟨l,r,r.2 (fun _ n => l.2 (fun _ m => separated w m n))⟩

theorem pcC_eq (i : Box I) (α : ℝ → ℝ) (c : ℝ) : pc α I (fun _ => c) = c * inc α I :=
  pc_const i (fun _ _ => rfl) α

theorem lemma_11_3_3 (i : Box I) (h : ∀ x ∈ I, -M ≤ f x ∧ f x ≤ M) :
    -M * width I ≤ lower id I f ∧ lower id I f ≤ upper id I f ∧ upper id I f ≤ M * width I := by
  obtain ⟨l,r,e⟩ := envelopes i (positiveId I) (show Bound I f from ⟨M,fun x m => abs_le.mpr (h x m)⟩)
  exact ⟨l.1 ⟨_,pcC i (-M),fun x m => (h x m).1,pcC_eq i id _⟩,e,
    r.1 ⟨_,pcC i M,fun x m => (h x m).2,pcC_eq i id _⟩⟩
abbrev FiniteOrderedEnvelopes := @lemma_11_3_3

theorem remark_11_3_6 (h : ¬ Bound I f) : ¬ RiemannIntegrable I f :=
  fun ⟨_,k⟩ => h k.bound
abbrev ExcludeImproper := @remark_11_3_6

theorem Has.step (w : PositiveOn α I) (h : PC I f) : Has α I f (pc α I f) := by
  obtain ⟨l,r,e⟩ := envelopes h.box w h.bound
  have a : pc α I f ≤ lower α I f := l.1 ⟨_,h,fun _ _ => le_rfl,rfl⟩
  have b : upper α I f ≤ pc α I f := r.1 ⟨_,h,fun _ _ => le_rfl,rfl⟩
  exact ⟨h.box,w,h.bound,le_antisymm (e.trans b) a,le_antisymm b (a.trans e)⟩
theorem lemma_11_3_7 (h : PC I f) : RI I f (pc id I f) := Has.step (positiveId I) h
abbrev IntegrateSteps := @lemma_11_3_7
abbrev exercise_11_3_3 := @lemma_11_3_7
abbrev StepsSqueezeThemselves := @exercise_11_3_3

theorem Has.const (w : PositiveOn α I) (i : Box I) (e : ∀ x ∈ I, f x = t) :
    Has α I f (t * inc α I) := by
  rw [← pc_const i e]
  exact Has.step w (pcConst i ⟨_,e⟩)

theorem Has.zero (w : PositiveOn α I) (i : Box I) (e : ∀ x ∈ I, f x = 0) : Has α I f 0 := by
  simpa using Has.const w i e

theorem Has.small (w : PositiveOn α I) (h : I.Subsingleton) (f : ℝ → ℝ) : Has α I f 0 := by
  rcases I.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · exact Has.zero w boxEmpty (by simp)
  obtain rfl := h.eq_singleton_of_mem m
  simpa using Has.const w boxPt (f := f) (t := f x) (by simp)

theorem p295_l39 (h : I.Subsingleton) (f : ℝ → ℝ) : ConstantOn I f := by
  rcases I.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · exact ⟨0,by simp⟩
  exact ⟨f x,fun y n => congrArg f (h n m)⟩
abbrev DegenerateDomainConstant := @p295_l39

theorem remark_11_3_8 (h : I.Subsingleton) (f : ℝ → ℝ) : RI I f 0 :=
  Has.small (positiveId I) h f
abbrev DegenerateIntegral := @remark_11_3_8

structure Sandwich (I : Set ℝ) (f l r : ℝ → ℝ) : Prop where
  left : PC I l
  right : PC I r
  lo : Below I l f
  hi : Below I f r

variable {l r : ℝ → ℝ}
theorem Sandwich.bd (s : Sandwich I f l r) : Bound I f := by
  obtain ⟨A,u⟩ := s.left.bound
  obtain ⟨B,v⟩ := s.right.bound
  refine ⟨max A B,fun x m => abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg (le_max_left _ _)).trans ((abs_le.mp (u x m)).1.trans (s.lo x m))
  exact (s.hi x m).trans ((abs_le.mp (v x m)).2.trans (le_max_right _ _))

theorem Sandwich.order (s : Sandwich I f l r) (w : PositiveOn α I) :
    pc α I l ≤ lower α I f ∧ upper α I f ≤ pc α I r := by
  obtain ⟨a,b,_⟩ := envelopes s.left.box w s.bd
  exact ⟨a.1 ⟨_,s.left,s.lo,rfl⟩,b.1 ⟨_,s.right,s.hi,rfl⟩⟩

theorem Has.approx (h : Has α I f t) (d : 0 < ε) :
    ∃ l r, Sandwich I f l r ∧ t - ε < pc α I l ∧ pc α I r < t + ε := by
  obtain ⟨a,b⟩ := inhabitedBounds h.box h.bound α
  obtain ⟨_,⟨l,u,e,rfl⟩,p⟩ := exists_lt_of_lt_csSup a
    ((sub_lt_self t d).trans_eq h.low.symm)
  obtain ⟨_,⟨r,v,k,rfl⟩,q⟩ := exists_lt_of_csInf_lt b
    (h.high.trans_lt (lt_add_of_pos_right t d))
  exact ⟨l,r,⟨u,v,e,k⟩,p,q⟩

theorem closeOrder {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → x < y + ε) : x ≤ y := by
  by_contra! k
  have := h (x-y) (sub_pos.mpr k)
  linarith

theorem byApprox (w : PositiveOn α I)
    (h : ∀ ε : ℝ, 0 < ε → ∃ l r, Sandwich I f l r ∧ t-ε < pc α I l ∧ pc α I r < t+ε) :
    Has α I f t := by
  obtain ⟨l,r,s,_⟩ := h 1 one_pos
  have e := (envelopes s.left.box w s.bd).2.2
  have a : t ≤ lower α I f := by
    apply closeOrder; intro ε d
    obtain ⟨_,_,k,u,_⟩ := h ε d
    linarith [(k.order w).1]
  have b : upper α I f ≤ t := by
    apply closeOrder; intro ε d
    obtain ⟨_,_,k,_,v⟩ := h ε d
    exact (k.order w).2.trans_lt v
  exact ⟨s.left.box,w,s.bd,le_antisymm (e.trans b) a,le_antisymm b (a.trans e)⟩

theorem byGap (w : PositiveOn α I)
    (h : ∀ ε : ℝ, 0 < ε → ∃ l r, Sandwich I f l r ∧ pc α I r - pc α I l < ε) :
    Has α I f (lower α I f) := by
  obtain ⟨_,_,s,_⟩ := h 1 one_pos
  refine ⟨s.left.box,w,s.bd,rfl,le_antisymm (closeOrder ?_) (envelopes s.left.box w s.bd).2.2⟩
  intro ε d
  obtain ⟨_,_,k,u⟩ := h ε d
  linarith [(k.order w).1,(k.order w).2]

theorem Has.gap (h : Has α I f t) (d : 0 < ε) :
    ∃ l r, Sandwich I f l r ∧ pc α I r - pc α I l < ε := by
  obtain ⟨l,r,s,u,v⟩ := h.approx (half_pos d)
  exact ⟨l,r,s,by linarith⟩

theorem Has.mono (a : Has α I f t) (b : Has α I g u) (k : Below I f g) : t ≤ u := by
  rw [← a.low,← b.low]
  have l := (envelopes b.box b.pos b.bound).1
  apply (envelopes a.box a.pos a.bound).1.2
  rintro _ ⟨h,p,v,rfl⟩
  exact l.1 ⟨h,p,fun x m => (v x m).trans (k x m),rfl⟩

theorem Has.congr (a : Has α I f t) (k : EqOn f g I) : Has α I g t := by
  apply byApprox a.pos
  intro ε d
  obtain ⟨l,r,s,u,v⟩ := a.approx d
  exact ⟨l,r,⟨s.left,s.right,fun x m => (s.lo x m).trans_eq (k m),
    fun x m => (k m).symm.trans_le (s.hi x m)⟩,u,v⟩

end Tao.Analysis1.Chapter11
