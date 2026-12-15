import Bartle.RealAnalysis.Chapter05.FinePartitions
import Bartle.RealAnalysis.Chapter05.DenseBranches
import Mathlib.Algebra.Ring.GeomSum

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology

variable {a b c d e u v x L K : ℝ} {P Q : Panels} {f g : ℝ → ℝ}

abbrev p206_l46 := Chapter05.Chain
abbrev figure_7_1_1 := @Chapter05.p157_l27
abbrev figure_7_1_2 := @Chapter05.panelIn

def mesh : Panels → ℝ
  | [] => 0
  | I :: T => max (I.r-I.l) (mesh T)

theorem mpos (P : Panels) : 0 ≤ mesh P := by
  induction P with
  | nil => exact le_rfl
  | cons I P ih => exact le_max_of_le_right ih

theorem mappend (P Q : Panels) : mesh (P ++ Q) = max (mesh P) (mesh Q) := by
  induction P with
  | nil => simp [mesh,max_eq_right (mpos Q)]
  | cons i p ih => simp [mesh,ih,max_assoc]

theorem width {I : Panel} (h : I ∈ P) : I.r-I.l ≤ mesh P := by
  induction P with
  | nil => simp at h
  | cons J T ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    exact le_max_of_le_right (ih h)

theorem p207_l10 (p : Chain a b P) : ∃ I ∈ P, I.r-I.l = mesh P := by
  induction p with
  | single h _ => simp [mesh,max_eq_left (sub_nonneg.mpr h.le)]
  | @join a b c P Q p q l r =>
    obtain ⟨i,hi,e⟩ := l
    obtain ⟨j,hj,f⟩ := r
    rw [mappend]
    rcases le_total (mesh P) (mesh Q) with h|h
    · exact ⟨j,List.mem_append_right _ hj,by rwa [max_eq_right h]⟩
    exact ⟨i,List.mem_append_left _ hi,by rwa [max_eq_left h]⟩

theorem small (h : a < b) (hd : 0 < d) : ∃ P, Chain a b P ∧ mesh P < d := by
  obtain ⟨P,p,hp⟩ := theorem_5_5_5 h (δ := fun _ => d/3) (fun _ _ => by dsimp; positivity)
  obtain ⟨I,i,E⟩ := p207_l10 p
  have w := (figure_5_5_1 (panelIn p I i).1.le).2 (hp I i)
  exact ⟨P,p,by linarith⟩

def retag (T : Panel → ℝ) (P : Panels) := P.map fun I => {I with tag := T I}

theorem retagged (p : Chain a b P) (T : Panel → ℝ) (h : ∀ I ∈ P, T I ∈ I.span) :
    Chain a b (retag T P) ∧ mesh (retag T P) = mesh P := by
  induction p with
  | single l e => exact ⟨.single l (h _ List.mem_cons_self),rfl⟩
  | join p q l r =>
    obtain ⟨u,v⟩ := l (fun I i => h I (List.mem_append_left _ i))
    obtain ⟨s,t⟩ := r (fun I i => h I (List.mem_append_right _ i))
    simp only [retag,List.map_append,mappend] at *
    exact ⟨.join u s,by rw [v,t]⟩

theorem p207_l21 (p : Chain a b P) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let T := fun I : Panel => I.l + t*(I.r-I.l)
    Chain a b (retag T P) ∧ mesh (retag T P) = mesh P := by
  apply retagged p
  intro I i
  have w := (panelIn p I i).1
  constructor <;> nlinarith [ht.1,ht.2]

theorem p207_l23 (l : a < c) (r : c < b) :
    Chain a b [⟨a,c,c⟩,⟨c,b,c⟩] :=
  .join (.single l (right_mem_Icc.mpr l.le)) (.single r (left_mem_Icc.mpr r.le))

theorem p207_l24 (p : Chain a b P) :
    {Q | Chain a b Q ∧ Q.map (fun I => (I.l,I.r)) = P.map (fun I => (I.l,I.r))}.Infinite := by
  let R := fun t => retag (fun I => I.l+t*(I.r-I.l)) P
  have H : InjOn R (Icc 0 1) := by
    intro x _ y _ e
    obtain ⟨I,i,_⟩ := p207_l10 p
    have w := (panelIn p I i).1
    have he := (List.map_inj_left.mp e) I i
    have E := congrArg Panel.tag he
    dsimp at E
    exact mul_right_cancel₀ (sub_pos.mpr w).ne' (add_left_cancel E)
  exact ((Set.infinite_image_iff H).mpr (Set.Icc_infinite zero_lt_one)).mono (by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(p207_l21 p t ht).1,by simp [R,retag,Function.comp_def]⟩)

def S (f : ℝ → ℝ) (P : Panels) := (P.map fun I => f I.tag * (I.r-I.l)).sum

def p206_l08 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) (L : E) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ P, Chain a b P → mesh P < δ →
    ‖(P.map fun I => (I.r-I.l) • f I.tag).sum - L‖ < ε

def HasR (f : ℝ → ℝ) (a b L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ P, Chain a b P → mesh P < δ → |S f P-L| < ε
abbrev R (f : ℝ → ℝ) (a b : ℝ) := ∃ L, HasR f a b L
abbrev definition_7_1_1 := R
abbrev Bnd (f : ℝ → ℝ) (a b : ℝ) := ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, |f x| ≤ M

theorem vectorReal : p206_l08 f a b L ↔ HasR f a b L := by
  simp [p206_l08,HasR,S,Real.norm_eq_abs,smul_eq_mul,mul_comm]

@[simp] theorem sAppend (f : ℝ → ℝ) (P Q : Panels) : S f (P ++ Q) = S f P + S f Q := by
  simp [S]
@[simp] theorem sOne (f : ℝ → ℝ) (I : Panel) : S f [I] = f I.tag*(I.r-I.l) := by simp [S]

theorem figure_7_1_3 (p : Chain a b P) (hf : ∀ t ∈ Icc a b, 0 < f t) :
    S f P = (P.map fun I => |I.r-I.l| * |f I.tag|).sum := by
  unfold S
  congr 1
  apply List.map_congr_left
  intro I i
  rw [abs_of_pos (hf _ (tagIn p i)),abs_of_pos (sub_pos.mpr (panelIn p I i).1),mul_comm]

theorem p208_l17 :
    ∃ P Q, Chain 0 1 P ∧ Chain 0 1 Q ∧ mesh P = mesh Q ∧ S id P ≠ S id Q :=
  ⟨[⟨0,1,0⟩],[⟨0,1,1⟩],.single zero_lt_one (by simp),.single zero_lt_one (by simp),
    rfl,by norm_num⟩

theorem sConst (p : Chain a b P) (k : ℝ) : S (fun _ => k) P = k*(b-a) := by
  induction p with
  | single _ _ => simp
  | join _ _ l r => rw [sAppend,l,r]; ring

theorem example_7_1_3_a (k a b : ℝ) : HasR (fun _ => k) a b (k*(b-a)) :=
  fun _ he => ⟨1,zero_lt_one,fun _ p _ => by simpa [sConst p] using he⟩

theorem sMono (p : Chain a b P) (h : ∀ I ∈ P, f I.tag ≤ g I.tag) : S f P ≤ S g P := by
  induction p with
  | single l _ => simp only [sOne]; exact mul_le_mul_of_nonneg_right (h _ List.mem_cons_self) (sub_nonneg.mpr l.le)
  | join _ _ l r =>
    rw [sAppend,sAppend]
    exact add_le_add (l fun _ i => h _ (List.mem_append_left _ i)) (r fun _ i => h _ (List.mem_append_right _ i))

theorem sScale (k : ℝ) (f : ℝ → ℝ) (P : Panels) :
    S (fun x => k*f x) P = k*S f P := by
  induction P <;> simp_all [S,mul_add,mul_assoc]
theorem sAdd (f g : ℝ → ℝ) (P : Panels) : S (fun x => f x+g x) P = S f P+S g P := by
  induction P <;> simp_all [S,add_mul] <;> ring

theorem theorem_7_1_4_a (h : HasR f a b L) (k : ℝ) : HasR (fun x => k*f x) a b (k*L) := by
  intro ε he
  obtain ⟨δ,hd,H⟩ := h (ε/(|k|+1)) (by positivity)
  refine ⟨δ,hd,fun P p m => ?_⟩
  rw [sScale,← mul_sub,abs_mul]
  nlinarith [(lt_div_iff₀ (by positivity)).mp (H P p m),abs_nonneg (S f P-L)]

theorem p211_l41 (h : HasR f a b L) (k : HasR g a b K) (he : 0 < e) :
    ∃ d > 0, ∀ P, Chain a b P → mesh P < d → |S f P-L| < e/2 ∧ |S g P-K| < e/2 := by
  obtain ⟨u,hu,H⟩ := h (e/2) (by positivity)
  obtain ⟨v,hv,G⟩ := k (e/2) (by positivity)
  exact ⟨min u v,lt_min hu hv,fun P p m => ⟨H P p (lt_min_iff.mp m).1,G P p (lt_min_iff.mp m).2⟩⟩

theorem theorem_7_1_4_b (h : HasR f a b L) (k : HasR g a b K) :
    HasR (fun x => f x+g x) a b (L+K) := by
  intro ε he
  obtain ⟨δ,hd,H⟩ := p211_l41 h k he
  refine ⟨δ,hd,fun P p m => ?_⟩
  obtain ⟨u,v⟩ := H P p m
  rw [sAdd,abs_lt]; constructor <;> linarith [abs_lt.mp u,abs_lt.mp v]

theorem theorem_7_1_4_c (l : a < b) (h : HasR f a b L) (k : HasR g a b K)
    (o : ∀ x ∈ Icc a b, f x ≤ g x) : L ≤ K := by
  by_contra! hlt
  obtain ⟨d,hd,D⟩ := p211_l41 h k (sub_pos.mpr hlt)
  obtain ⟨P,p,m⟩ := small l hd
  obtain ⟨u,v⟩ := D P p m
  linarith [(abs_lt.mp u).1,(abs_lt.mp v).2,sMono p (fun I i => o _ (tagIn p i))]

theorem theorem_7_1_2 (l : a < b) (h : HasR f a b L) (k : HasR f a b K) : L = K :=
  le_antisymm (theorem_7_1_4_c l h k fun _ _ => le_rfl) (theorem_7_1_4_c l k h fun _ _ => le_rfl)

theorem HasR.congr (h : HasR f a b L) (w : EqOn f g (Icc a b)) : HasR g a b L := by
  intro ε he
  obtain ⟨d,hd,H⟩ := h ε he
  refine ⟨d,hd,fun P p m => ?_⟩
  have E : S f P = S g P := le_antisymm (sMono p fun _ i => (w (tagIn p i)).le)
    (sMono p fun _ i => (w (tagIn p i)).ge)
  rw [← E]; exact H P p m

theorem HasR.sub (h : HasR f a b L) (k : HasR g a b K) :
    HasR (fun x => f x-g x) a b (L-K) := by
  simpa [sub_eq_add_neg] using theorem_7_1_4_b h (theorem_7_1_4_a k (-1))

theorem boundedOnChain (p : Chain a b P) (m : mesh P < d)
    (H : ∃ C, ∀ Q, Chain a b Q → mesh Q < d → |S f Q| ≤ C) : Bnd f a b := by
  induction p with
  | @single a b t l ht =>
    obtain ⟨C,h⟩ := H
    refine ⟨(|C|+1)/(b-a),div_pos (by positivity) (by linarith),fun x hx => (le_div_iff₀ (by linarith)).2 ?_⟩
    have u := h _ (.single l hx) m
    simp only [sOne,abs_mul,abs_of_pos (sub_pos.mpr l)] at u
    linarith [le_abs_self C]
  | @join a b c P Q p q l r =>
    rw [mappend,max_lt_iff] at m
    obtain ⟨C,h⟩ := H
    obtain ⟨M,hm,A⟩ := l m.1 ⟨C+|S f Q|,fun T t ht => by
      have U := h _ (.join t q) (by rw [mappend]; exact max_lt ht m.2)
      rw [sAppend,abs_le] at U
      rw [abs_le]; constructor <;> linarith [U.1,U.2,le_abs_self (S f Q),neg_le_abs (S f Q)]⟩
    obtain ⟨N,hn,B⟩ := r m.2 ⟨C+|S f P|,fun T t ht => by
      have U := h _ (.join p t) (by rw [mappend]; exact max_lt m.1 ht)
      rw [sAppend,abs_le] at U
      rw [abs_le]; constructor <;> linarith [U.1,U.2,le_abs_self (S f P),neg_le_abs (S f P)]⟩
    refine ⟨max M N,lt_max_of_lt_left hm,fun x hx => ?_⟩
    rcases le_total x c with z|z
    · exact le_max_of_le_left (A x ⟨hx.1,z⟩)
    exact le_max_of_le_right (B x ⟨z,hx.2⟩)

theorem theorem_7_1_5 (l : a < b) (h : R f a b) : Bnd f a b := by
  obtain ⟨L,u⟩ := h
  obtain ⟨d,hd,H⟩ := u 1 zero_lt_one
  obtain ⟨P,p,m⟩ := small l hd
  apply boundedOnChain p m
  refine ⟨|L|+1,fun Q q s => ?_⟩
  linarith [abs_sub_abs_le_abs_sub (S f Q) L,H Q q s]

abbrev VectorMeshLimit := @p206_l08
abbrev StrictCutPartition := @p206_l46
abbrev OrderedPanelCover := @figure_7_1_1
abbrev PartitionNorm := @mesh
abbrev WidestCell := @p207_l10
abbrev TagsInsideCells := @figure_7_1_2
abbrev FractionalTags := @p207_l21
abbrev RepeatedCutTag := @p207_l23
abbrev InfinitelyManyTaggings := @p207_l24
abbrev RiemannSum := @S
abbrev RectangleAreas := @figure_7_1_3
abbrev TaggedSumLimit := @HasR
abbrev RiemannIntegrable := @definition_7_1_1
abbrev SumNotDeterminedByMesh := @p208_l17
abbrev UniqueRiemannValue := @theorem_7_1_2
abbrev ConstantIntegral := @example_7_1_3_a
abbrev ScaleIntegral := @theorem_7_1_4_a
abbrev AddIntegrals := @theorem_7_1_4_b
abbrev OrderIntegrals := @theorem_7_1_4_c
abbrev ScaleTaggedSums := @sScale
abbrev AddTaggedSums := @sAdd
abbrev CompareTaggedSums := @sMono
abbrev CommonMeshThreshold := @p211_l41
abbrev RiemannBounded := @theorem_7_1_5

end
end Bartle.RealAnalysis.Chapter07
