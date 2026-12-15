import Tao.Analysis1.Chapter11.Partitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Indicator

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical

variable {I J K : Set ℝ} {P Q : Finset (Set ℝ)} {α f g : ℝ → ℝ} {c : ℝ}

def definition_11_2_1 (I : Set ℝ) (f : ℝ → ℝ) := ∃ c, ∀ x ∈ I, f x = c
abbrev ConstantOn := definition_11_2_1

theorem remark_11_2_2 (f : ℝ → ℝ) :
    (I.Nonempty → ∀ c d, (∀ x ∈ I, f x = c) → (∀ x ∈ I, f x = d) → c = d) ∧
    ∀ c, ∀ x ∈ (∅ : Set ℝ), f x = c :=
  ⟨fun ⟨x,m⟩ _ _ l r => (l x m).symm.trans (r x m),fun _ _ h => h.elim⟩
abbrev ConstantValueUniqueness := @remark_11_2_2

def definition_11_2_3 (P : Finset (Set ℝ)) (f : ℝ → ℝ) := ∀ J ∈ P, ConstantOn J f
abbrev Flat := definition_11_2_3
def definition_11_2_5 (I : Set ℝ) (f : ℝ → ℝ) := ∃ P, Part I P ∧ Flat P f
abbrev PC := definition_11_2_5
abbrev PiecewiseConstant := definition_11_2_5

theorem PC.box (h : PC I f) : Box I := h.choose_spec.1.base
theorem pcConst (i : Box I) (h : ConstantOn I f) : PC I f :=
  ⟨_,Part.one i,by simpa [Flat,definition_11_2_3] using h⟩
theorem pcC (i : Box I) (c : ℝ) : PC I (fun _ => c) := pcConst i ⟨c,fun _ _ => rfl⟩

theorem lemma_11_2_7 (h : Flat P f) (r : Finer Q P) : Flat Q f := by
  intro J j
  obtain ⟨K,k,s⟩ := r J j
  obtain ⟨c,e⟩ := h K k
  exact ⟨c,fun x m => e x (s m)⟩
abbrev RefinementPreservesConstancy := @lemma_11_2_7
abbrev exercise_11_2_1 := @lemma_11_2_7
abbrev InheritCellConstants := @exercise_11_2_1

theorem PC.restrict (h : PC I f) (j : Box J) (s : J ⊆ I) : PC J f := by
  obtain ⟨P,p,u⟩ := h
  refine ⟨_,p.clip j s,lemma_11_2_7 u ?_⟩
  intro K k
  obtain ⟨L,l,rfl⟩ := Finset.mem_image.mp k
  exact ⟨L,l,inter_subset_left⟩

theorem exercise_11_2_2_hint (h : PC I f) (k : PC I g) :
    ∃ P, Part I P ∧ Flat P f ∧ Flat P g := by
  obtain ⟨P,p,u⟩ := h
  obtain ⟨Q,q,v⟩ := k
  obtain ⟨t,a,b⟩ := lemma_11_1_18 p q
  exact ⟨_,t,lemma_11_2_7 u a,lemma_11_2_7 v b⟩
abbrev SimultaneousStepPartition := @exercise_11_2_2_hint

theorem Flat.op (u : Flat P f) (v : Flat P g) (F : ℝ → ℝ → ℝ) :
    Flat P (fun x => F (f x) (g x)) := by
  intro J j
  obtain ⟨c,h⟩ := u J j
  obtain ⟨d,k⟩ := v J j
  exact ⟨F c d,fun x m => by dsimp only; rw [h x m,k x m]⟩

theorem PC.op (h : PC I f) (k : PC I g) (F : ℝ → ℝ → ℝ) :
    PC I (fun x => F (f x) (g x)) := by
  obtain ⟨P,p,u,v⟩ := exercise_11_2_2_hint h k
  exact ⟨P,p,u.op v F⟩

theorem lemma_11_2_8 (h : PC I f) (k : PC I g) :
    PC I (f+g) ∧ PC I (f-g) ∧ PC I (fun x => max (f x) (g x)) ∧ PC I (f*g) ∧
    ((∀ x ∈ I, g x ≠ 0) → PC I (f/g)) :=
  ⟨h.op k (·+·),h.op k (·-·),h.op k max,h.op k (·*·),fun _ => h.op k (·/·)⟩
abbrev StepAlgebra := @lemma_11_2_8
abbrev exercise_11_2_2 := @lemma_11_2_8
abbrev StepAlgebraProof := @exercise_11_2_2

def tag (J : Set ℝ) : ℝ := if h : J.Nonempty then h.some else 0
theorem tag_mem (h : J.Nonempty) : tag J ∈ J := by simp [tag,h,h.some_mem]

def definition_11_8_5 (α : ℝ → ℝ) (P : Finset (Set ℝ)) (f : ℝ → ℝ) :=
  ∑ J ∈ P, f (tag J) * inc α J
abbrev total := definition_11_8_5
abbrev PartitionStieltjesTotal := definition_11_8_5
def definition_11_2_9 := total id
abbrev StepPartitionIntegral := definition_11_2_9

theorem cellValue (α : ℝ → ℝ) (h : ∀ x ∈ J, f x = c) : f (tag J) * inc α J = c * inc α J := by
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  rw [h _ (tag_mem n)]

theorem remark_11_2_10 (d : Set ℝ → ℝ) (h : ∀ J ∈ P, ∀ x ∈ J, f x = d J) :
    total id P f = ∑ J ∈ P, d J * width J :=
  Finset.sum_congr rfl fun J j => cellValue id (h J j)
abbrev ArbitraryEmptyValue := @remark_11_2_10

theorem remark_11_2_11 (h : c < 0) (k : 0 < width J) : c * width J < 0 :=
  mul_neg_of_neg_of_pos h k
abbrev NegativeRectangle := @remark_11_2_11

theorem Part.sumClip (p : Part I P) (J : Set ℝ) (F : Set ℝ → ℝ) (z : F ∅ = 0) :
    ∑ K ∈ P.image (fun K => K ∩ J), F K = ∑ K ∈ P, F (K ∩ J) := by
  apply Finset.sum_image_of_pairwise_eq_zero
  intro A a B b d e
  rcases (A ∩ J).eq_empty_or_nonempty with t|⟨x,h⟩
  · rw [t]; exact z
  exact (d (p.unique A a B b x h.1 (show x ∈ B ∩ J from e ▸ h).1)).elim

theorem splitTotal (p : Part I P) (q : Part I Q) (u : Flat P f) (α : ℝ → ℝ) :
    total α P f = ∑ J ∈ P, ∑ K ∈ Q, f (tag (J ∩ K)) * inc α (J ∩ K) := by
  apply Finset.sum_congr rfl
  intro J j
  obtain ⟨c,e⟩ := u J j
  rw [cellValue α e,lemma_11_8_4 (q.clip (p.cell J j) (p.sub J j)) α,
    q.sumClip J (inc α) (inc_empty α),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K k
  rw [inter_comm K J]
  exact (cellValue α (fun x (h : x ∈ J ∩ K) => e x h.1)).symm

theorem exercise_11_8_2 (p : Part I P) (q : Part I Q) (u : Flat P f) (v : Flat Q f)
    (α : ℝ → ℝ) : total α P f = total α Q f := by
  rw [splitTotal p q u,splitTotal q p v,Finset.sum_comm]
  exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => by rw [inter_comm J K]
abbrev StepStieltjesIndependence := @exercise_11_8_2

theorem exercise_11_2_3_hint (p : Part I P) (q : Part I Q) (u : Flat P f) (v : Flat Q f) :
    total id P f = total id (Common P Q) f ∧ total id Q f = total id (Common P Q) f := by
  obtain ⟨r,a,b⟩ := lemma_11_1_18 p q
  exact ⟨exercise_11_8_2 p r u (lemma_11_2_7 u a) id,exercise_11_8_2 q r v (lemma_11_2_7 v b) id⟩
abbrev CompareBothToCommon := @exercise_11_2_3_hint

theorem proposition_11_2_13 (p : Part I P) (q : Part I Q) (u : Flat P f) (v : Flat Q f) :
    total id P f = total id Q f := by
  obtain ⟨l,r⟩ := exercise_11_2_3_hint p q u v
  exact l.trans r.symm
abbrev PartitionIndependence := @proposition_11_2_13
abbrev exercise_11_2_3 := @proposition_11_2_13
abbrev StepIndependenceProof := @exercise_11_2_3

def p311_l18 (α : ℝ → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :=
  if h : PC I f then total α h.choose f else 0
abbrev pc := p311_l18
abbrev StepStieltjesIntegral := p311_l18
def definition_11_2_14 := pc id
abbrev StepIntegral := definition_11_2_14

theorem pc_eq (p : Part I P) (h : Flat P f) (α : ℝ → ℝ) : pc α I f = total α P f := by
  have t : PC I f := ⟨_,p,h⟩
  unfold pc p311_l18
  rw [dif_pos t]
  exact exercise_11_8_2 t.choose_spec.1 p t.choose_spec.2 h α

theorem pc_const (i : Box I) (h : ∀ x ∈ I, f x = c) (α : ℝ → ℝ) : pc α I f = c * inc α I := by
  have u : Flat {I} f := by simpa [Flat,definition_11_2_3] using (show ConstantOn I f from ⟨c,h⟩)
  rw [pc_eq (Part.one i) u]
  simpa [total,definition_11_8_5] using cellValue α h

def PositiveOn (α : ℝ → ℝ) (I : Set ℝ) := ∀ J, Box J → J ⊆ I → 0 ≤ inc α J
theorem PositiveOn.sub (h : PositiveOn α I) (s : J ⊆ I) : PositiveOn α J :=
  fun K k t => h K k (t.trans s)

theorem p311_l33 (h : MonotoneOn α (Icc (sInf I) (sSup I))) (i : Box I) : PositiveOn α I := by
  intro J j s
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  have l := csInf_le_csInf i.lo n s
  have r := csSup_le_csSup i.hi n s
  have d := csInf_le_csSup n j.lo j.hi
  exact sub_nonneg.mpr (h ⟨l,d.trans r⟩ ⟨l.trans d,r⟩ d)
abbrev IncreasingIncrementsNonnegative := @p311_l33

theorem p311_l33_iff (i : Box I) :
    PositiveOn α I ↔ MonotoneOn α (Icc (sInf I) (sSup I)) := by
  refine ⟨fun w x m y n l => ?_,fun h => p311_l33 h i⟩
  rcases I.eq_empty_or_nonempty with rfl|t
  · have e : x = y := by simp at m n; exact m.trans n.symm
    exact (congrArg α e).le
  have e := exercise_11_1_1_hint i t
  have s : Ioo x y ⊆ I := fun z k => e.2.1 ⟨m.1.trans_lt k.1,k.2.trans_le n.2⟩
  have r := w _ boxOO s
  rwa [(edgeOO l).value,sub_nonneg] at r
abbrev PositiveIncrementsIffIncreasingOnHull := @p311_l33_iff

theorem positiveId (I : Set ℝ) : PositiveOn id I := by
  intro J j s
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  exact sub_nonneg.mpr (csInf_le_csSup n j.lo j.hi)

theorem pc_mono (w : PositiveOn α I) (h : PC I f) (k : PC I g) (e : ∀ x ∈ I, f x ≤ g x) :
    pc α I f ≤ pc α I g := by
  obtain ⟨P,p,u,v⟩ := exercise_11_2_2_hint h k
  rw [pc_eq p u,pc_eq p v]
  apply Finset.sum_le_sum
  intro J j
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  exact mul_le_mul_of_nonneg_right (e _ (p.sub J j (tag_mem n))) (w J (p.cell J j) (p.sub J j))

theorem pc_add (h : PC I f) (k : PC I g) (α : ℝ → ℝ) :
    pc α I (f+g) = pc α I f + pc α I g := by
  obtain ⟨P,p,u,v⟩ := exercise_11_2_2_hint h k
  rw [pc_eq p (show Flat P (f+g) from u.op v (·+·)),pc_eq p u,pc_eq p v]
  simp [total,definition_11_8_5,add_mul,Finset.sum_add_distrib]

theorem pc_scale (h : PC I f) (α : ℝ → ℝ) (c : ℝ) :
    pc α I (fun x => c*f x) = c * pc α I f := by
  obtain ⟨P,p,u⟩ := h
  rw [pc_eq p (u.op u fun x _ => c*x),pc_eq p u]
  simp [total,definition_11_8_5,mul_assoc,Finset.mul_sum]

theorem pc_sub (h : PC I f) (k : PC I g) (α : ℝ → ℝ) :
    pc α I (f-g) = pc α I f - pc α I g := by
  obtain ⟨P,p,u,v⟩ := exercise_11_2_2_hint h k
  rw [pc_eq p (show Flat P (f-g) from u.op v (·-·)),pc_eq p u,pc_eq p v]
  simp [total,definition_11_8_5,sub_mul,Finset.sum_sub_distrib]

theorem pc_sum (p : Part I P) (h : PC I f) (α : ℝ → ℝ) :
    pc α I f = ∑ J ∈ P, pc α J f := by
  obtain ⟨Q,q,v⟩ := h
  rw [pc_eq q v,splitTotal q p v,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J j
  have u : Flat (Q.image fun K => K ∩ J) f := by
    apply lemma_11_2_7 v
    intro L l
    obtain ⟨K,k,rfl⟩ := Finset.mem_image.mp l
    exact ⟨K,k,inter_subset_left⟩
  rw [pc_eq (q.clip (p.cell J j) (p.sub J j)) u]
  exact (q.sumClip J (fun L => f (tag L)*inc α L) (by simp)).symm

theorem pc_pair (p : Part I {J,K}) (d : Disjoint J K) (h : PC I f) (α : ℝ → ℝ) :
    pc α I f = pc α J f + pc α K f := by
  rw [pc_sum p h α]
  by_cases e : J = K
  · subst K; rw [disjoint_self] at d; subst J
    have z := pc_const (f := f) (c := 0) boxEmpty (by simp) α
    simp [z]
  simp [e]

theorem PC.join (h : PC J f) (k : PC K f) (i : Box I) (s : J ∪ K = I)
    (d : Disjoint J K) : PC I f := by
  obtain ⟨P,p,u⟩ := h
  obtain ⟨Q,q,v⟩ := k
  exact ⟨_,p.union q i s d,fun L l => (Finset.mem_union.mp l).elim (u L) (v L)⟩

theorem PC.congr (h : PC I f) (e : EqOn f g I) : PC I g := by
  obtain ⟨P,p,u⟩ := h
  refine ⟨P,p,fun J j => ?_⟩
  obtain ⟨c,k⟩ := u J j
  exact ⟨c,fun x m => (e (p.sub J j m)).symm.trans (k x m)⟩

theorem pc_congr (h : PC I f) (e : EqOn f g I) (α : ℝ → ℝ) : pc α I f = pc α I g := by
  obtain ⟨P,p,u⟩ := h
  have v : Flat P g := by
    intro J j
    obtain ⟨c,k⟩ := u J j
    exact ⟨c,fun x m => (e (p.sub J j m)).symm.trans (k x m)⟩
  rw [pc_eq p u,pc_eq p v]
  apply Finset.sum_congr rfl
  intro J j
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  rw [e (p.sub J j (tag_mem n))]

-- First fill the gap to the left, then the gap to the right.
theorem surround (i : Box I) (j : Box J) (s : I ⊆ J) (n : I.Nonempty) :
    ∃ L R, Box L ∧ Box R ∧ Box (L ∪ I) ∧ Disjoint L I ∧
      Disjoint (L ∪ I) R ∧ (L ∪ I) ∪ R = J := by
  let L := {x ∈ J | ∀ y ∈ I, x < y}
  let R := {x ∈ J | ∀ y ∈ I, y < x}
  have l : Box L := j.cut (fun _ h => h.1)
    ⟨fun _ a _ b _ m => ⟨j.mid.out a.1 b.1 m,fun y u => m.2.trans_lt (b.2 y u)⟩⟩
  have r : Box R := j.cut (fun _ h => h.1)
    ⟨fun _ a _ b _ m => ⟨j.mid.out a.1 b.1 m,fun y u => (a.2 y u).trans_le m.1⟩⟩
  have u : L ∪ I = {x ∈ J | ∃ y ∈ I, x ≤ y} := by
    ext x
    constructor
    · rintro (t|t)
      · exact ⟨t.1,_,n.some_mem,(t.2 _ n.some_mem).le⟩
      exact ⟨s t,_,t,le_rfl⟩
    rintro ⟨m,y,v,k⟩
    by_cases a : ∀ z ∈ I, x < z
    · exact .inl ⟨m,a⟩
    push Not at a
    obtain ⟨z,w,d⟩ := a
    exact .inr (i.mid.out w v ⟨d,k⟩)
  refine ⟨L,R,l,r,?_,disjoint_left.mpr (fun x m t => lt_irrefl _ (m.2 x t)),?_,?_⟩
  · rw [u]
    apply j.cut (fun _ m => m.1)
    exact ⟨fun x a y b z m => by
      obtain ⟨v,w,k⟩ := b.2
      exact ⟨j.mid.out a.1 b.1 m,v,w,m.2.trans k⟩⟩
  · rw [u,disjoint_left]; rintro x ⟨_,y,v,k⟩ t; exact k.not_gt (t.2 y v)
  rw [u]; ext x; simp [R]; grind

theorem pc_extend (h : PC I f) (j : Box J) (s : I ⊆ J) (α : ℝ → ℝ) :
    PC J (I.indicator f) ∧ pc α J (I.indicator f) = pc α I f := by
  rcases I.eq_empty_or_nonempty with rfl|n
  · have z := pc_const (c := 0) (f := f) boxEmpty (by simp) α
    simpa [z,pc_const j (f := fun _ => 0) (c := 0) (fun _ _ => rfl) α] using pcC j 0
  obtain ⟨L,R,l,r,u,d,e,t⟩ := surround h.box j s n
  have a : ∀ x ∈ L, I.indicator f x = 0 := fun x m => indicator_of_notMem
    (fun v => disjoint_left.mp d m v) _
  have b : ∀ x ∈ R, I.indicator f x = 0 := fun x m => indicator_of_notMem
    (fun v => disjoint_left.mp e (.inr v) m) _
  have k : EqOn f (I.indicator f) I := fun x m => (indicator_of_mem m f).symm
  have v := (pcConst l ⟨0,a⟩).join (h.congr k) u rfl d
  have w := v.join (pcConst r ⟨0,b⟩) j t e
  refine ⟨w,?_⟩
  rw [pc_pair (Part.two j u r t e) e w,pc_pair (Part.two u l h.box rfl d) d v,
    pc_const l a,pc_const r b,← pc_congr h k]
  ring

end Tao.Analysis1.Chapter11
