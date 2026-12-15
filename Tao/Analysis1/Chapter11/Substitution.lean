import Tao.Analysis1.Chapter11.Parts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter10
open scoped Classical
variable {I J K : Set ℝ} {P : Finset (Set ℝ)} {f φ α D : ℝ → ℝ} {a b t u c : ℝ}

def pull (I : Set ℝ) (φ : ℝ → ℝ) (J : Set ℝ) := I ∩ φ ⁻¹' J

theorem p319_l68 (i : Box I) (m : MonotoneOn φ I) (j : Box J) : Box (pull I φ J) := by
  apply i.cut inter_subset_left
  apply ordConnected_iff.mpr
  intro x p y q _ z r
  have n := i.mid.out p.1 q.1 r
  exact ⟨n,j.mid.out p.2 q.2 ⟨m p.1 n r.1,m n q.1 r.2⟩⟩
abbrev MonotonePreimageInterval := @p319_l68

theorem p319_l69 (v : ∀ y ∈ J, f y = c) : ∀ x ∈ pull I φ J, (f ∘ φ) x = c :=
  fun x m => v (φ x) m.2
abbrev PreimagePreservesCellValue := @p319_l69

theorem p320_l05 (p : Part K P) (i : Box I) (r : MapsTo φ I K)
    (h : ∀ J ∈ P, Box (pull I φ J)) : Part I (P.image (pull I φ)) := by
  refine ⟨i,?_,?_,?_,?_⟩
  · intro B m
    obtain ⟨J,j,rfl⟩ := Finset.mem_image.mp m
    exact h J j
  · intro B m
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp m
    exact inter_subset_left
  · intro x m
    obtain ⟨J,j,k⟩ := p.cover _ (r m)
    exact ⟨_,Finset.mem_image_of_mem _ j,m,k⟩
  intro B m C n x u v
  obtain ⟨J,j,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨L,l,rfl⟩ := Finset.mem_image.mp n
  exact congrArg _ (p.unique J j L l (φ x) u.2 v.2)
abbrev PreimagesPartitionSource := @p320_l05

theorem p320_l06 (q : Flat P f) : Flat (P.image (pull I φ)) (f ∘ φ) := by
  intro B m
  obtain ⟨J,j,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨c,v⟩ := q J j
  exact ⟨c,p319_l69 v⟩
abbrev PreimageAdaptation := @p320_l06

theorem pullImage (e : φ '' I = K) (s : J ⊆ K) : φ '' pull I φ J = J := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,m,rfl⟩; exact m.2
  intro y m
  obtain ⟨x,n,rfl⟩ := (show y ∈ φ '' I by rw [e]; exact s m)
  exact ⟨x,⟨n,m⟩,rfl⟩

theorem p320_l16 (l : a ≤ b) (m : MonotoneOn φ (Icc a b)) (v : ContinuousOn φ (Icc a b))
    (j : Box J) (s : J ⊆ Icc (φ a) (φ b)) :
    inc φ (pull (Icc a b) φ J) = width J := by
  let B := pull (Icc a b) φ J
  have q : Box B := p319_l68 boxCC m j
  have e : φ '' B = J := pullImage (v.image_Icc_of_monotoneOn l m) s
  rcases B.eq_empty_or_nonempty with u|n
  · have z : J = ∅ := by rw [← e,u,image_empty]
    change inc φ B = inc id J
    rw [u,z,inc_empty,inc_empty]
  have k : B ⊆ Icc a b := inter_subset_left
  have r := hullInside q n k
  have d := csInf_le_csSup n q.lo q.hi
  have L := r (left_mem_Icc.mpr d)
  have R := r (right_mem_Icc.mpr d)
  have w : J.Nonempty := e ▸ n.image φ
  have cl : closure (φ '' B) ⊆ Icc (sInf J) (sSup J) := by
    rw [e]; exact closure_minimal j.bounds isClosed_Icc
  have A := cl (((v _ L).mono k).mem_closure_image (csInf_mem_closure n q.lo))
  have C := cl (((v _ R).mono k).mem_closure_image (csSup_mem_closure n q.hi))
  have x : φ (sInf B) = sInf J := by
    apply le_antisymm _ A.1
    apply le_csInf w
    intro z zJ
    obtain ⟨y,p,rfl⟩ := (show z ∈ φ '' B by rw [e]; exact zJ)
    exact m L (k p) (q.bounds p).1
  have y : φ (sSup B) = sSup J := by
    apply le_antisymm C.2
    apply csSup_le w
    intro z zJ
    obtain ⟨y,p,rfl⟩ := (show z ∈ φ '' B by rw [e]; exact zJ)
    exact m (k p) R (q.bounds p).2
  change φ (sSup B) - φ (sInf B) = sSup J - sInf J
  rw [x,y]
abbrev PullbackIncrementIsWidth := @p320_l16

structure Transfer (I K : Set ℝ) (φ α : ℝ → ℝ) : Prop where
  box : Box I
  pos : PositiveOn α I
  image : φ '' I = K
  cells : ∀ J, Box J → J ⊆ K → Box (pull I φ J)
  mass : ∀ J, Box J → J ⊆ K → inc α (pull I φ J) = width J

theorem Transfer.maps (h : Transfer I K φ α) : MapsTo φ I K :=
  fun _ m => h.image ▸ mem_image_of_mem _ m

theorem Transfer.step (h : Transfer I K φ α) (g : PC K f) :
    PC I (f ∘ φ) ∧ pc α I (f ∘ φ) = pc id K f := by
  obtain ⟨P,p,q⟩ := g
  have a := p320_l05 p h.box h.maps (fun J j => h.cells J (p.cell J j) (p.sub J j))
  have b : Flat (P.image (pull I φ)) (f ∘ φ) := p320_l06 q
  refine ⟨⟨_,a,b⟩,?_⟩
  rw [pc_eq a b,pc_eq p q]
  have u : InjOn (pull I φ) (↑P : Set (Set ℝ)) := by
    intro J j L l v
    rw [← pullImage h.image (p.sub J j),← pullImage h.image (p.sub L l),v]
  unfold total definition_11_8_5
  rw [Finset.sum_image u]
  apply Finset.sum_congr rfl
  intro J j
  obtain ⟨c,r⟩ := q J j
  rw [cellValue α (p319_l69 (I := I) (φ := φ) r),cellValue id r,
    h.mass J (p.cell J j) (p.sub J j)] <;> rfl

theorem p320_l32 (r : MapsTo φ I K) (v : Bound K f) : Bound I (f ∘ φ) := by
  obtain ⟨M,h⟩ := v
  exact ⟨M,fun _ m => h _ (r m)⟩
abbrev BoundedCompositionOnRange := @p320_l32

theorem Transfer.integral (h : Transfer I K φ α) (g : RI K f t) : Has α I (f ∘ φ) t := by
  apply byApprox h.pos
  intro ε e
  obtain ⟨l,r,s,u,v⟩ := g.approx e
  obtain ⟨A,x⟩ := h.step s.left
  obtain ⟨B,y⟩ := h.step s.right
  exact ⟨l ∘ φ,r ∘ φ,⟨A,B,fun _ m => s.lo _ (h.maps m),fun _ m => s.hi _ (h.maps m)⟩,
    u.trans_eq x.symm,y.trans_lt v⟩

theorem changeMap (l : a ≤ b) (m : MonotoneOn φ (Icc a b)) (v : ContinuousOn φ (Icc a b)) :
    Transfer (Icc a b) (Icc (φ a) (φ b)) φ φ :=
  ⟨boxCC,positiveCC m,v.image_Icc_of_monotoneOn l m,fun _ j _ => p319_l68 boxCC m j,
    fun _ => p320_l16 l m v⟩

theorem lemma_11_10_5 (l : a ≤ b) (m : MonotoneOn φ (Icc a b)) (v : ContinuousOn φ (Icc a b))
    (g : PC (Icc (φ a) (φ b)) f) :
    PC (Icc a b) (f ∘ φ) ∧ Has φ (Icc a b) (f ∘ φ) (pc id (Icc (φ a) (φ b)) f) := by
  obtain ⟨k,e⟩ := (changeMap l m v).step g
  rw [← e]; exact ⟨k,Has.step (positiveCC m) k⟩
abbrev StepChangeOfVariables := @lemma_11_10_5
abbrev exercise_11_10_2 := @lemma_11_10_5
abbrev CompletePreimageArgument := @exercise_11_10_2

theorem proposition_11_10_6 (l : a ≤ b) (m : MonotoneOn φ (Icc a b))
    (v : ContinuousOn φ (Icc a b)) (g : RI (Icc (φ a) (φ b)) f t) :
    Has φ (Icc a b) (f ∘ φ) t :=
  (changeMap l m v).integral g
abbrev StieltjesChangeOfVariables := @proposition_11_10_6

theorem proposition_11_10_7 (l : a ≤ b) (m : MonotoneOn φ (Icc a b))
    (d : Antiderivative (Icc a b) D φ) (h : RI (Icc a b) D u) (g : RI (Icc (φ a) (φ b)) f t) :
    RI (Icc a b) ((f ∘ φ)*D) t :=
  corollary_11_10_3 m d h (proposition_11_10_6 l m d.cont g)
abbrev IncreasingSubstitution := @proposition_11_10_7

theorem reflectMap (a b : ℝ) : Transfer (Icc (-b) (-a)) (Icc a b) (fun x => -x) id := by
  have image : (fun x => -x) '' Icc (-b) (-a) = Icc a b := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩; exact ⟨by linarith [m.2],by linarith [m.1]⟩
    intro n
    exact ⟨-y,⟨neg_le_neg n.2,neg_le_neg n.1⟩,neg_neg _⟩
  have cells (J : Set ℝ) (j : Box J) : Box (pull (Icc (-b) (-a)) (fun x => -x) J) := by
    apply boxCC.cut inter_subset_left
    apply ordConnected_iff.mpr
    intro x p y q _ z r
    exact ⟨ordConnected_Icc.out p.1 q.1 r,
      j.mid.out q.2 p.2 ⟨neg_le_neg r.2,neg_le_neg r.1⟩⟩
  refine ⟨boxCC,positiveId _,image,fun J j _ => cells J j,?_⟩
  intro J j s
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp [pull,width,definition_11_1_8]
  have e := exercise_11_1_1_hint j n
  have t : Edges (pull (Icc (-b) (-a)) (fun x => -x) J) (-sSup J) (-sInf J) := by
    refine ⟨neg_le_neg e.1,?_,?_⟩
    · intro z w
      have q := e.2.1 (show -z ∈ Ioo (sInf J) (sSup J) from
        ⟨by linarith [w.2],by linarith [w.1]⟩)
      exact ⟨⟨by linarith [(s q).2],by linarith [(s q).1]⟩,q⟩
    intro z w
    have q : -z ∈ Icc (sInf J) (sSup J) := e.2.2 w.2
    exact ⟨by linarith [q.2],by linarith [q.1]⟩
  change inc id _ = inc id J
  rw [t.value,e.value]; simp [sub_eq_add_neg,add_comm]

theorem exercise_11_10_3 (l : a < b) (g : RI (Icc a b) f t) :
    RI (Icc (-b) (-a)) (fun x => f (-x)) t :=
  (reflectMap a b).integral g
abbrev ReflectIntegral := @exercise_11_10_3

theorem exercise_11_10_4 (l : a ≤ b) (m : AntitoneOn φ (Icc a b))
    (d : Antiderivative (Icc a b) D φ) (h : RI (Icc a b) D u) (g : RI (Icc (φ b) (φ a)) f t) :
    RI (Icc a b) ((f ∘ φ)*D) (-t) := by
  have v : MonotoneOn (-φ) (Icc a b) := fun _ p _ q r => neg_le_neg (m p q r)
  have w : Antiderivative (Icc a b) (-D) (-φ) := by
    intro x p
    simpa only [neg_one_mul,Pi.neg_def] using theorem_10_1_13_e (d x p) (-1)
  have z := proposition_11_10_7 l v w h.neg ((reflectMap (φ b) (φ a)).integral g)
  apply z.neg.congr
  intro x _
  simp
abbrev DecreasingSubstitution := @exercise_11_10_4

end Tao.Analysis1.Chapter11
