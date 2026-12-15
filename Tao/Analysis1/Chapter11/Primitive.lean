import Tao.Analysis1.Chapter11.Monotone
import Tao.Analysis1.Chapter10.MeanValue

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter06 Chapter09 Chapter10
variable {I : Set ℝ} {f F : ℝ → ℝ} {a b x y t c ε : ℝ}

def primitive (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := lower id (Icc a x) f
def initial (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) := lower id (I ∩ Iic x) f

theorem p313_l18 (h : RI (Icc a b) f t) (m : x ∈ Icc a b) (n : y ∈ Icc a b) (l : x ≤ y) :
    RI (Icc x y) f (primitive a f y - primitive a f x) := by
  have p := h.restrict boxCC (Icc_subset_Icc (le_refl a) m.2)
  have q := h.restrict boxCC (Icc_subset_Icc (le_refl a) n.2)
  have r := h.restrict boxCC (Icc_subset_Icc m.1 n.2)
  have k := q.unique (RI.append p r m.1 l)
  unfold primitive; rw [k,add_sub_cancel_left]; exact r
abbrev PrimitiveIncrements := @p313_l18

theorem initialDiff (h : RI I f t) (m : x ∈ I) (n : y ∈ I) (l : x ≤ y) :
    RI (Icc x y) f (initial I f y - initial I f x) := by
  have v (z : ℝ) := h.box.cut (inter_subset_left : I ∩ Iic z ⊆ I) (h.box.mid.inter ordConnected_Iic)
  have p := h.restrict (v x) inter_subset_left
  have q := h.restrict (v y) inter_subset_left
  have r := h.restrict boxCC (h.box.mid.out m n)
  have e : (I ∩ Iic x) ∪ Ioc x y = I ∩ Iic y := by
    ext z
    have a' : z ∈ Icc x y → z ∈ I := fun a' => h.box.mid.out m n a'
    simp only [mem_inter_iff,mem_union,mem_Iic,mem_Ioc,mem_Icc] at a' ⊢; grind
  have k := q.unique (p.join (RI.dropLeft r) (v y) (positiveId _) e
    (by rw [disjoint_left]; simp; grind))
  unfold initial; rw [k,add_sub_cancel_left]; exact r

def Increments (I : Set ℝ) (f F : ℝ → ℝ) :=
  ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x ≤ y → RI (Icc x y) f (F y-F x)

theorem p314_l17 (h : Increments I f F) (m : x ∈ I) (n : y ∈ I)
    (v : ∀ z ∈ uIcc x y, |f z-c| ≤ ε) : |F y-(F x+c*(y-x))| ≤ ε*|y-x| := by
  have aux {p q : ℝ} (u : p ∈ I) (w : q ∈ I) (l : p ≤ q)
      (b : ∀ z ∈ Icc p q, |f z-c| ≤ ε) : |F q-(F p+c*(q-p))| ≤ ε*|q-p| := by
    have k := h u w l
    have r := k.mono (RIcc l (c+ε)) (fun z j => by linarith [(abs_le.mp (b z j)).2])
    have s := (RIcc l (c-ε)).mono k (fun z j => by linarith [(abs_le.mp (b z j)).1])
    rw [abs_of_nonneg (sub_nonneg.mpr l),abs_le]; constructor <;> linarith
  rcases le_total x y with l|l
  · rw [uIcc_of_le l] at v; exact aux m n l v
  rw [uIcc_of_ge l] at v
  rw [show F y-(F x+c*(y-x)) = -(F x-(F y+c*(x-y))) by ring,abs_neg,abs_sub_comm y]
  exact aux n m l v
abbrev BothOrientationsNewtonError := @p314_l17

theorem p313_l55 (h : RI (Icc a b) f t) (M : ℝ) (r : ∀ z ∈ Icc a b, |f z| ≤ M)
    (x : ℝ) (m : x ∈ Icc a b) (y : ℝ) (n : y ∈ Icc a b) :
    |primitive a f x - primitive a f y| ≤ M*|x-y| := by
  have A : Increments (Icc a b) f (primitive a f) := fun _ u _ v => p313_l18 h u v
  simpa using p314_l17 A n m (c := 0) (ε := M)
    (fun z j => by simpa using r z (ordConnected_Icc.uIcc_subset n m j))
abbrev AreaLipschitzBound := @p313_l55

theorem primitiveSlope (i : Box I) (h : Increments I f F) (m : x ∈ I)
    (u : Cluster I x) (k : ContinuousWithinAt f I x) : HasSlope I F x (f x) := by
  apply (proposition_10_1_7 m u).mpr
  intro ε e
  obtain ⟨δ,d,v⟩ := (proposition_9_4_7_c m).mp k ε e
  refine ⟨δ/2,half_pos d,fun y n l => p314_l17 h m n ?_⟩
  intro z p
  apply le_of_lt (v z (i.mid.uIcc_subset m n p) _)
  rw [abs_le] at l
  rcases le_total x y with t|t
  · rw [uIcc_of_le t] at p; rw [abs_lt]; constructor <;> linarith [p.1,p.2]
  rw [uIcc_of_ge t] at p; rw [abs_lt]; constructor <;> linarith [p.1,p.2]

theorem theorem_11_9_1 (d : a < b) (h : RI (Icc a b) f t) :
    ContinuousOn (primitive a f) (Icc a b) ∧
    ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x → HasSlope (Icc a b) (primitive a f) x (f x) := by
  obtain ⟨M,p,k⟩ := h.bound.pos
  exact ⟨((p277_l20 p).mp (p313_l55 h M k)).continuousOn,
    fun x m => primitiveSlope boxCC (fun _ v _ w => p313_l18 h v w) m (closedCluster d m)⟩
abbrev DifferentiateIntegral := @theorem_11_9_1

theorem p313_l56 (d : a < b) (h : RI (Icc a b) f t) (m : x ∈ Icc a b)
    (u : Stream) (k : ∀ i, u i ∈ Icc a b) (l : Approaches u x) :
    Approaches (primitive a f ∘ u) (primitive a f x) :=
  (proposition_9_4_7_b m).mp ((theorem_11_9_1 d h).1 x m) u k l
abbrev AreaPreservesSequenceLimits := @p313_l56

def definition_11_9_3 (I : Set ℝ) (f F : ℝ → ℝ) := ∀ x ∈ I, HasSlope I F x (f x)
abbrev Antiderivative := definition_11_9_3

theorem p316_l27_corrected (h : RI I f t) (v : ContinuousOn f I) (n : I = ∅ ∨ I.Nontrivial) :
    Antiderivative I f (initial I f) := by
  intro x m
  rcases n with rfl|n
  · exact m.elim
  obtain ⟨y,k,w⟩ := n.exists_ne x
  apply primitiveSlope h.box (fun _ u _ r => initialDiff h u r) m _ (v x m)
  rcases lt_or_gt_of_ne w with d|d
  · exact clusterOfSide (.inr ⟨_,d,Ioo_subset_Icc_self.trans (h.box.mid.out k m)⟩)
  exact clusterOfSide (.inl ⟨_,d,Ioo_subset_Icc_self.trans (h.box.mid.out m k)⟩)
abbrev ContinuousIntegralPrimitive := @p316_l27_corrected

theorem p316_l27_counterexample :
    ContinuousOn (fun _ : ℝ => (1:ℝ)) {0} ∧ RI {0} (fun _ => 1) 0 ∧
    ¬ ∃ F, Antiderivative {0} (fun _ => 1) F := by
  refine ⟨continuousOn_const,remark_11_3_8 subsingleton_singleton _,?_⟩
  rintro ⟨F,d⟩
  have k := (AdherenceBridge _ _).mp (d 0 rfl).2.1
  simp at k
abbrev PointHasNoRelativeDerivative := p316_l27_counterexample

end Tao.Analysis1.Chapter11
