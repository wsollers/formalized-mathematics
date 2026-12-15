import Bridger.RealAnalysisConstructive.Chapter05.Improper

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology Chapter04

variable {a b c d x y L M : ℝ} {f g : ℝ → ℝ} {S : Set ℝ}

lemma localCut (s : OrdConnected S) (h : LocalUC f S) (i : a ∈ S) (j : b ∈ S) (k : c ∈ S) :
    area f a c+area f c b = area f a b := by
  have low : min (min a b) c ∈ S := by
    rcases min_choice (min a b) c with t|t
    · rw [t]; rcases min_choice a b with z|z <;> rwa [z]
    · rwa [t]
  have high : max (max a b) c ∈ S := by
    rcases max_choice (max a b) c with t|t
    · rw [t]; rcases max_choice a b with z|z <;> rwa [z]
    · rwa [t]
  exact proposition_5_2_1 ordConnected_Icc (ucCont (h low high))
    ⟨(min_le_left _ _).trans (min_le_left _ _),(le_max_left _ _).trans (le_max_left _ _)⟩
    ⟨(min_le_left _ _).trans (min_le_right _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
    ⟨min_le_right _ _,le_max_right _ _⟩

theorem p196_l18 (h : LocalUC f (Ici a)) (o : a ≤ b) (i : b ≤ x) (j : b ≤ y) :
    |area f a x-area f a y| = |area f b x-area f b y| := by
  rw [← p186_l103 (show b ∈ Icc a x from ⟨o,i⟩) (h (Set.mem_Ici.mpr le_rfl) (o.trans i)),
      ← p186_l103 (show b ∈ Icc a y from ⟨o,j⟩) (h (mem_Ici.mpr le_rfl) (o.trans j)),add_sub_add_left_eq_sub]
abbrev ShiftedTailDifference := @p196_l18

lemma shiftUpper (s : OrdConnected S) (k : LocalUC f S) (T : S ∈ (atTop : Filter ℝ))
    (i : a ∈ S) (j : b ∈ S) (t : Upper f b L) : Upper f a (area f a b+L) :=
  (t.const_add _).congr' (by
    filter_upwards [T] with x r; exact localCut s k i r j)

lemma shiftLower (s : OrdConnected S) (k : LocalUC f S) (T : S ∈ (atBot : Filter ℝ))
    (i : a ∈ S) (j : b ∈ S) (t : Lower f a L) : Lower f b (L+area f a b) :=
  (t.add_const _).congr' (by
    filter_upwards [T] with x r; exact localCut s k r j i)

theorem lemma_5_3_12 (h : LocalUC f (Ici a)) (o : a ≤ b) :
    (AtRight f b ↔ AtRight f a) ∧ ∀ L, Upper f b L → Upper f a (area f a b+L) := by
  have r {x y L} (i : x ∈ Ici a) (j : y ∈ Ici a) (t : Upper f y L) :=
    shiftUpper ordConnected_Ici h (Ici_mem_atTop a) i j t
  exact ⟨⟨fun ⟨_,t⟩ => ⟨_,r (mem_Ici.mpr le_rfl) o t⟩,fun ⟨_,t⟩ => ⟨_,r o (mem_Ici.mpr le_rfl) t⟩⟩,
    fun _ t => r (Set.mem_Ici.mpr le_rfl) o t⟩
abbrev RightTailConvergence := @lemma_5_3_12

theorem lemma_5_3_13 (h : LocalUC f (Iic b)) (o : a ≤ b) :
    (AtLeft f a ↔ AtLeft f b) ∧ ∀ L, Lower f a L → Lower f b (L+area f a b) := by
  have r {x y L} (i : x ∈ Iic b) (j : y ∈ Iic b) (t : Lower f x L) :=
    shiftLower ordConnected_Iic h (Iic_mem_atBot b) i j t
  exact ⟨⟨fun ⟨_,t⟩ => ⟨_,r o (mem_Iic.mpr le_rfl) t⟩,fun ⟨_,t⟩ => ⟨_,r (mem_Iic.mpr le_rfl) o t⟩⟩,
    fun _ t => r o (Set.mem_Iic.mpr le_rfl) t⟩
abbrev LeftTailConvergence := @lemma_5_3_13

theorem proposition_5_3_14 (h : LocalUC f univ) (t : Lower f a L) (u : Upper f b M)
    (x y : ℝ) : ∃ X Y, Lower f x X ∧ Upper f y Y ∧ X+area f x y+Y = L+area f a b+M := by
  refine ⟨_,_,shiftLower ordConnected_univ h univ_mem (mem_univ a) (mem_univ x) t,
    shiftUpper ordConnected_univ h univ_mem (mem_univ y) (mem_univ b) u,?_⟩
  linarith [localCut ordConnected_univ h (mem_univ a) (mem_univ y) (mem_univ x),
    localCut ordConnected_univ h (mem_univ a) (mem_univ b) (mem_univ y)]
abbrev IndependentCuts := @proposition_5_3_14

def definition_5_3_15 (f : ℝ → ℝ) (L : ℝ) :=
  LocalUC f univ ∧ ∃ a x y, Lower f a x ∧ Upper f a y ∧ L = x+y
abbrev Whole := definition_5_3_15

theorem p196_l97 (t : Whole f L) (b : ℝ) :
    ∃ x y, Lower f b x ∧ Upper f b y ∧ L = x+y := by
  obtain ⟨h,a,x,y,r,s,rfl⟩ := t
  obtain ⟨X,Y,u,v,z⟩ := proposition_5_3_14 h r s b b
  exact ⟨X,Y,u,v,by simpa using z.symm⟩
abbrev WholeAtAnyCut := @p196_l97

def definition_5_3_16 (f : ℝ → ℝ) (a c b L : ℝ) :=
  a < c ∧ c < b ∧ LocalUC f (Ico a c) ∧ LocalUC f (Ioc c b) ∧
    ∃ x y, Ends f a c x ∧ Starts f c b y ∧ L = x+y
abbrev InteriorSingularity := definition_5_3_16

lemma localLinear (u : LocalUC f S) (v : LocalUC g S) (r s : ℝ) :
    LocalUC (lin r s f g) S := fun _ i _ j => p192_l16 (u i j) (v i j) r s

lemma linearLimit {l : Filter ℝ} {p q : ℝ → ℝ} (u : LocalUC f S) (v : LocalUC g S)
    (m : ∀ᶠ z in l, p z ∈ S ∧ q z ∈ S ∧ p z ≤ q z)
    (t : Tendsto (fun z => area f (p z) (q z)) l (𝓝 L))
    (w : Tendsto (fun z => area g (p z) (q z)) l (𝓝 M)) (r s : ℝ) :
    Tendsto (fun z => area (lin r s f g) (p z) (q z)) l (𝓝 (r*L+s*M)) := by
  apply ((t.const_mul r).add (w.const_mul s)).congr'
  filter_upwards [m] with z i
  exact (proposition_5_2_10 i.2.2 (ucCont (u i.1 i.2.1)) (ucCont (v i.1 i.2.1)) r s).symm

theorem proposition_5_3_17_upper (u : LocalUC f (Ici a)) (v : LocalUC g (Ici a))
    (t : Upper f a L) (w : Upper g a M) (r s : ℝ) : Upper (lin r s f g) a (r*L+s*M) :=
  linearLimit (p := fun _ => a) (q := id) u v
    ((eventually_ge_atTop a).mono fun _ i => ⟨(Set.mem_Ici.mpr le_rfl),i,i⟩) t w r s
abbrev UpperLinearity := @proposition_5_3_17_upper

abbrev exercise_5_3_9 := @proposition_5_3_17_upper
abbrev RightLinearityExercise := @exercise_5_3_9

theorem proposition_5_3_17_lower (u : LocalUC f (Iic b)) (v : LocalUC g (Iic b))
    (t : Lower f b L) (w : Lower g b M) (r s : ℝ) : Lower (lin r s f g) b (r*L+s*M) :=
  linearLimit (p := id) (q := fun _ => b) u v
    ((eventually_le_atBot b).mono fun _ i => ⟨i,(Set.mem_Iic.mpr le_rfl),i⟩) t w r s
abbrev LowerLinearity := @proposition_5_3_17_lower

theorem proposition_5_3_17_whole (t : Whole f L) (w : Whole g M) (r s : ℝ) :
    Whole (lin r s f g) (r*L+s*M) := by
  obtain ⟨x,y,i,j,rfl⟩ := p196_l97 t 0
  obtain ⟨p,q,k,l,rfl⟩ := p196_l97 w 0
  exact ⟨localLinear t.1 w.1 r s,0,_,_,proposition_5_3_17_lower (localRestrict t.1 (subset_univ _))
    (localRestrict w.1 (subset_univ _)) i k r s,proposition_5_3_17_upper
      (localRestrict t.1 (subset_univ _)) (localRestrict w.1 (subset_univ _)) j l r s,by ring⟩
abbrev WholeLinearity := @proposition_5_3_17_whole

theorem proposition_5_3_17_ends (o : a < b) (u : LocalUC f (Ico a b))
    (v : LocalUC g (Ico a b)) (t : Ends f a b L) (w : Ends g a b M) (r s : ℝ) :
    Ends (lin r s f g) a b (r*L+s*M) :=
  linearLimit (p := fun _ => a) (q := id) u v
    ((show ∀ᶠ z in 𝓝[<] b, z ∈ Ico a b from Ico_mem_nhdsLT o).mono
      fun _ i => ⟨⟨le_rfl,o⟩,i,i.1⟩) t w r s
abbrev LeftApproachLinearity := @proposition_5_3_17_ends

theorem proposition_5_3_17_starts (o : a < b) (u : LocalUC f (Ioc a b))
    (v : LocalUC g (Ioc a b)) (t : Starts f a b L) (w : Starts g a b M) (r s : ℝ) :
    Starts (lin r s f g) a b (r*L+s*M) :=
  linearLimit (p := id) (q := fun _ => b) u v
    ((show ∀ᶠ z in 𝓝[>] a, z ∈ Ioc a b from Ioc_mem_nhdsGT o).mono
      fun _ i => ⟨i,⟨o,le_rfl⟩,i.2⟩) t w r s
abbrev RightApproachLinearity := @proposition_5_3_17_starts

theorem proposition_5_3_17_finite (t : InteriorSingularity f a c b L)
    (w : InteriorSingularity g a c b M) (r s : ℝ) :
    InteriorSingularity (lin r s f g) a c b (r*L+s*M) := by
  obtain ⟨p,q,u,v,x,y,i,j,rfl⟩ := t
  obtain ⟨_,_,u',v',X,Y,k,l,rfl⟩ := w
  exact ⟨p,q,localLinear u u' r s,localLinear v v' r s,_,_,
    proposition_5_3_17_ends p u u' i k r s,proposition_5_3_17_starts q v v' j l r s,by ring⟩
abbrev SplitLinearity := @proposition_5_3_17_finite

theorem exercise_5_3_7_corrected (h : LocalUC f (Ici c)) (i : c ≤ a) (j : c ≤ b) :
    AtRight f a ↔ AtRight f b :=
  ⟨fun ⟨_,t⟩ => ⟨_,shiftUpper ordConnected_Ici h (Ici_mem_atTop c) j i t⟩,
    fun ⟨_,t⟩ => ⟨_,shiftUpper ordConnected_Ici h (Ici_mem_atTop c) i j t⟩⟩
abbrev CommonRayStarts := @exercise_5_3_7_corrected

theorem exercise_5_3_7_counterexample :
    (0:ℝ) ∈ Ici 0 ∧ (1:ℝ) ∈ Ici 0 ∧ (0:ℝ) ∉ Ici 1 ∧
      ¬ Icc (0:ℝ) 1 ⊆ Ici 1 := by
  refine ⟨mem_Ici.mpr le_rfl,mem_Ici.mpr zero_le_one,by norm_num,fun r => ?_⟩
  have t := r (left_mem_Icc.mpr zero_le_one)
  norm_num at t
abbrev StartsOutsideRay := @exercise_5_3_7_counterexample

end
end Bridger.RealAnalysisConstructive.Chapter05
