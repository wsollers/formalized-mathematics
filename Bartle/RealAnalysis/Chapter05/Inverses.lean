import Bartle.RealAnalysis.Chapter05.Jumps

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Function
variable {A : Set ℝ} {a b c x y : ℝ} {f g : ℝ → ℝ}

theorem p164_l16 : InjOn f A ↔ ∃ g, MapsTo g (f '' A) A ∧ InvOn g f A (f '' A) :=
  ⟨fun i => ⟨invFunOn f A,fun _ e => invFunOn_mem e,i.leftInvOn_invFunOn,
    fun _ e => invFunOn_eq e⟩,fun ⟨_,_,u,_⟩ => u.injOn⟩
theorem p164_l19 (m : p161_l33 f A) : InjOn f A := m.elim (fun h => h.injOn) fun h => h.injOn
theorem figure_5_6_3 (m : MonotoneOn g A) (h : c ∈ A)
    (l : low g A c < x) (r : x < high g A c) (e : x ≠ g c) : x ∉ g '' A := by
  rintro ⟨y,hy,rfl⟩
  rcases lt_trichotomy y c with k|rfl|k
  · exact l.not_ge (belowLow m hy h k)
  · exact e rfl
  exact r.not_ge (aboveHigh m h hy k)
theorem intervalTrace (i : OrdConnected A) (m : MonotoneOn g A) (r : OrdConnected (g '' A)) :
    ContinuousOn g A := by
  intro c h
  obtain ⟨u,v,_⟩ := figure_5_6_1 m h
  apply (theorem_5_6_3 i m h).mpr
  change high g A c-low g A c = 0
  have e : low g A c = g c := by
    apply le_antisymm u
    apply le_of_not_gt
    intro t
    obtain ⟨x,l,k⟩ := exists_between t
    have a : before A c := by by_contra p; simp [low,p] at t
    obtain ⟨y,hy,q⟩ := a
    exact figure_5_6_3 m h l (k.trans_le v) k.ne (r.out (mem_image_of_mem g hy)
      (mem_image_of_mem g h) ⟨(belowLow m hy h q).trans l.le,k.le⟩)
  rw [e]
  apply sub_eq_zero.mpr
  symm
  apply le_antisymm v
  apply le_of_not_gt
  intro t
  obtain ⟨x,l,k⟩ := exists_between t
  have a : after A c := by by_contra p; simp [high,p] at t
  obtain ⟨y,hy,q⟩ := a
  exact figure_5_6_3 m h (u.trans_lt l) k l.ne' (r.out (mem_image_of_mem g h)
    (mem_image_of_mem g hy) ⟨l.le,k.le.trans (aboveHigh m h hy q)⟩)
theorem p164_l32 (e : LeftInvOn g f A) :
    (StrictMonoOn f A → StrictMonoOn g (f '' A)) ∧
    (StrictAntiOn f A → StrictAntiOn g (f '' A)) := by
  constructor
  · rintro m _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t
    rw [e hx,e hy]
    exact lt_of_not_ge fun k => t.not_ge (m.monotoneOn hy hx k)
  · rintro m _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t
    rw [e hx,e hy]
    exact lt_of_not_ge fun k => t.not_ge (m.antitoneOn hx hy k)
theorem theorem_5_6_5 (i : OrdConnected A) (m : p161_l33 f A) (p : ContinuousOn f A) :
    OrdConnected (f '' A) ∧ ∃ g, MapsTo g (f '' A) A ∧ InvOn g f A (f '' A) ∧
      g '' (f '' A) = A ∧ ContinuousOn g (f '' A) ∧ p161_l33 g (f '' A) ∧
      (StrictMonoOn f A → StrictMonoOn g (f '' A)) ∧ (StrictAntiOn f A → StrictAntiOn g (f '' A)) := by
  obtain ⟨g,G,u,v⟩ := p164_l16.mp (p164_l19 m)
  have j := theorem_5_3_10 i p
  have E : g '' (f '' A) = A := Subset.antisymm (image_subset_iff.mpr G)
    (fun x hx => ⟨f x,mem_image_of_mem _ hx,u hx⟩)
  have t := p164_l32 u
  have M := Or.imp t.1 t.2 m
  refine ⟨j,g,G,⟨u,v⟩,E,?_,M,t⟩
  rcases M with n|n
  · exact intervalTrace j n.monotoneOn (by rw [E]; exact i)
  · have e : (-g) '' (f '' A) = (fun x : ℝ => -x) '' A := by
      calc
        _ = (fun x : ℝ => -x) '' (g '' (f '' A)) := by simp only [image_image]; rfl
        _ = _ := by rw [E]
    have H := intervalTrace j (p161_l36.2 n.antitoneOn)
      (by rw [e]; exact theorem_5_3_10 i continuous_id.neg.continuousOn)
    simpa using H.neg

theorem exercise_5_6_1 (l : a ≤ b) (m : MonotoneOn f (Icc a b)) :
    definition_5_3_3_min f (Icc a b) a ∧ definition_5_3_3_max f (Icc a b) b ∧
    (StrictMonoOn f (Icc a b) → ∀ x, definition_5_3_3_min f (Icc a b) x → x = a) := by
  have u := left_mem_Icc.mpr l
  have v := right_mem_Icc.mpr l
  exact ⟨⟨u,fun _ hx => m u hx hx.1⟩,⟨v,fun _ hx => m hx v hx.2⟩,fun t x hx =>
    le_antisymm (not_lt.mp fun e => (t u hx.1 e).not_ge (hx.2 u)) hx.1.1⟩
theorem exercise_5_6_2 (p : MonotoneOn f A) (q : MonotoneOn g A) :
    MonotoneOn (f+g) A ∧ (StrictMonoOn f A → StrictMonoOn (f+g) A) :=
  ⟨fun _ i _ j e => add_le_add (p i j e) (q i j e),
    fun m _ i _ j e => add_lt_add_of_lt_of_le (m i j e) (q i j e.le)⟩
theorem exercise_5_6_3 : StrictMonoOn id (Icc (0:ℝ) 1) ∧
    StrictMonoOn (fun x : ℝ => x-1) (Icc 0 1) ∧ ¬ MonotoneOn (fun x : ℝ => x*(x-1)) (Icc 0 1) := by
  refine ⟨fun _ _ _ _ e => e,fun _ _ _ _ e => sub_lt_sub_right e _,fun h => ?_⟩
  have t := h (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1/2:ℝ) ∈ Icc 0 1) (by norm_num)
  norm_num at t
theorem exercise_5_6_4 (p : MonotoneOn f A) (q : MonotoneOn g A)
    (u : ∀ x ∈ A, 0 ≤ f x) (v : ∀ x ∈ A, 0 ≤ g x) : MonotoneOn (f*g) A :=
  fun x i y j e => (mul_le_mul_of_nonneg_right (p i j e) (v x i)).trans
    (mul_le_mul_of_nonneg_left (q i j e) (u y j))
theorem hint_5_6_8_counterexample :
    let g := fun x : ℝ => x-1
    StrictMono (id : ℝ → ℝ) ∧ StrictMono g ∧ (∀ x, g x < id x) ∧
      id (1:ℝ) = 1 ∧ g 2 = 1 ∧ g 1 ≠ 1 := by
  refine ⟨strictMono_id,fun _ _ e => sub_lt_sub_right e _,fun x => ?_,rfl,by norm_num,by norm_num⟩
  simp
theorem hint_5_6_8_corrected (m : MonotoneOn f A) (h : ∀ t ∈ A, g t < f t)
    {s t : ℝ} (hs : s ∈ A) (p : f s = y) (ht : t ∈ A) (q : g t = y) : s < t :=
  lt_of_not_ge fun e => by linarith [h t ht,m ht hs e]
theorem exercise_5_6_8_corrected (m : MonotoneOn f A) (_ : MonotoneOn g A) (h : ∀ t ∈ A, g t < f t)
    (u : y ∈ f '' A ∩ g '' A) :
    (∀ s ∈ A, f s = y → ∀ t ∈ A, g t = y → s < t) ∧ invFunOn f A y < invFunOn g A y := by
  have H (s : ℝ) (hs : s ∈ A) (p : f s = y) (t : ℝ) (ht : t ∈ A) (q : g t = y) : s < t :=
    hint_5_6_8_corrected m h hs p ht q
  exact ⟨H,H _ (invFunOn_mem u.1) (invFunOn_eq u.1) _ (invFunOn_mem u.2) (invFunOn_eq u.2)⟩
theorem exercise_5_6_8_counterexample :
    let A := Icc (0:ℝ) 2
    let f := fun x : ℝ => max 1 x
    let g := fun x : ℝ => x-1
    MonotoneOn f A ∧ MonotoneOn g A ∧ (∀ x ∈ A, g x < f x) ∧
      1 ∈ f '' A ∩ g '' A ∧ ¬ InjOn f A := by
  refine ⟨fun _ _ _ _ e => max_le_max le_rfl e,fun _ _ _ _ e => sub_le_sub e le_rfl,
    fun x _ => lt_of_lt_of_le (by linarith : x-1 < x) (le_max_right _ _),
    ⟨⟨0,by norm_num,by norm_num⟩,⟨2,by norm_num,by norm_num⟩⟩,fun i => ?_⟩
  exact zero_ne_one (i (by norm_num : (0:ℝ) ∈ Icc 0 2) (by norm_num : (1:ℝ) ∈ Icc 0 2) (by norm_num))
theorem exercise_5_6_8_inverse (m : MonotoneOn f A) (n : MonotoneOn g A) (h : ∀ t ∈ A, g t < f t)
    (u : y ∈ f '' A ∩ g '' A) {F G : ℝ → ℝ} (p : LeftInvOn F f A) (q : LeftInvOn G g A) : F y < G y := by
  obtain ⟨x,hx,e⟩ := u.1
  obtain ⟨z,hz,d⟩ := u.2
  have t := (exercise_5_6_8_corrected m n h u).1 x hx e z hz d
  exact (show F y = x by rw [← e,p hx]).trans_lt
    (t.trans_eq (show z = G y by rw [← d,q hz]))

theorem exercise_5_6_10 (h : c ∈ Ioo a b) (p : ContinuousOn f (Icc a b)) :
    (IsMaxOn f (Icc a b) c → ¬ InjOn f (Icc a b)) ∧ (IsMinOn f (Icc a b) c → ¬ InjOn f (Icc a b)) := by
  have l := (h.1.trans h.2).le
  have u := left_mem_Icc.mpr l
  have v := right_mem_Icc.mpr l
  have w := Ioo_subset_Icc_self h
  constructor <;> intro t i <;> rcases p.strictMonoOn_of_injOn_Icc' l i with m|m <;>
    first
    | exact (m w v h.2).not_ge (isMaxOn_iff.mp t b v)
    | exact (m u w h.1).not_ge (isMaxOn_iff.mp t a u)
    | exact (m u w h.1).not_ge (isMinOn_iff.mp t a u)
    | exact (m w v h.2).not_ge (isMinOn_iff.mp t b v)
theorem exercise_5_6_12 (p : ContinuousOn f (Icc 0 1)) (i : InjOn f (Icc 0 1)) (e : f 0 < f 1) :
    StrictMonoOn f (Icc 0 1) := p.strictMonoOn_of_injOn_Icc zero_le_one e.le i

abbrev UnboundHintInput := @hint_5_6_8_counterexample
abbrev SecondPreimage := @hint_5_6_8_corrected
abbrev InverseOnImage := @p164_l16
abbrev StrictInjection := @p164_l19
abbrev OmittedHeight := @figure_5_6_3
abbrev InverseOrientation := @p164_l32
abbrev ContinuousInverse := @theorem_5_6_5
abbrev IncreasingExtrema := @exercise_5_6_1
abbrev IncreasingSum := @exercise_5_6_2
abbrev IncreasingFactors := @exercise_5_6_3
abbrev ProductPreservesIncrease := @exercise_5_6_4
abbrev HorizontalOrder := @exercise_5_6_8_corrected
abbrev NoFunctionalInverse := @exercise_5_6_8_counterexample
abbrev InverseOrder := @exercise_5_6_8_inverse
abbrev InteriorExtremum := @exercise_5_6_10
abbrev InjectiveIncreasing := @exercise_5_6_12

end
end Bartle.RealAnalysis.Chapter05
