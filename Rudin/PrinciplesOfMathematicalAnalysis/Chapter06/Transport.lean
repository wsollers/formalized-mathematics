import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Density

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {φ : ℝ → ℝ}

theorem helper_transport (h : StrictMonoOn φ (Icc a b))
    (E : ∀ x y, a ≤ x → x ≤ y → y ≤ b → V x y = W (φ x) (φ y))
    (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) (A : ∀ t ∈ P, t ∈ Icc a b) :
    CellSum P V x y = CellSum (P.map φ) W (φ x) (φ y) := by
  induction P generalizing x y with
  | nil => exact E x y hx l hy
  | cons t P ih =>
    have T := A t (by simp)
    have X : x ∈ Icc a b := ⟨hx,l.trans hy⟩
    have Y : y ∈ Icc a b := ⟨hx.trans l,hy⟩
    have R (u : ℝ) (hu : u ∈ P) := A u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons,helper_cons,helper_cons]
    simp only [h.lt_iff_lt X T,h.lt_iff_lt T Y]
    split
    next ht => exact congrArg₂ (· + ·) (ih hx ht.1.le T.2 R) (ih T.1 ht.2.le hy R)
    exact ih hx l hy R
noncomputable abbrev TransportCellSum := @helper_transport

theorem helper_clean (P : List ℝ) (W : ℝ → ℝ → ℝ) (a b : ℝ) :
    ∃ Q : List ℝ, (∀ t ∈ Q, t ∈ Icc a b) ∧ CellSum P W a b = CellSum Q W a b := by
  classical
  refine ⟨P.filter (fun t => decide (t ∈ Icc a b)),?_,helper_reorder W ?_ ?_⟩
  · intro t ht; simpa using (List.mem_filter.mp ht).2
  · intro t ht e; exact List.mem_filter.mpr ⟨ht,decide_eq_true (Ioo_subset_Icc_self e)⟩
  exact fun t ht _ => (List.mem_filter.mp ht).1
noncomputable abbrev DiscardOutsideCuts := @helper_clean

theorem helper_lift (h : φ '' Icc a b = Icc (φ a) (φ b))
    (A : ∀ t ∈ P, t ∈ Icc (φ a) (φ b)) :
    ∃ Q : List ℝ, (∀ t ∈ Q, t ∈ Icc a b) ∧ Q.map φ = P := by
  induction P with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons t P ih =>
    obtain ⟨x,hx,e⟩ := (show t ∈ φ '' Icc a b by rw [h]; exact A t (by simp))
    obtain ⟨Q,H,K⟩ := ih (fun u hu => A u (List.mem_cons_of_mem _ hu))
    exact ⟨x::Q,by simpa only [List.forall_mem_cons] using And.intro hx H,by simp [K,e]⟩
noncomputable abbrev LiftCutsThroughSurjection := @helper_lift

theorem helper_ranges (hab : a ≤ b) (h : StrictMonoOn φ (Icc a b))
    (C : ContinuousOn φ (Icc a b))
    (E : ∀ x y, a ≤ x → x ≤ y → y ≤ b → V x y = W (φ x) (φ y)) :
    range (fun P => CellSum P V a b) = range (fun P => CellSum P W (φ a) (φ b)) := by
  apply Subset.antisymm
  · rintro _ ⟨P,rfl⟩
    obtain ⟨Q,H,T⟩ := helper_clean P V a b
    exact ⟨Q.map φ, (T.trans (helper_transport h E le_rfl hab le_rfl H)).symm⟩
  rintro _ ⟨P,rfl⟩
  obtain ⟨Q,H,T⟩ := helper_clean P W (φ a) (φ b)
  obtain ⟨R,J,rfl⟩ := helper_lift (C.image_Icc_of_monotoneOn hab h.monotoneOn) H
  exact ⟨R,(helper_transport h E le_rfl hab le_rfl J).trans T.symm⟩
noncomputable abbrev SameRangeOfPartitionSums := @helper_ranges

theorem theorem_6_19 (hab : a ≤ b) (h : StrictMonoOn φ (Icc a b))
    (C : ContinuousOn φ (Icc a b)) (H : RSIntegrable f α (φ a) (φ b)) :
    RSIntegrable (f ∘ φ) (α ∘ φ) a b ∧ RSIntegral (f ∘ φ) (α ∘ φ) a b =
      RSIntegral f α (φ a) (φ b) := by
  have A : MapsTo φ (Icc a b) (Icc (φ a) (φ b)) := by
    intro t ht; rw [← C.image_Icc_of_monotoneOn hab h.monotoneOn]; exact mem_image_of_mem _ ht
  have J (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :
      (f ∘ φ) '' Icc x y = f '' Icc (φ x) (φ y) := by
    have S := Icc_subset_Icc hx hy
    rw [Set.image_comp,(C.mono S).image_Icc_of_monotoneOn l (h.monotoneOn.mono S)]
  have L : LowerIntegral (f ∘ φ) (α ∘ φ) a b = LowerIntegral f α (φ a) (φ b) := by
    apply congrArg sSup
    apply helper_ranges hab h C
    intro x y hx l hy
    exact congrArg (fun S => sInf S * (α (φ y)-α (φ x))) (J x y hx l hy)
  have U : UpperIntegral (f ∘ φ) (α ∘ φ) a b = UpperIntegral f α (φ a) (φ b) := by
    apply congrArg sInf
    apply helper_ranges hab h C
    intro x y hx l hy
    exact congrArg (fun S => sSup S * (α (φ y)-α (φ x))) (J x y hx l hy)
  obtain ⟨K,B⟩ := H.2.2.1
  exact ⟨⟨hab,fun _ hx _ hy l => H.2.1 (A hx) (A hy) (h.monotoneOn hx hy l),
    ⟨K,fun t ht => B _ (A ht)⟩,L.trans (H.2.2.2.trans U.symm)⟩,L⟩
noncomputable abbrev ChangeOfVariable := @theorem_6_19

theorem theorem_6_19_ordinary {d : ℝ → ℝ} (hab : a ≤ b) (h : StrictMonoOn φ (Icc a b))
    (C : ContinuousOn φ (Icc a b)) (H : RiemannIntegrable f (φ a) (φ b))
    (k : ∀ t ∈ Ioo a b, HasDerivAt φ (d t) t) (D : RiemannIntegrable d a b) :
    RiemannIntegrable (fun t => f (φ t)*d t) a b ∧
    RiemannIntegral f (φ a) (φ b) = RiemannIntegral (fun t => f (φ t)*d t) a b := by
  have E := theorem_6_19 hab h C H
  have K := theorem_6_17 h.monotoneOn C k D E.1.2.2.1
  exact ⟨K.1.mp E.1,E.2.symm.trans K.2⟩
noncomputable abbrev OrdinarySubstitution := @theorem_6_19_ordinary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
