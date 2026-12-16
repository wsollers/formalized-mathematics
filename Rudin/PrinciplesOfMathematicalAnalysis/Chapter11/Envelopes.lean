import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.DarbouxSteps

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open Chapter06 MeasureTheory
variable {a b x y t : ℝ} {f : ℝ → ℝ} {P Q : List ℝ}
variable {S : ℕ → List ℝ}
local notation "R" => helper_region
local notation "Step" => helper_step

def helper_lo (f : ℝ → ℝ) (a b : ℝ) (P : List ℝ) :=
  Step P a b (fun T => sInf (f '' T))
noncomputable abbrev LowerStep := @helper_lo

def helper_hi (f : ℝ → ℝ) (a b : ℝ) (P : List ℝ) :=
  Step P a b (fun T => sSup (f '' T))
noncomputable abbrev UpperStep := @helper_hi

local notation "L" => helper_lo
local notation "U" => helper_hi

theorem helper_region_bounds (B : BoundedOnInterval f a b) (P : List ℝ) (x : ℝ) :
    BddBelow (f '' R P a b x) ∧ BddAbove (f '' R P a b x) := by
  obtain ⟨K,k⟩ := B
  exact ⟨⟨-K,forall_mem_image.mpr fun y h => (abs_le.mp (k y h.1)).1⟩,
    ⟨K,forall_mem_image.mpr fun y h => (abs_le.mp (k y h.1)).2⟩⟩
noncomputable abbrev RegionBounds := @helper_region_bounds

theorem helper_region_self (j : x ∈ Ioc a b) (P : List ℝ) : x ∈ R P a b x :=
  ⟨⟨j.1.le,j.2⟩,fun _ _ => ⟨id,le_of_lt⟩⟩
noncomputable abbrev RegionContainsPoint := @helper_region_self

theorem helper_bracket (B : BoundedOnInterval f a b) (j : x ∈ Ioc a b)
    (k : y ∈ R P a b x) : L f a b P x ≤ f y ∧ f y ≤ U f a b P x := by
  obtain ⟨l,u⟩ := helper_region_bounds B P x
  simp only [helper_lo,helper_hi,helper_step,indicator_of_mem j]
  exact ⟨csInf_le l (mem_image_of_mem _ k),le_csSup u (mem_image_of_mem _ k)⟩
noncomputable abbrev RegionBracket := @helper_bracket

theorem theorem_11_33_steps (ab : a ≤ b) (B : BoundedOnInterval f a b)
    (p : P ⊆ Q) :
    (Measurable (L f a b P) ∧ Integrable (L f a b P) ∧
      (∫ x, L f a b P x) = LowerSum f id P a b) ∧
    (Measurable (U f a b P) ∧ Integrable (U f a b P) ∧
      (∫ x, U f a b P x) = UpperSum f id P a b) ∧
    L f a b P ≤ L f a b Q ∧ U f a b Q ≤ U f a b P ∧
    L f a b P ≤ (Ioc a b).indicator f ∧ (Ioc a b).indicator f ≤ U f a b P := by
  refine ⟨helper_step_sum P ab (fun T => sInf (f '' T)),
    helper_step_sum P ab (fun T => sSup (f '' T)),?_⟩
  have aux (x : ℝ) : L f a b P x ≤ L f a b Q x ∧ U f a b Q x ≤ U f a b P x ∧
      L f a b P x ≤ (Ioc a b).indicator f x ∧ (Ioc a b).indicator f x ≤ U f a b P x := by
    by_cases j : x ∈ Ioc a b
    · have t : R Q a b x ⊆ R P a b x := fun _ h => ⟨h.1,fun y m => h.2 y (p m)⟩
      have n : (f '' R Q a b x).Nonempty := ⟨_,mem_image_of_mem _ (helper_region_self j Q)⟩
      obtain ⟨l,u⟩ := helper_region_bounds B P x
      rw [indicator_of_mem j]
      refine ⟨?_,?_,helper_bracket B j (helper_region_self j P)⟩
      · simp only [helper_lo,helper_step,indicator_of_mem j]
        exact csInf_le_csInf l n (image_mono t)
      · simp only [helper_hi,helper_step,indicator_of_mem j]
        exact csSup_le_csSup u n (image_mono t)
    · simp [helper_lo,helper_hi,helper_step,j]
  exact ⟨fun x => (aux x).1,fun x => (aux x).2.1,fun x => (aux x).2.2.1,fun x => (aux x).2.2.2⟩
noncomputable abbrev DarbouxSteps := @theorem_11_33_steps

theorem helper_envelope_limit {v : ℕ → ℝ → ℝ} {g u : ℝ → ℝ} {c : ℝ}
    (m : ∀ n, Measurable (v n)) (t : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (i : Integrable g) (h : ∀ n x, |v n x| ≤ g x)
    (e : Tendsto (fun n => ∫ x, v n x) atTop (𝓝 c)) :
    Measurable u ∧ Integrable u ∧ (∫ x, u x) = c := by
  have z := measurable_of_tendsto_metrizable m (tendsto_pi_nhds.mpr t)
  refine ⟨z,i.mono' z.aestronglyMeasurable (Eventually.of_forall fun x => ?_),
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence g
      (fun n => (m n).aestronglyMeasurable) i (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall t)) e⟩
  · rw [Real.norm_eq_abs]
    exact le_of_tendsto (t x).abs (Eventually.of_forall fun n => h n x)
  · rw [Real.norm_eq_abs];exact h _ _
noncomputable abbrev EnvelopeLimitIntegral := @helper_envelope_limit

theorem theorem_11_33_limits (ab : a ≤ b) (B : BoundedOnInterval f a b)
    (G : helper_good a b f S) :
    ∃ l u : ℝ → ℝ, (Measurable l ∧ Integrable l ∧ (∫ x, l x) = LowerIntegral f id a b) ∧
      (Measurable u ∧ Integrable u ∧ (∫ x, u x) = UpperIntegral f id a b) ∧
      l ≤ (Ioc a b).indicator f ∧ (Ioc a b).indicator f ≤ u ∧
      (∀ x, Tendsto (fun n => L f a b (S n) x) atTop (𝓝 (l x))) ∧
      (∀ x, Tendsto (fun n => U f a b (S n) x) atTop (𝓝 (u x))) := by
  let l := fun x => ⨆ n, L f a b (S n) x
  let u := fun x => ⨅ n, U f a b (S n) x
  have h (n : ℕ) := theorem_11_33_steps ab B (G.1 n n le_rfl)
  have p (n : ℕ) := (h n).2.2.2.2.1
  have q (n : ℕ) := (h n).2.2.2.2.2
  have r (i j : ℕ) (ij : i ≤ j) := (theorem_11_33_steps ab B (G.1 i j ij)).2.2
  have t (x : ℝ) : Tendsto (fun n => L f a b (S n) x) atTop (𝓝 (l x)) :=
    tendsto_atTop_ciSup (fun i j ij => (r i j ij).1 x)
      ⟨_,forall_mem_range.mpr fun n => p n x⟩
  have v (x : ℝ) : Tendsto (fun n => U f a b (S n) x) atTop (𝓝 (u x)) :=
    tendsto_atTop_ciInf (fun i j ij => (r i j ij).2.1 x)
      ⟨_,forall_mem_range.mpr fun n => q n x⟩
  have i := (h 0).1.2.1.abs.add (h 0).2.1.2.1.abs
  have aux (n : ℕ) (x : ℝ) : |L f a b (S n) x| ≤
      |L f a b (S 0) x| + |U f a b (S 0) x| ∧
      |U f a b (S n) x| ≤ |L f a b (S 0) x| + |U f a b (S 0) x| := by
    have e := r 0 n (Nat.zero_le _)
    have a1 := (neg_abs_le _).trans (e.1 x)
    have a2 := (e.2.1 x).trans (le_abs_self _)
    have a3 := (p n x).trans (q n x)
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith [abs_nonneg (L f a b (S 0) x),abs_nonneg (U f a b (S 0) x)]
  refine ⟨l,u,helper_envelope_limit (fun n => (h n).1.1) t i (fun n x => (aux n x).1) ?_,
    helper_envelope_limit (fun n => (h n).2.1.1) v i (fun n x => (aux n x).2) ?_,
    fun x => le_of_tendsto (t x) (Eventually.of_forall fun n => p n x),
    fun x => ge_of_tendsto (v x) (Eventually.of_forall fun n => q n x),t,v⟩
  · exact G.2.2.1.congr fun n => (h n).1.2.2.symm
  · exact G.2.2.2.congr fun n => (h n).2.1.2.2.symm
noncomputable abbrev DarbouxLimits := @theorem_11_33_limits

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
