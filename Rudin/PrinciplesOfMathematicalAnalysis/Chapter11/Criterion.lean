import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Envelopes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open Chapter06 MeasureTheory
variable {a b x y t : ℝ} {f : ℝ → ℝ} {P Q : List ℝ}
variable {S : ℕ → List ℝ}
local notation "R" => helper_region
local notation "Step" => helper_step
local notation "L" => helper_lo
local notation "U" => helper_hi

theorem helper_region_nhds (j : x ∈ Ioo a b) (p : x ∉ P) : R P a b x ∈ 𝓝 x := by
  induction P with
  | nil => exact mem_of_superset (Icc_mem_nhds j.1 j.2) (fun _ h => ⟨h,by simp⟩)
  | cons t P ih =>
    simp only [List.mem_cons,not_or] at p
    rcases lt_or_gt_of_ne p.1 with h|h
    · filter_upwards [ih p.2,gt_mem_nhds h] with y hy k
      simp only [helper_region,mem_setOf_eq,List.forall_mem_cons]
      exact ⟨hy.1,⟨fun _ => k.le,fun e => (h.asymm e).elim⟩,hy.2⟩
    · filter_upwards [ih p.2,lt_mem_nhds h] with y hy k
      simp only [helper_region,mem_setOf_eq,List.forall_mem_cons]
      exact ⟨hy.1,⟨fun e => (h.not_ge e).elim,fun _ => k.le⟩,hy.2⟩
noncomputable abbrev NeighborhoodOfNonvertex := @helper_region_nhds

theorem helper_region_mesh (G : helper_good a b f S) (j : x ∈ Ioo a b) {n : ℕ}
    (k : y ∈ R (S n) a b x) : dist y x < 1 / ((n:ℝ)+1) := by
  rw [Real.dist_eq]
  rcases le_total x y with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact G.2.1 n x y j.1.le l k.1.2 fun t ht h => h.2.not_ge ((k.2 t ht).1 h.1.le)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    exact G.2.1 n y x k.1.1 l j.2.le fun t ht h => h.1.not_ge ((k.2 t ht).2 h.2)
noncomputable abbrev MeshDistance := @helper_region_mesh

theorem theorem_11_33_equality (B : BoundedOnInterval f a b) (G : helper_good a b f S)
    (j : x ∈ Ioo a b) (p : ∀ n, x ∉ S n) {l u : ℝ}
    (t : Tendsto (fun n => L f a b (S n) x) atTop (𝓝 l))
    (v : Tendsto (fun n => U f a b (S n) x) atTop (𝓝 u)) :
    l = u ↔ ContinuousAt f x := by
  have k := Ioo_subset_Ioc_self j
  have e (n : ℕ) := helper_bracket B k (helper_region_self k (S n))
  have r := le_of_tendsto t (Eventually.of_forall fun n => (e n).1)
  have s := ge_of_tendsto v (Eventually.of_forall fun n => (e n).2)
  constructor
  · intro h
    have el := le_antisymm r (s.trans h.ge)
    rw [el] at t
    rw [← h,el] at v
    apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨n,ln,un⟩ := ((t.eventually (lt_mem_nhds (show f x - ε < f x by linarith))).and
      (v.eventually (gt_mem_nhds (show f x < f x + ε by linarith)))).exists
    obtain ⟨δ,d,sub⟩ := Metric.mem_nhds_iff.mp (helper_region_nhds j (p n))
    refine ⟨δ,d,fun y hy => ?_⟩
    obtain ⟨a1,a2⟩ := helper_bracket B k (sub hy)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · intro c
    apply le_antisymm (r.trans s)
    by_contra! h
    obtain ⟨δ,d,w⟩ := Metric.continuousAt_iff.mp c ((u-l)/3) (by linarith)
    have z : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < δ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)
    have o : ∀ᶠ n in atTop, f x - (u-l)/3 ≤ L f a b (S n) x ∧
        U f a b (S n) x ≤ f x + (u-l)/3 := by
      filter_upwards [z] with n hn
      have ne : (f '' R (S n) a b x).Nonempty := ⟨_,mem_image_of_mem _ (helper_region_self k _)⟩
      simp only [helper_lo,helper_hi,helper_step,indicator_of_mem k]
      refine ⟨le_csInf ne (forall_mem_image.mpr fun y hy => ?_),
        csSup_le ne (forall_mem_image.mpr fun y hy => ?_)⟩
      all_goals
        have hh := w ((helper_region_mesh G j hy).trans hn)
        rw [Real.dist_eq,abs_lt] at hh
        linarith
    linarith [ge_of_tendsto t (o.mono fun _ q => q.1),le_of_tendsto v (o.mono fun _ q => q.2)]
noncomputable abbrev DarbouxEquality := @theorem_11_33_equality

theorem helper_riemann_ae (ab : a ≤ b) (B : BoundedOnInterval f a b) (G : helper_good a b f S)
    {l u : ℝ → ℝ} (i : Integrable l) (j : Integrable u)
    (r : (∫ x, l x) = LowerIntegral f id a b) (s : (∫ x, u x) = UpperIntegral f id a b)
    (p : l ≤ (Ioc a b).indicator f) (q : (Ioc a b).indicator f ≤ u)
    (t : ∀ x, Tendsto (fun n => L f a b (S n) x) atTop (𝓝 (l x)))
    (v : ∀ x, Tendsto (fun n => U f a b (S n) x) atTop (𝓝 (u x))) :
    (RiemannIntegrable f a b ↔ l =ᵐ[volume] u) ∧
    (l =ᵐ[volume] u ↔ ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousAt f x) := by
  have e := integral_eq_iff_of_ae_le i j (Eventually.of_forall (show ∀ x, l x ≤ u x from p.trans q))
  rw [r,s] at e
  refine ⟨⟨fun h => e.mp h.2.2.2,fun h => ⟨ab,monotone_id.monotoneOn _,B,e.mpr h⟩⟩,?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc,ae_restrict_iff' measurableSet_Ioo]
  have c : ∀ᵐ x ∂volume, ∀ n, x ∉ S n :=
    ae_all_iff.mpr fun n => (S n).finite_toSet.countable.ae_notMem _
  constructor
  · intro h
    filter_upwards [h,c] with x hx hn j
    exact (theorem_11_33_equality B G j hn (t x) (v x)).mp hx
  · intro h
    filter_upwards [h,c,(countable_singleton b).ae_notMem volume] with x hx hn hb
    by_cases k : x ∈ Ioo a b
    · exact (theorem_11_33_equality B G k hn (t x) (v x)).mpr (hx k)
    have z : x ∉ Ioc a b := fun w => k ⟨w.1,lt_of_le_of_ne w.2 hb⟩
    have tx := t x
    have vx := v x
    simp only [helper_lo,helper_hi,helper_step,indicator_of_notMem z] at tx vx
    exact tendsto_nhds_unique tx vx
noncomputable abbrev AlmostEverywhereEnvelopeEquality := @helper_riemann_ae

theorem theorem_11_33_a (h : RiemannIntegrable f a b) :
    IntegrableOn f (Icc a b) ∧ theorem_11_33_notation f a b = RiemannIntegral f a b := by
  obtain ⟨S,G⟩ := theorem_11_33_partitions h.1 h.2.2.1
  obtain ⟨l,u,⟨_,i,r⟩,⟨_,j,s⟩,p,q,t,v⟩ := theorem_11_33_limits h.1 h.2.2.1 G
  have e := (helper_riemann_ae h.1 h.2.2.1 G i j r s p q t v).1.mp h
  have d : l =ᵐ[volume] (Ioc a b).indicator f := by
    filter_upwards [e] with x z
    exact le_antisymm (p x) ((q x).trans z.ge)
  unfold IntegrableOn theorem_11_33_notation
  rw [← restrict_Ioc_eq_restrict_Icc]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mp (i.congr d),?_⟩
  rw [← integral_indicator measurableSet_Ioc,← integral_congr_ae d]
  exact r
noncomputable abbrev RiemannAgreement := @theorem_11_33_a

theorem theorem_11_33_b (ab : a ≤ b) (B : BoundedOnInterval f a b) :
    RiemannIntegrable f a b ↔ ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousAt f x := by
  obtain ⟨S,G⟩ := theorem_11_33_partitions ab B
  obtain ⟨l,u,⟨_,i,r⟩,⟨_,j,s⟩,p,q,t,v⟩ := theorem_11_33_limits ab B G
  have e := helper_riemann_ae ab B G i j r s p q t v
  exact e.1.trans e.2
noncomputable abbrev RiemannCriterion := @theorem_11_33_b

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
