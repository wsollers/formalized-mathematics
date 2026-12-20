import Trench.IntroductionToRealAnalysis.Chapter07.Tags

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Filter
open scoped Topology Classical ENNReal
variable {ι : Type} [Fintype ι] {a b : X ι} {f : X ι → ℝ}
  {P : Grid ι} {M δ I : ℝ}

-- A cut changes a cell only if the cell projects across the cut.
-- All affected projections lie in the same old coordinate interval.
private def hit (a b : X ι) (P : Grid ι) (w : ι × ℝ) :=
  {x ∈ Icc a b | ∃ y ∈ cell (Icc a b) P x, ¬ half w (left x w) y}

def MeshLE (s : Set (X ι)) (P : Grid ι) (δ : ℝ) :=
  ∀ d : Code P, ∀ x ∈ Block s P d, ∀ y ∈ Block s P d, dist x y ≤ δ

private lemma slab (p : ∀ i, a i < b i) (d : 0 < δ)
    (k : MeshLE (Icc a b) P δ) (w : ι × ℝ) :
    ∃ T : Set (X ι), MeasurableSet T ∧ volume T ≠ ∞ ∧ hit a b P w ⊆ T ∧
      volume.real T ≤ BoxVolume a b / (b w.1 - a w.1) * δ := by
  let i := w.1
  have q : a ≤ b := fun j => (p j).le
  have v : 0 ≤ BoxVolume a b := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (q j)
  have vi := sub_pos.mpr (p i)
  rcases (hit a b P w).eq_empty_or_nonempty with e|e
  · exact ⟨∅,MeasurableSet.empty,by simp,by rw [e],by simp; exact mul_nonneg (div_nonneg v vi.le) d.le⟩
  let S := (fun x : X ι => x i) '' hit a b P w
  have C : BddBelow S := ⟨a i,by rintro _ ⟨x,hx,rfl⟩; exact hx.1.1 i⟩
  have pair {x y} (hx : x ∈ hit a b P w) (hy : y ∈ hit a b P w) :
      x i - y i ≤ δ := by
    obtain ⟨u,hu,cu⟩ := hx.2
    obtain ⟨z,hz,cz⟩ := hy.2
    have t : Function.update x i (y i) ∈ cell (Icc a b) P x := by
      refine ⟨⟨fun j => ?_,fun j => ?_⟩,fun r => ?_⟩
      · by_cases e : j = i
        · simpa [e] using hy.1.1 i
        simpa [e] using hx.1.1 j
      · by_cases e : j = i
        · simpa [e] using hy.1.2 i
        simpa [e] using hx.1.2 j
      by_cases eq : r.val.1 = i
      · have h := hu.2 r
        have g := hz.2 r
        change r.val.1 = w.1 at eq
        simp [half,code,left,i,eq] at h g cu cz ⊢
        split_ifs at * <;> grind
      simpa [half,eq] using (inCell P hx.1).2 r
    have h := (dist_pi_le_iff d.le).mp (k _ x (inCell P hx.1) _ t) i
    simp only [Function.update_self,Real.dist_eq] at h
    exact (le_abs_self _).trans h
  let l := Function.update a i (sInf S)
  let u := Function.update b i (sInf S+δ)
  have ord : l ≤ u := by
    intro j; by_cases eq : j = i
    · simp [l,u,eq,d.le]
    simpa [l,u,eq] using q j
  refine ⟨Icc l u,measurableSet_Icc,isCompact_Icc.measure_lt_top.ne,fun x hx => ?_,?_⟩
  · constructor <;> intro j <;> by_cases eq : j = i
    · simpa [l,eq] using csInf_le C (show x i ∈ S from ⟨x,hx,rfl⟩)
    · simpa [l,eq] using hx.1.1 j
    · have h : x i - δ ≤ sInf S := le_csInf (e.image _) (by
        rintro _ ⟨y,hy,rfl⟩; linarith [pair hx hy])
      simpa [u,eq] using (sub_le_iff_le_add.mp h)
    simpa [u,eq] using hx.1.2 j
  rw [(volumes ord).1]
  change BoxVolume l u ≤ BoxVolume a b / (b i-a i) * δ
  unfold BoxVolume p091_l17
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => b j-a j) (Finset.mem_univ i)]
  have h : ∏ j ∈ Finset.univ.erase i, (u j-l j) =
      ∏ j ∈ Finset.univ.erase i, (b j-a j) := Finset.prod_congr rfl fun j hj => by
    simp [u,l,(Finset.mem_erase.mp hj).1]
  rw [h,mul_div_cancel_left₀ _ vi.ne']
  simp [u,l,mul_comm]

def cost (a b : X ι) (M : ℝ) (Q : Grid ι) :=
  ∑ w ∈ Q, 2*M*(BoxVolume a b / (b w.1-a w.1))

private lemma stepChange (p : ∀ i, a i < b i) (m : 0 ≤ M)
    (h : ∀ x ∈ Icc a b, |f x| ≤ M) (d : 0 < δ) (k : MeshLE (Icc a b) P δ)
    (Q : Grid ι) {A : Set ℝ → ℝ} (ha : A = sInf ∨ A = sSup) :
    |DarbouxSum (Icc a b) P f A - DarbouxSum (Icc a b) (P ∪ Q) f A| ≤
      cost a b M Q * δ := by
  choose T meas finite cover size using slab p d k
  let s := Icc a b
  let W := fun w => (T w).indicator (fun _ => 2*M)
  have iw (w) : IntegrableOn (W w) s :=
    (show IntegrableOn (fun _ => 2*M) s from
      integrableOn_const isCompact_Icc.measure_lt_top.ne).indicator (meas w)
  have nn (x) (w) : 0 ≤ W w x := by
    by_cases l : x ∈ T w <;> simp [W,l,m]
  obtain ⟨ip,ep⟩ := sumStep (s := s) isCompact_Icc P f A
  obtain ⟨iu,eu⟩ := sumStep (s := s) isCompact_Icc (P ∪ Q) f A
  rw [← ep,← eu,← integral_sub ip iu,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (b := ∫ x in s, ∑ w ∈ Q, W w x)
  · apply setIntegral_mono_on (ip.sub iu).norm
      (integrable_finsetSum _ fun w _ => iw w) measurableSet_Icc
    intro x hx
    by_cases e : ∃ w ∈ Q, x ∈ hit a b P w
    · obtain ⟨w,hw,hxw⟩ := e
      apply le_trans _ (Finset.single_le_sum (f := fun v => W v x) (fun v _ => nn x v) hw)
      rw [show W w x = 2*M from indicator_of_mem (cover w hxw) _,Real.norm_eq_abs,abs_le]
      have B (R : Grid ι) := stepBounds (f := f) hx R
        (fun y hy => abs_le.mp (h y hy.1)) ha
      rw [Pi.sub_apply]
      constructor <;> linarith [B P,B (P ∪ Q)]
    have same : cell s (P ∪ Q) x = cell s P x := by
      refine Subset.antisymm (subCell Finset.subset_union_left) fun y hy =>
        ⟨hy.1,fun w => ?_⟩
      rcases Finset.mem_union.mp w.property with u|u
      · exact hy.2 ⟨w,u⟩
      exact of_not_not fun z => e ⟨w,u,hx,y,hy,z⟩
    simp only [Pi.sub_apply,step,same,sub_self,norm_zero]
    exact Finset.sum_nonneg fun w _ => nn x w
  rw [integral_finsetSum _ (fun w _ => iw w),cost,Finset.sum_mul]
  apply Finset.sum_le_sum; intro w _
  rw [show W w = (T w).indicator (fun _ => 2*M) from rfl,
    setIntegral_indicator (meas w),setIntegral_const,smul_eq_mul,mul_comm, mul_assoc (2*M)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (measureReal_mono inter_subset_right (finite w)).trans (size w)

theorem lemma_7_1_6 (p : ∀ i, a i < b i) (m : 0 ≤ M)
    (h : ∀ x ∈ Icc a b, |f x| ≤ M) (d : 0 < δ) (k : MeshLE (Icc a b) P δ)
    (Q : Grid ι) :
    let s := Icc a b
    U s f (P ∪ Q) ≤ U s f P ∧ U s f P - cost a b M Q * δ ≤ U s f (P ∪ Q) ∧
    L s f P ≤ L s f (P ∪ Q) ∧ L s f (P ∪ Q) ≤ L s f P + cost a b M Q * δ := by
  have l := proposition_10_1_5 isCompact_Icc (show Limited (Icc a b) f from ⟨M,m,h⟩)
    (show Refines P (P ∪ Q) from Finset.subset_union_left)
  exact ⟨l.2,sub_le_comm.mp (abs_le.mp (stepChange p m h d k Q (Or.inr rfl))).2,
    l.1,by
      have hh : -(cost a b M Q * δ) ≤ L (Icc a b) f P - L (Icc a b) f (P ∪ Q) :=
        (abs_le.mp (stepChange p m h d k Q (Or.inl rfl))).1
      linarith⟩

abbrev AddedCutError := @lemma_7_1_6 -- 455:8-456:37
end Trench.IntroductionToRealAnalysis.Chapter07
