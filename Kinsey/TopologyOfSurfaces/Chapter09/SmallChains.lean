import Kinsey.TopologyOfSurfaces.Chapter09.ChainMaps
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic

/-! Repeated subdivision makes the simplices of a chain small, so a chain in the union of two
open sets can be cut into a chain in the first and a chain in the second. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09.Small
open Finsupp Set Metric unitInterval SingularPaths Tuples Filter Topology Mixes
noncomputable section
variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {m n k : ℕ}

lemma map_mem {J M : Type*} [AddCommGroup M] [Module R M] (L : (J →₀ R) →ₗ[R] M) {s : Set J}
    {N : Submodule R M} (h : ∀ v ∈ s, L (single v 1) ∈ N) {c : J →₀ R}
    (hc : c ∈ Finsupp.supported R R s) : L c ∈ N := by
  have e : L = lin fun v => L (single v 1) := ext_one fun v => (lin_one (fun v => L (single v 1)) v).symm
  rw [e,linearCombination_apply]
  exact N.sum_mem fun v hv => N.smul_mem _ (h v (hc hv))

def spot (x : Simp m) : Fin (m+1) → ℝ := x.1
def hull (v : Fin (n+1) → Simp m) : Set (Fin (m+1) → ℝ) := convexHull ℝ (range fun i => spot (v i))
def Near (m n : ℕ) (ε : ℝ) : Set (Fin (n+1) → Simp m) := {v | ∀ i j, dist (v i) (v j) ≤ ε}
def ratio (n : ℕ) : ℝ := (n:ℝ)/(n+1)

lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity
lemma ratio_lt (n : ℕ) : ratio n < 1 := by
  unfold ratio; rw [div_lt_one (by positivity)]; linarith
lemma ratio_step (n : ℕ) : ratio n ≤ ratio (n+1) := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; nlinarith

lemma blend_sum (v : Fin (n+1) → Simp m) (w : Simp n) :
    spot (mix v w) = ∑ i, w i • spot (v i) := by
  ext j
  rw [Finset.sum_apply]
  rfl
lemma blend_in {v : Fin (n+1) → Simp m} {C : Set (Fin (m+1) → ℝ)} (hC : Convex ℝ C)
    (h : ∀ i, spot (v i) ∈ C) (w : Simp n) : spot (mix v w) ∈ C := by
  rw [blend_sum]
  exact hC.sum_mem (fun i _ => w.2.1 i) w.2.2 fun i _ => h i
lemma blend_near {ε : ℝ} {v : Fin (n+1) → Simp m} (h : v ∈ Near m n ε) (w : Simp n) :
    dist (mix v w) (v 0) ≤ ε :=
  blend_in (C := closedBall (spot (v 0)) ε) (convex_closedBall _ _) (fun i => h i 0) w

lemma mid_corner {ε : ℝ} {v : Fin (n+1) → Simp m} (h : v ∈ Near m n ε) (i : Fin (n+1)) :
    dist (spot (v i)) (spot (mid n v)) ≤ ratio n * ε := by
  have pos : (0:ℝ) < n+1 := by positivity
  have e : spot (v i) - spot (mid n v) = ∑ j, ((n:ℝ)+1)⁻¹ • (spot (v i) - spot (v j)) := by
    rw [mid,blend_sum]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul]
    have one : ∑ _j : Fin (n+1), ((n:ℝ)+1)⁻¹ = 1 := (centre n).2.2
    rw [one,one_smul]; rfl
  rw [dist_eq_norm,e]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),sub_self,smul_zero,norm_zero,zero_add]
  refine (Finset.sum_le_card_nsmul _ _ (((n:ℝ)+1)⁻¹*ε) fun j _ => ?_).trans ?_
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h i j) (inv_nonneg.mpr pos.le)
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      Nat.add_sub_cancel,nsmul_eq_mul,ratio,div_eq_mul_inv,mul_assoc]
lemma mid_near {ε : ℝ} {v : Fin (n+1) → Simp m} (h : v ∈ Near m n ε) {p : Simp m}
    (hp : spot p ∈ hull v) : dist p (mid n v) ≤ ratio n * ε := by
  have sub : hull v ⊆ closedBall (spot (mid n v)) (ratio n*ε) :=
    convexHull_min (range_subset_iff.mpr fun i => mid_corner h i) (convex_closedBall _ _)
  exact sub hp

def Tight (v : Fin (n+1) → Simp m) (ε : ℝ) : Set (Fin (n+1) → Simp m) :=
  {u | (∀ i, spot (u i) ∈ hull v) ∧ u ∈ Near m n ε}

lemma tight_cons {ε : ℝ} (hε : 0 ≤ ε) {v : Fin (n+2) → Simp m} (h : v ∈ Near m (n+1) ε)
    (i : Fin (n+2)) {u : Fin (n+1) → Simp m} (hu : u ∈ Tight (v ∘ i.succAbove) (ratio n*ε)) :
    (Fin.cons (mid (n+1) v) u : Fin (n+2) → Simp m) ∈ Tight v (ratio (n+1)*ε) := by
  have inside (j : Fin (n+1)) : spot (u j) ∈ hull v :=
    convexHull_mono (range_subset_iff.mpr fun a => mem_range_self (i.succAbove a)) (hu.1 j)
  have big : 0 ≤ ratio (n+1)*ε := mul_nonneg (ratio_nonneg _) hε
  refine ⟨fun j => ?_,fun a b => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact blend_in (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ (mem_range_self i)) _
    · exact inside j
  · refine Fin.cases ?_ (fun a => ?_) a
    · refine Fin.cases ?_ (fun b => ?_) b
      · simpa using big
      · simp only [Fin.cons_zero,Fin.cons_succ]
        rw [dist_comm]; exact mid_near h (inside b)
    · refine Fin.cases ?_ (fun b => ?_) b
      · simp only [Fin.cons_zero,Fin.cons_succ]
        exact mid_near h (inside a)
      · simp only [Fin.cons_succ]
        exact (hu.2 a b).trans (mul_le_mul_of_nonneg_right (ratio_step n) hε)

theorem cut_tight {ε : ℝ} (hε : 0 ≤ ε) : ∀ (n : ℕ) (v : Fin (n+1) → Simp m), v ∈ Near m n ε →
    cut mid n (single v (1:R)) ∈ Finsupp.supported R R (Tight v (ratio n*ε))
  | 0,v,_ => by
    refine Finsupp.single_mem_supported R 1 ⟨fun i => subset_convexHull ℝ _ (mem_range_self i),
      fun i j => ?_⟩
    rw [show i = j from Fin.ext (by omega),dist_self]
    exact mul_nonneg (ratio_nonneg _) hε
  | n+1,v,h => by
    rw [cut_more,d_one,face,map_sum,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul,map_smul]
    refine Submodule.smul_mem _ _ (map_mem (cone _) (fun u hu => ?_)
      (cut_tight hε n (v ∘ i.succAbove) fun a b => h _ _))
    rw [cone_one]
    exact Finsupp.single_mem_supported R 1 (tight_cons hε h i hu)
theorem cut_near {ε : ℝ} (hε : 0 ≤ ε) {c : Tup R n (Simp m)}
    (h : c ∈ Finsupp.supported R R (Near m n ε)) :
    cut mid n c ∈ Finsupp.supported R R (Near m n (ratio n*ε)) :=
  map_mem _ (fun v hv => Finsupp.supported_mono (fun _ hu => hu.2) (cut_tight hε n v hv)) h
theorem cuts_near {ε : ℝ} (hε : 0 ≤ ε) {c : Tup R n (Simp m)}
    (h : c ∈ Finsupp.supported R R (Near m n ε)) (k : ℕ) :
    (cut mid n)^[k] c ∈ Finsupp.supported R R (Near m n (ratio n^k*ε)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact cut_near (mul_nonneg (pow_nonneg (ratio_nonneg n) k) hε) ih

lemma sds_draw (F : C(Simp m,X)) (k : ℕ) (c : Tup R n (Simp m)) :
    (sd n)^[k] (draw F c) = draw F ((cut mid n)^[k] c) :=
  ((show Function.Semiconj (draw F) (cut (R := R) mid n) (sd n) from
    fun c => (sd_draw F c).symm).iterate_right k c).symm

abbrev Split (R : Type*) [CommRing R] (U V : Set X) (n : ℕ) : Submodule R (Ch R n X) := On R U n ⊔ On R V n

lemma small_one {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {f : C(Simp n,X)}
    (hf : ∀ w, f w ∈ U ∪ V) : ∀ᶠ k in atTop, (sd n)^[k] (single f (1:R)) ∈ Split R U V n := by
  obtain ⟨δ,hδ,small⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Simp n)))
    (c := fun b : Bool => f ⁻¹' (if b then U else V)) isCompact_univ
    (fun b => by cases b; exacts [hV.preimage f.continuous,hU.preimage f.continuous])
    (fun w _ => by
      rcases hf w with h | h
      · exact mem_iUnion.mpr ⟨true,h⟩
      · exact mem_iUnion.mpr ⟨false,h⟩)
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := Simp n)).isBounded
  have D0 : 0 ≤ D := by
    simpa using hD (mem_univ (corner 0)) (mem_univ (corner 0))
  have lim : Tendsto (fun k => ratio n^k*D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n) (ratio_lt n)).mul_const D
  filter_upwards [lim.eventually (gt_mem_nhds hδ)] with k hk
  rw [← draw_whole,sds_draw]
  refine map_mem _ (fun u hu => ?_) (cuts_near D0 (Finsupp.single_mem_supported R 1
    fun i j => hD (mem_univ _) (mem_univ _)) k)
  obtain ⟨b,hb⟩ := small (u 0) (mem_univ _)
  have go (w : Simp n) : f (mix u w) ∈ if b then U else V :=
    hb (mem_ball.mpr ((blend_near hu w).trans_lt hk))
  rw [draw_one]
  cases b
  · exact Submodule.mem_sup_right (one_on go)
  · exact Submodule.mem_sup_left (one_on go)

theorem small {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {c : Ch R n X}
    (hc : c ∈ On R (U ∪ V) n) : ∃ k, (sd n)^[k] c ∈ Split R U V n := by
  have all : ∀ᶠ k in atTop, ∀ f ∈ c.support, (sd n)^[k] (single f (1:R)) ∈ Split R U V n :=
    (Finset.eventually_all _).mpr fun f hf => small_one hU hV (hc hf)
  obtain ⟨k,hk⟩ := all.exists
  refine ⟨k,?_⟩
  rw [← Module.End.pow_apply] at *
  refine map_mem (s := (c.support : Set C(Simp n,X))) ((sd n)^k) (fun f hf => ?_)
    (Finsupp.mem_supported_support R c)
  rw [Module.End.pow_apply]
  exact hk f hf

lemma split_le {U V : Set X} : Split R U V n ≤ On R (U ∪ V) n :=
  sup_le (on_mono subset_union_left) (on_mono subset_union_right)
lemma split_map {U V : Set X} {L : Ch R n X →ₗ[R] Ch R k X}
    (h : ∀ A, ∀ c ∈ On R A n, L c ∈ On R A k) {c : Ch R n X} (hc : c ∈ Split R U V n) :
    L c ∈ Split R U V k := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hc
  rw [map_add]
  exact Submodule.add_mem_sup (h _ a ha) (h _ b hb)

lemma bd_sub (a b : Ch R (n+1) X) : bd (a-b) = bd a - bd b := map_sub _ _ _
lemma bd_add (a b : Ch R (n+1) X) : bd (a+b) = bd a + bd b := map_add _ _ _
lemma bd_neg (a : Ch R (n+1) X) : bd (-a) = -bd a := map_neg _ _
lemma bd_smul (r : R) (a : Ch R (n+1) X) : bd (r•a) = r • bd a := map_smul _ _ _

/-- A chain whose boundary is already cut can be cut without changing its boundary. -/
theorem cut_relative {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {c : Ch R (n+1) X}
    (hc : c ∈ On R (U ∪ V) (n+1)) (hb : bd c ∈ Split R U V n) :
    ∃ u ∈ Split R U V (n+1), ∃ e ∈ On R (U ∪ V) (n+2), c - u = bd e := by
  obtain ⟨k,hk⟩ := small hU hV hc
  induction k generalizing c with
  | zero => exact ⟨c,hk,0,Submodule.zero_mem _,by rw [sub_self,map_zero]⟩
  | succ k ih =>
    obtain ⟨u,hu,e,he,eq⟩ := ih (sd_on hc) (by
      rw [sd_bd]; exact split_map (fun _ _ => sd_on) hb) hk
    refine ⟨u + tie n (bd c),Submodule.add_mem _ hu (split_map (fun _ _ => tie_on) hb),
      e + tie (n+1) c,Submodule.add_mem _ he (tie_on hc),?_⟩
    rw [bd_add,← eq,eq_sub_of_add_eq (tie_bd c)]
    abel
theorem cut_points {U V : Set X} {c : Ch R 0 X} (hc : c ∈ On R (U ∪ V) 0) : c ∈ Split R U V 0 := by
  refine map_mem (LinearMap.id) (fun f hf => ?_) hc
  have same (w : Simp 0) : w = corner 0 := Subtype.ext (funext fun i => by
    have a := w.2.2
    have b := (corner 0 : Simp 0).2.2
    rw [Fin.sum_univ_one] at a b
    rw [show i = 0 from Fin.ext (by omega)]; exact a.trans b.symm)
  rcases hf (corner 0) with h | h
  · exact Submodule.mem_sup_left (one_on fun w => same w ▸ h)
  · exact Submodule.mem_sup_right (one_on fun w => same w ▸ h)

end
end Kinsey.TopologyOfSurfaces.Chapter09.Small
