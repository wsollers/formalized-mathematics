import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.WeakClosure
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Compactness for the regularized Hartogs–Bochner solutions (p. 128)

Bounded coefficients with a common compact support give a common
modulus of continuity on each compact set. Use the plane formula on
p. 133 along each coordinate. Translating the evaluation point then
translates an integrable kernel. Its translations are continuous in L¹.
Arzelà–Ascoli gives a locally uniformly convergent subsequence.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.HartogsBochner
open Chapter01 Chapter02 Chapter04 Complex Set Filter Metric MeasureTheory
open scoped Topology ContDiff Real Manifold Convolution
variable {n : ℕ} {U M : Set (Space n)} {p : Space n} {f F G : Space n → ℂ}
  {r : Space n → ℝ}

def invDisk (R : ℝ) : ℂ → ℂ := (ball 0 R).indicator fun z => z⁻¹

lemma invDiskIntegrable (R : ℝ) : Integrable (invDisk R) :=
  (inverse_weight R).mono' ((measurable_id.inv.indicator measurableSet_ball).aestronglyMeasurable)
    (Eventually.of_forall fun w => by
      by_cases hw : w ∈ ball (0:ℂ) R <;> simp [invDisk,hw])

def variation (R : ℝ) (z : ℂ) :=
  ∫ w : ℂ, ‖invDisk R (w-z) - invDisk R w‖

lemma variationLimit (R : ℝ) : Tendsto (variation R) (𝓝 0) (𝓝 0) := by
  let g : ℂ → C(ℂ,ℂ) := fun z => ⟨fun w => w-z,continuous_id.sub continuous_const⟩
  have c : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.sub continuous_fst)
  let K := (invDiskIntegrable R).toL1 (invDisk R)
  let T := fun z : ℂ => Lp.compMeasurePreserving (g z) (measurePreserving_sub_right volume z) K
  have h : Continuous T := continuous_const.compMeasurePreservingLp c
    (fun z => measurePreserving_sub_right volume z) (by simp)
  have e (z : ℂ) : variation R z = dist (T z) K := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving K (measurePreserving_sub_right volume z),
      (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae
        (invDiskIntegrable R).coeFn_toL1,(invDiskIntegrable R).coeFn_toL1] with w e a b
    change T z w = K (w-z) at e
    rw [dist_eq_norm_sub,e,show K (w-z) = _ from a,show K w = _ from b]
  have ht := (h.dist (continuous_const (y := K))).continuousAt (x := 0) |>.tendsto
  have eq : variation R 0 = 0 := by simp [variation]
  rw [show variation R = _ from funext e]
  rw [e] at eq
  exact eq ▸ ht

variable {R C : ℝ}

-- Data supported in the ball of radius R only sample w with
-- ‖w‖ < R + ‖x‖ in the directional integral.
lemma truncatePotential (i : Fin n) (a : ContDiff ℝ 1 F) (k : HasCompactSupport F)
    (h : ∀ i x, R ≤ ‖x‖ → B i F x = 0)
    {x : Space n} {S : ℝ} (s : R + ‖x‖ ≤ S) :
    F x = -(π:ℂ)⁻¹ * ∫ w, invDisk S w * B i F (x + axis i w) := by
  refine (p133_l63 (axis_norm i) a k x).symm.trans (congrArg (-(π:ℂ)⁻¹ * ·) ?_)
  apply integral_congr_ae
  filter_upwards with w
  change w⁻¹ * B i F _ = _
  by_cases mem : w ∈ ball (0:ℂ) S
  · rw [invDisk,indicator_of_mem mem]
  have bd : R ≤ ‖x + axis i w‖ := by
    have t : ‖w‖ ≤ ‖x + axis i w‖ + ‖x‖ := by
      simpa [axis_norm] using norm_sub_le (x + axis i w) x
    have ne := not_lt.mp (mt mem_ball_zero_iff.mpr mem)
    linarith
  rw [h i _ bd,mul_zero,mul_zero]

-- Move the increment to the kernel. The bound now involves only the
-- L¹ translation error and a common bound on the data.
lemma axisVariation (i : Fin n) (a : ContDiff ℝ 1 F) (k : HasCompactSupport F)
    (h : ∀ i x, R ≤ ‖x‖ → B i F x = 0) (b : ∀ i x, ‖B i F x‖ ≤ C)
    {x : Space n} {z : ℂ} {S : ℝ} (s : R + ‖x‖ ≤ S) (t : R + ‖x + axis i z‖ ≤ S) :
    dist (F (x + axis i z)) (F x) ≤ ‖-(π:ℂ)⁻¹‖ * (variation S z * C) := by
  have c : Continuous (fun w => B i F (x + axis i w)) := (continuousBar a i).comp (continuous_const (y := x) |>.add (axis i).continuous)
  have int {A : ℂ → ℂ} (u : Integrable A) :
      Integrable (fun w => A w * B i F (x + axis i w)) :=
    (u.norm.mul_const C).mono' (f := fun w => A w * B i F (x + axis i w)) (u.aestronglyMeasurable.mul (c.aestronglyMeasurable (μ := volume)))
      (Eventually.of_forall fun w => by rw [norm_mul];exact mul_le_mul_of_nonneg_left (b i _) (norm_nonneg _))
  rw [dist_eq_norm_sub,truncatePotential i a k h t,truncatePotential i a k h s,← mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← integral_sub_right_eq_self (fun w => invDisk S w * B i F (x + axis i z + axis i w)) z]
  simp_rw [map_sub]
  have eq (w : ℂ) : x + axis i z + (axis i w - axis i z) = x + axis i w := by abel
  simp_rw [eq]
  rw [← integral_sub (int ((invDiskIntegrable S).comp_sub_right z)) (int (invDiskIntegrable S)),variation,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((((invDiskIntegrable S).comp_sub_right z).sub
    (invDiskIntegrable S)).norm.mul_const C)
  filter_upwards with w
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (b i _) (norm_nonneg _)

variable {P : ℕ → Space n → ℂ}

-- Change finitely many coordinates one at a time. All intermediate
-- points remain near x when y is sufficiently close to x.
lemma equicontinuity (a : ∀ m, ContDiff ℝ 1 (P m)) (k : ∀ m, HasCompactSupport (P m))
    (h : ∀ m i x, R ≤ ‖x‖ → B i (P m) x = 0) (b : ∀ m i x, ‖B i (P m) x‖ ≤ C) :
    Equicontinuous P := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε pos
  let S := R + ‖x‖ + 1
  let shift (s : Finset (Fin n)) (y : Space n) := x + ∑ i ∈ s, axis i (y i - x i)
  have small (s : Finset (Fin n)) :
      ∀ᶠ y in 𝓝 x, R + ‖shift s y‖ ≤ S := by
    have c : Continuous (shift s) := by unfold shift;fun_prop
    have bound : R + ‖shift s x‖ < S := by simp [shift,S]
    exact ((continuous_const.add c.norm).continuousAt.tendsto.eventually
      (gt_mem_nhds bound)).mono fun _ h => h.le
  have step (s : Finset (Fin n)) (ε : ℝ) (pos : 0 < ε) :
      ∀ᶠ y in 𝓝 x, ∀ m, dist (P m (shift s y)) (P m x) < ε := by
    induction s using Finset.induction_on generalizing ε with
    | empty => simp [shift,pos]
    | @insert i s hi ih =>
      have t : Tendsto (fun y => y i - x i) (𝓝 x) (𝓝 0) := by
        simpa using ((continuous_apply i).continuousAt (x := x)).tendsto.sub_const (x i)
      have near : Tendsto (fun y => ‖-(π:ℂ)⁻¹‖ * (variation S (y i - x i) * C))
          (𝓝 x) (𝓝 0) := by
        simpa using (((variationLimit S).comp t).mul_const C).const_mul ‖-(π:ℂ)⁻¹‖
      filter_upwards [ih (ε/2) (by positivity),small s,small (insert i s),
        near.eventually (gt_mem_nhds (half_pos pos))] with y hy hs ht hv m
      have e : shift (insert i s) y = shift s y + axis i (y i - x i) := by
        unfold shift
        rw [Finset.sum_insert hi]
        abel
      rw [e] at ht ⊢
      exact lt_of_le_of_lt (dist_triangle _ (P m (shift s y)) _) ((add_lt_add
        ((axisVariation i (a m) (k m) (h m) (b m) hs ht).trans_lt hv) (hy m)).trans_eq
          (add_halves ε))
  filter_upwards [step Finset.univ ε pos] with y hy m
  have eq : shift Finset.univ y = y := by
    ext i
    simp [shift,axis_eq,Finset.sum_apply,Pi.single_apply]
  simpa only [eq,dist_comm] using hy m

lemma localBound (i : Fin n) (a : ∀ m, ContDiff ℝ 1 (P m)) (k : ∀ m, HasCompactSupport (P m))
    (h : ∀ m i x, R ≤ ‖x‖ → B i (P m) x = 0) (b : ∀ m i x, ‖B i (P m) x‖ ≤ C) (x : Space n) :
    ∃ D, ∀ m, ‖P m x‖ ≤ D := by
  let S := R + ‖x‖
  refine ⟨‖-(π:ℂ)⁻¹‖ * (∫ w, ‖invDisk S w‖ * C),fun m => ?_⟩
  rw [truncatePotential i (a m) (k m) (h m) (le_refl S),norm_mul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le ((invDiskIntegrable S).norm.mul_const C)
    (Eventually.of_forall fun w => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (b m i _) (norm_nonneg _)

open Topology Function
-- Use the compact-open form of Arzelà–Ascoli on the whole space.
lemma extractSubsequence (i : Fin n) (a : ∀ m, ContDiff ℝ 1 (P m)) (k : ∀ m, HasCompactSupport (P m))
    (h : ∀ m i x, R ≤ ‖x‖ → B i (P m) x = 0) (b : ∀ m i x, ‖B i (P m) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (W : Space n → ℂ), StrictMono φ ∧ Continuous W ∧
      TendstoLocallyUniformly (P ∘ φ) W atTop := by
  let f (m : ℕ) : C(Space n, ℂ) := ⟨P m,(a m).continuous⟩
  have eq : Equicontinuous (fun q : ↥(range f) => (q.val : Space n → ℂ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε pos
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (equicontinuity a k h b x) ε pos] with y hy
    rintro ⟨_,m,rfl⟩
    exact hy m
  have embed : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact
      (α := Space n) (β := ℂ)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
  have cm : IsCompact (closure (range f)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set (Space n) | IsCompact K}) (F := fun g : C(Space n,ℂ) => (g : Space n → ℂ))
      (fun _ h => h) embed (fun K _ => eq.equicontinuousOn K) ?_
    intro _ _ x _
    obtain ⟨D,d⟩ := localBound i a k h b x
    refine ⟨closedBall 0 D,isCompact_closedBall _ _,?_⟩
    rintro _ ⟨m,rfl⟩
    exact mem_closedBall_zero_iff.mpr (d m)
  obtain ⟨g,_,φ,s,t⟩ := cm.tendsto_subseq (x := f) fun m => subset_closure (mem_range_self m)
  exact ⟨φ,g,s,g.continuous,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp t⟩

def mollifier (n : ℕ) (m : ℕ) : ContDiffBump (0 : Space n) where
  rIn := (1 / ((m:ℝ) + 1)) / 2
  rOut := 1 / ((m:ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

def kernel (n : ℕ) (m : ℕ) : Space n → ℂ := ofRealCLM ∘ (mollifier n m).normed volume

lemma kernelSmooth (n m : ℕ) : ContDiff ℝ ∞ (kernel n m) :=
  ofRealCLM.contDiff.comp (mollifier n m).contDiff_normed

lemma kernelSmall (m : ℕ) {x : Space n} (h : kernel n m x ≠ 0) :
    ‖x‖ < (mollifier n m).rOut := by
  have mem : x ∈ support ((mollifier n m).normed volume) := by
    intro z
    apply h
    rw [kernel,comp_apply,z,map_zero]
  rwa [(mollifier n m).support_normed_eq,mem_ball_zero_iff] at mem

lemma kernelCompact (n m : ℕ) : HasCompactSupport (kernel n m) :=
  compact_by_bound (R := (mollifier n m).rOut) fun _ hx => by
    by_contra ne
    exact (kernelSmall m ne).not_ge hx

lemma kernelNorm (n m : ℕ) (x : Space n) : ‖kernel n m x‖ = (mollifier n m).normed volume x := by
  rw [kernel,comp_apply,ofRealCLM_apply,norm_real,Real.norm_eq_abs,
    abs_of_nonneg ((mollifier n m).nonneg_normed x)]

lemma dataBound {i : Fin n} (m : ℕ) (x : Space n) (b : ∀ y ∈ U, ‖B i F y‖ ≤ C) (p : 0 ≤ C) :
    ‖smoothData U F (kernel n m) i x‖ ≤ C := by
  rw [smoothData,convolution_eq_swap]
  refine le_trans (norm_integral_le_of_norm_le
    (((mollifier n m).integrable_normed (μ := volume)).const_mul C) ?_) ?_
  case refine_2 => rw [integral_const_mul,ContDiffBump.integral_normed,mul_one]
  filter_upwards with y
  change ‖barredData U F i (x-y) * kernel n m y‖ ≤ _
  rw [norm_mul,kernelNorm]
  refine mul_le_mul_of_nonneg_right ?_ ((mollifier n m).nonneg_normed y)
  by_cases hy : x - y ∈ U
  · simpa [barredData,hy] using b _ hy
  simpa [barredData,hy] using p

variable (d : BoundaryData U r)
include d
-- Radius one suffices for the largest mollifier. The solutions also
-- vanish outside a common ball. For a point with a large coordinate,
-- use the plane formula in a different coordinate to keep it fixed.
lemma extractSolution (hn : 2 ≤ n) (cr : OnceDifferentiableCR (frontier U) f)
    (a : ContDiff ℝ 1 F) (e : EqOn F f (frontier U)) :
    ∃ (φ : ℕ → ℕ) (P : ℕ → Space n → ℂ) (W : Space n → ℂ), StrictMono φ ∧
      Continuous W ∧ TendstoLocallyUniformly (P ∘ φ) W atTop ∧
      (∀ m, Solves univ (smoothData U F (kernel n m)) (P m)) ∧ HasCompactSupport W := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  choose P sol k using fun m => (smoothSolve d cr a e (kernelSmooth n m) (kernelCompact n m) hn).exists
  obtain ⟨D,pos,h⟩ := d.compact.isBounded.exists_pos_norm_lt
  have vanish (m l x) (big : D+1 ≤ ‖x‖) : B l (P m) x = 0 := by
    rw [(sol m).2 l (mem_univ _),smoothData,convolution_def]
    have z (y : Space n) : barredData U F l y * kernel n m (x-y) = 0 := by
      by_cases hy : y ∈ U
      · have t := h y (subset_closure hy)
        by_cases q : kernel n m (x-y) = 0
        · simp [q]
        have le : (mollifier n m).rOut ≤ 1 := one_div_le_one_div_of_le
          (by norm_num : (0:ℝ) < 1) (by simp) |>.trans (by norm_num)
        have u := (kernelSmall m q).trans_le le
        have v : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
        linarith
      simp [barredData,hy]
    change (∫ y, barredData U F l y * kernel n m (x-y)) = 0
    simp_rw [z,integral_zero]
  choose M bound using fun l => d.compact.exists_bound_of_continuousOn
    (continuousBar a l).continuousOn
  let A := ∑ l, |M l|
  have bd (m l x) : ‖B l (P m) x‖ ≤ A := by
    rw [(sol m).2 l (mem_univ _)]
    apply dataBound
    · exact fun y hy => (bound l y (subset_closure hy)).trans
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|)
          (fun l _ => abs_nonneg _) (Finset.mem_univ l)))
    exact Finset.sum_nonneg fun l _ => abs_nonneg _
  have reg (m) : ContDiff ℝ 1 (P m) := (contDiffOn_univ.mp (sol m).1).of_le (by simp)
  obtain ⟨φ,W,s,c,t⟩ := extractSubsequence i reg k vanish bd
  refine ⟨φ,P,W,s,c,t,sol,compact_by_bound (R := D+1) fun x big => ?_⟩
  obtain ⟨l,hl⟩ : ∃ l, D+1 ≤ ‖x l‖ := by
    by_contra! fail
    exact big.not_gt ((pi_norm_lt_iff (by positivity)).mpr fail)
  obtain ⟨q,hq⟩ : ∃ q, l ≠ q := if eq : l = i then ⟨j,eq.symm ▸ ne⟩ else ⟨i,eq⟩
  have zero (m) : P m x = 0 := by
    rw [truncatePotential q (reg m) (k m) (vanish m) (le_refl (D+1+‖x‖))]
    have z (w : ℂ) : B q (P m) (x + axis q w) = 0 := by
      apply vanish
      exact le_trans (by simpa [axis_eq,Pi.single_apply,hq] using hl :
        D+1 ≤ ‖(x + axis q w) l‖) (norm_le_pi_norm _ l)
    simp [z]
  exact tendsto_nhds_unique (t.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)) (by simp [zero])
omit d

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.HartogsBochner
