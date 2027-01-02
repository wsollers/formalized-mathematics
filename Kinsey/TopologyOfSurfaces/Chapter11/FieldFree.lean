import Kinsey.TopologyOfSurfaces.Chapter11.SiteIndex
import Kinsey.TopologyOfSurfaces.Chapter11.Scatter

/-! On a compact smooth manifold every tangent field with finitely many zeros
has the same index sum. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set Filter
open scoped Topology ContDiff
noncomputable section

variable {m N : ℕ} {M : Set (Point N)}

/-- Pass from `v` to `w` as the weight goes from zero to one. -/
def blend (l : M → ℝ) (v w : M → Point N) (p : M) : Point N := (1-l p) • v p + l p • w p

lemma blend_off {l : M → ℝ} {v w : M → Point N} {p : M} (e : l p = 0) : blend l v w p = v p := by
  rw [blend,e,sub_zero,one_smul,zero_smul,add_zero]
lemma blend_on {l : M → ℝ} {v w : M → Point N} {p : M} (e : l p = 1) : blend l v w p = w p := by
  rw [blend,e,sub_self,one_smul,zero_smul,zero_add]
lemma blend_near {l : M → ℝ} {v w : M → Point N} {p : M} (h : 0 ≤ l p ∧ l p ≤ 1) :
    ‖blend l v w p - w p‖ = (1-l p) * ‖v p - w p‖ := by
  have : blend l v w p - w p = (1-l p) • (v p - w p) := by rw [blend]; module
  rw [this,norm_smul,Real.norm_of_nonneg (by linarith)]
lemma blend_le {l : M → ℝ} {v w : M → Point N} {p : M} (h : 0 ≤ l p ∧ l p ≤ 1) :
    ‖blend l v w p - w p‖ ≤ ‖v p - w p‖ := by
  rw [blend_near h]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

lemma blend_tangent {n : ℕ} {h : SmoothSubmanifold n M} {v w : M → Point N} {l : M → ℝ}
    (hl : Continuous l) (hv : TangentVectorField h v) (hw : TangentVectorField h w) :
    TangentVectorField h (blend l v w) :=
  ⟨((continuous_const.sub hl).smul hv.1).add (hl.smul hw.1),fun p =>
    tangent_mix h p (hv.2 p) (hw.2 p) _ _⟩

/-- The tangent field with given chart coordinates, zero outside the chart. -/
def Window.push {n : ℕ} (τ : Window n M) (f : Point n → Point n) : M → Point N :=
  τ.spread fun y => τ.slope y (f y)

lemma Window.push_tangent {n : ℕ} (h : SmoothSubmanifold n M) (τ : Window n M)
    {f : Point n → Point n} (hf : Continuous f) {R : ℝ} (off : ∀ y, R ≤ ‖y‖ → f y = 0) :
    TangentVectorField h (τ.push f) := by
  refine ⟨τ.spread_cont (τ.slope_cont.clm_apply hf) (R := R) fun y hy => by
    rw [off y hy,map_zero],fun p => ?_⟩
  by_cases k : p ∈ range τ.map
  · obtain ⟨y,rfl⟩ := k
    rw [Window.push,τ.spread_at,τ.planes]
    exact ⟨f y,rfl⟩
  · rw [Window.push,τ.spread_off _ k]
    obtain ⟨W,hW⟩ := window_exists h p
    rw [← hW,W.planes]
    exact Submodule.zero_mem _

/-- A shell free of finitely many points. -/
lemma free_shell {n : ℕ} {S : Set (Point n)} (hS : S.Finite) :
    ∃ r R : ℝ, 2 < r ∧ r < R ∧ R < 3 ∧ ∀ y ∈ S, ¬(r ≤ ‖y‖ ∧ ‖y‖ ≤ R) := by
  have fin := hS.image norm
  obtain ⟨R,hR,out⟩ := (Ioo_infinite (show (2:ℝ) < 3 by norm_num)).exists_notMem_finset fin.toFinset
  rw [fin.mem_toFinset] at out
  obtain ⟨e,he,sub⟩ := nhds_basis_closedBall.mem_iff.mp (fin.isClosed.isOpen_compl.mem_nhds out)
  have a : max (R-e) ((2+R)/2) < R := max_lt (by linarith) (by linarith [hR.1])
  refine ⟨max (R-e) ((2+R)/2),R,lt_max_of_lt_right (by linarith [hR.1]),a,hR.2,?_⟩
  intro y hy k
  refine sub (?_ : ‖y‖ ∈ closedBall R e) ⟨y,hy,rfl⟩
  rw [mem_closedBall,Real.dist_eq,abs_le]
  exact ⟨by linarith [(le_max_left _ _).trans k.1],by linarith [k.2]⟩

variable (h : SmoothSubmanifold (m+1+1) M)

/-- In one chart a field is moved as close as we like to another, without
changing its index sum. -/
lemma approach_step {v w : M → Point N} (hv : TangentVectorField h v) (hw : TangentVectorField h w)
    (fv : {p | v p = 0}.Finite) (τ : Window (m+1+1) M) {ε : ℝ} (hε : 0 < ε) :
    ∃ v', TangentVectorField h v' ∧ {p | v' p = 0}.Finite ∧ total h v' = total h v ∧
      (∀ p, ‖v' p - w p‖ < ‖v p - w p‖ + ε) ∧
      ∀ p ∈ τ.map '' closedBall 0 1, ‖v' p - w p‖ < ε := by
  have two : (1:ℝ) < 2 := by norm_num
  let u := blend (τ.cutoff 1 2) v w
  have hu : TangentVectorField h u := blend_tangent (τ.cutoff_cont two) hv hw
  have uv {p : M} (hp : p ∉ τ.map '' ball 0 2) : u p = v p := blend_off (τ.cutoff_zero two hp)
  obtain ⟨r,R,r2,rR,R3,shell⟩ := free_shell (fv.preimage τ.opened.injective.injOn)
  have outer {y : Space m} (hy : 2 ≤ ‖y‖) : τ.map y ∉ τ.map '' ball 0 2 := by
    rintro ⟨a,ha,e⟩
    rw [τ.opened.injective e,mem_ball_zero_iff] at ha
    linarith
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space m) 3).exists_bound_of_continuousOn
    τ.slope_cont.continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  obtain ⟨V,cV,same,close,fin⟩ := scatter (τ.pull_cont hu.1) rR (fun y a b e => by
    have k := (τ.pull_zero y (hu.2 _)).mp e
    rw [uv (outer (by linarith))] at k
    exact shell y k ⟨a,b⟩) (div_pos hε (show 0 < C+1 by linarith))
  let f (y : Space m) : Space m := V y - τ.pull u y
  have f0 (y) (hy : R ≤ ‖y‖) : f y = 0 := sub_eq_zero.mpr (same y hy)
  have hp := τ.push_tangent h (cV.sub (τ.pull_cont hu.1)) f0
  let v' (p : M) : Point N := u p + τ.push f p
  have far {p : M} (hp : p ∉ τ.map '' ball 0 R) : v' p = v p := by
    change u p + τ.push f p = v p
    rw [Window.push,τ.spread_far (fun y hy => by rw [f0 y hy,map_zero]) hp,add_zero]
    exact uv fun k => hp (image_mono (ball_subset_ball (by linarith)) k)
  have at' (y : Space m) : v' (τ.map y) = τ.slope y (V y) := by
    change u (τ.map y) + τ.push f (τ.map y) = _
    rw [Window.push,τ.spread_at,map_sub,τ.slope_pull y (hu.2 _),add_sub_cancel]
  have small (p : M) : ‖τ.push f p‖ < ε := by
    by_cases k : p ∈ τ.map '' ball 0 R
    · obtain ⟨y,hy,rfl⟩ := k
      have l := mem_ball_zero_iff.mp hy
      rw [Window.push,τ.spread_at]
      have a := (τ.slope y).le_opNorm (f y)
      have b := hC y (mem_closedBall_zero_iff.mpr (by linarith))
      have c := close y
      rw [lt_div_iff₀ (by linarith)] at c
      have d := mul_le_mul_of_nonneg_right b (norm_nonneg (f y))
      have e : ‖f y‖ * (C+1) < ε := c
      nlinarith [norm_nonneg (f y)]
    · rw [Window.push,τ.spread_far (fun y hy => by rw [f0 y hy,map_zero]) k,norm_zero]
      exact hε
  have hv' : TangentVectorField h v' := ⟨hu.1.add hp.1,fun p => by
    have := tangent_mix h p (hu.2 p) (hp.2 p) 1 1
    rwa [one_smul,one_smul] at this⟩
  have fv' : {p | v' p = 0}.Finite := by
    refine ((fin.image τ.map).union fv).subset fun p (e : v' p = 0) => ?_
    by_cases k : p ∈ τ.map '' ball 0 R
    · obtain ⟨y,hy,rfl⟩ := k
      rw [at'] at e
      exact Or.inl ⟨y,⟨(mem_ball_zero_iff.mp hy).le,τ.slope_inj y (e.trans (map_zero _).symm)⟩,rfl⟩
    · exact Or.inr ((far k).symm.trans e)
  have split (p : M) : v' p - w p = (u p - w p) + τ.push f p := add_sub_right_comm _ _ _
  refine ⟨v',hv',fv',?_,fun p => ?_,fun p hp => ?_⟩
  · exact (total_swap h hv hv' fv fv' τ (by linarith) (fun p hp => (far hp).symm) fun y e z =>
      shell y z ⟨by linarith,e.le⟩).symm
  · rw [split]
    have := blend_le (v := v) (w := w) (τ.cutoff_range 1 2 p)
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt this (small p))
  · have : u p = w p := blend_on (τ.cutoff_one two hp)
    rw [split,this,sub_self,zero_add]
    exact small p

lemma approach [CompactSpace M] {v w : M → Point N} (hv : TangentVectorField h v)
    (hw : TangentVectorField h w) (fv : {p | v p = 0}.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ v', TangentVectorField h v' ∧ {p | v' p = 0}.Finite ∧ total h v' = total h v ∧
      ∀ p, ‖v' p - w p‖ < ε := by
  classical
  choose τ hτ using window_exists h
  obtain ⟨t,ht⟩ := CompactSpace.elim_nhds_subcover (fun p => (τ p).map '' closedBall 0 1) fun p => by
    have := (τ p).opened.image_mem_nhds.mpr (closedBall_mem_nhds (0 : Space m) one_pos)
    rwa [hτ] at this
  suffices ∀ s : Finset M, ∀ ε : ℝ, 0 < ε → ∃ v', TangentVectorField h v' ∧
      {p | v' p = 0}.Finite ∧ total h v' = total h v ∧
      ∀ q ∈ s, ∀ p ∈ (τ q).map '' closedBall 0 1, ‖v' p - w p‖ < ε by
    obtain ⟨v',a,b,c,d⟩ := this t ε hε
    refine ⟨v',a,b,c,fun p => ?_⟩
    have : p ∈ ⋃ x ∈ t, (τ x).map '' closedBall 0 1 := ht ▸ mem_univ p
    simp only [mem_iUnion,exists_prop] at this
    obtain ⟨q,hq,k⟩ := this
    exact d q hq p k
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun ε _ => ⟨v,hv,fv,rfl,fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q s _ ih =>
    intro ε hε
    obtain ⟨u,a,b,c,d⟩ := ih (ε/2) (half_pos hε)
    obtain ⟨v',a',b',c',d',e'⟩ := approach_step h a hw b (τ q) (half_pos hε)
    refine ⟨v',a',b',c'.trans c,fun x hx p hp => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (e' p hp).trans (half_lt_self hε)
    · linarith [d' p,d x hx p hp]

/-- The index sum of a tangent field with finitely many zeros is the same for
all such fields. -/
theorem total_free [CompactSpace M] {v w : M → Point N} (hv : TangentVectorField h v)
    (hw : TangentVectorField h w) (fv : {p | v p = 0}.Finite) (fw : {p | w p = 0}.Finite) :
    total h v = total h w := by
  classical
  choose τ hτ using window_exists h
  have ex (q : M) : ∃ ρ : ℝ, 0 < ρ ∧ Alone ((τ q).pull w) 0 ρ :=
    (τ q).alone hw.2 (lone_of fw _)
  choose ρ hρ al using ex
  let Z := fw.toFinset
  let inner (q : M) : Set M := (τ q).map '' ball 0 (ρ q/2)
  let ring (q : M) : Set M := (τ q).map '' (closedBall 0 (ρ q) \ ball 0 (ρ q/2))
  have half (q) : ρ q/2 < ρ q := half_lt_self (hρ q)
  have oi (q) : IsOpen (inner q) := (τ q).opened.isOpenMap _ isOpen_ball
  let K : Set M := (⋃ q ∈ Z, ring q) ∪ (⋃ q ∈ Z, inner q)ᶜ
  have cK : IsCompact K := by
    refine (Z.isCompact_biUnion fun q _ => ?_).union
      (isOpen_biUnion fun q _ => oi q).isClosed_compl.isCompact
    exact ((isCompact_closedBall _ _).diff isOpen_ball).image (τ q).opened.continuous
  have K0 (p) (hp : p ∈ K) : w p ≠ 0 := by
    intro e
    rcases hp with hp | hp
    · simp only [mem_iUnion,exists_prop] at hp
      obtain ⟨q,-,y,hy,rfl⟩ := hp
      have := al q y hy.1 (((τ q).pull_zero y (hw.2 _)).mpr e)
      refine hy.2 ?_
      rw [this]
      exact mem_ball_self (half_pos (hρ q))
    · refine hp (mem_biUnion (fw.mem_toFinset.mpr e) ⟨0,mem_ball_self (half_pos (hρ p)),hτ p⟩)
  obtain ⟨ε,hε,low⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, ε ≤ ‖w p‖ := by
    rcases K.eq_empty_or_nonempty with e | ne
    · exact ⟨1,one_pos,fun p hp => by rw [e] at hp; exact hp.elim⟩
    · obtain ⟨a,ha,k⟩ := cK.exists_isMinOn ne hw.1.norm.continuousOn
      exact ⟨_,norm_pos_iff.mpr (K0 a ha),fun p hp => k hp⟩
  obtain ⟨v₁,h₁,f₁,t₁,n₁⟩ := approach h hv hw fv hε
  have free {u : M → Point N} {p : M} (near : ‖u p - w p‖ < ε) (hp : p ∈ K) : u p ≠ 0 := by
    intro e
    rw [e,zero_sub,norm_neg] at near
    exact (near.trans_le (low p hp)).false
  have key : ∀ s ⊆ Z, ∃ u, TangentVectorField h u ∧ {p | u p = 0}.Finite ∧
      total h u = total h v ∧ (∀ p, ‖u p - w p‖ < ε) ∧ ∀ q ∈ s, ∀ p ∈ inner q, u p = w p := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨v₁,h₁,f₁,t₁,n₁,fun q hq => absurd hq (Finset.notMem_empty q)⟩
    | insert q s _ ih =>
      intro sub
      have qZ := sub (Finset.mem_insert_self q s)
      obtain ⟨u,hu,fu,tu,nu,eu⟩ := ih fun x hx => sub (Finset.mem_insert_of_mem hx)
      let l := (τ q).cutoff (ρ q/2) (ρ q)
      have rl := (τ q).cutoff_range (ρ q/2) (ρ q)
      have hb : TangentVectorField h (blend l u w) := blend_tangent ((τ q).cutoff_cont (half q)) hu hw
      have nb (p) : ‖blend l u w p - w p‖ < ε := (blend_le (rl p)).trans_lt (nu p)
      have off (p) (hp : p ∉ (τ q).map '' ball 0 (ρ q)) : blend l u w p = u p :=
        blend_off ((τ q).cutoff_zero (half q) hp)
      have on (p) (hp : p ∈ inner q) : blend l u w p = w p :=
        blend_on ((τ q).cutoff_one (half q) (image_mono ball_subset_closedBall hp))
      have fb : {p | blend l u w p = 0}.Finite := by
        refine (fw.union fu).subset fun p (e : blend l u w p = 0) => ?_
        by_cases a : p ∈ inner q
        · exact Or.inl ((on p a).symm.trans e)
        by_cases b : p ∈ (τ q).map '' ball 0 (ρ q)
        · obtain ⟨y,hy,rfl⟩ := b
          refine (free (nb _) (Or.inl (mem_biUnion qZ ⟨y,⟨ball_subset_closedBall hy,?_⟩,rfl⟩)) e).elim
          exact fun k => a ⟨y,k,rfl⟩
        · exact Or.inr ((off p b).symm.trans e)
      refine ⟨_,hb,fb,?_,nb,fun x hx p hp => ?_⟩
      · refine (total_swap h hu hb fu fb (τ q) (hρ q) (fun p hp => (off p hp).symm) fun y e => ?_).symm.trans tu
        refine free (nu _) (Or.inl (mem_biUnion qZ ⟨y,⟨mem_closedBall_zero_iff.mpr e.le,fun k => ?_⟩,rfl⟩))
        have := mem_ball_zero_iff.mp k
        linarith [half q]
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact on p hp
        · rw [blend,eu x hx p hp]
          module
  obtain ⟨u,hu,-,tu,nu,eu⟩ := key Z subset_rfl
  rw [← tu]
  refine total_same h hu hw fun p hp => ?_
  have out : p ∉ K := by
    intro k
    rcases hp with e | e
    · exact free (nu p) k e
    · exact K0 p k e
  have : p ∈ ⋃ q ∈ Z, inner q := by
    by_contra k
    exact out (Or.inr k)
  simp only [mem_iUnion,exists_prop] at this
  obtain ⟨q,hq,k⟩ := this
  filter_upwards [(oi q).mem_nhds k] with x hx using eu q hq x hx

end
end Kinsey.TopologyOfSurfaces.Chapter11
