import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.PlaneUnits

/-!
# The second Cousin problem on a plane domain

The parenthesis in Exercise 4.6.6, p. 156. The text gives no proof of
this input. We first paste on compact sets, then correct the successive
solutions on an exhaustion. At both steps we apply the continuous
criterion on p. 155 using Exercise 4.4.19.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 PlaneExhaustion Set Filter Metric
open scoped Topology
namespace PlaneCousin
open PlaneUnits
variable {U : Set (Space 1)} {ι : Type*} {A : Cover U ι}
  {h : ι → ι → Space 1 → ℂ} {K L V W : Set ℂ} {v w : ι → Space 1 → ℂ}

def Compatible (A : Cover U ι) (h : ι → ι → Space 1 → ℂ)
    (V : Set ℂ) (v : ι → Space 1 → ℂ) :=
  (∀ i x, x ∈ A.W i → x 0 ∈ V → v i x ≠ 0) ∧
    ∀ i j x, x ∈ A.W i → x ∈ A.W j → x 0 ∈ V → v i x / v j x = h i j x

def Hol (A : Cover U ι) (h : ι → ι → Space 1 → ℂ)
    (V : Set ℂ) (v : ι → Space 1 → ℂ) :=
  (∀ i, DifferentiableOn ℂ (v i) (A.W i ∩ plane V)) ∧ Compatible A h V v

-- A compact piece is good when the data split holomorphically on
-- some open neighborhood of it.
def Good (A : Cover U ι) (h : ι → ι → Space 1 → ℂ) (K : Set ℂ) :=
  ∃ V v, IsOpen V ∧ V ⊆ point ⁻¹' U ∧ K ⊆ V ∧ Hol A h V v

-- Restrict the original cover and apply the continuous criterion there.
lemma improve (cocycle : definition_4_6_7 A h) (openV : IsOpen V) (insideV : V ⊆ point ⁻¹' U)
    (c : ∀ i, ContinuousOn (v i) (A.W i ∩ plane V))
    (compatible : Compatible A h V v) : ∃ w, Hol A h V w := by
  let B : Cover (plane V) ι := ⟨fun i => A.W i ∩ plane V, fun i =>
    (A.op i).inter (plane_open openV),fun _ => inter_subset_right, fun x hx => by
      have u : point (x 0) ∈ U := insideV hx
      rw [recover] at u
      obtain ⟨i,hi⟩ := A.hit x u
      exact ⟨i,hi,hx⟩⟩
  have data : definition_4_6_7 B h :=
    ⟨fun i j => (cocycle.1 i j).mono fun _ hx => ⟨hx.1.1,hx.2.1⟩,
      fun i j x a b => cocycle.2.1 i j x a.1 b.1,
      fun i j k x a b c => cocycle.2.2 i j k x a.1 b.1 c.1⟩
  obtain ⟨w,hol,nonzero,eq⟩ := p155_l25 (plane_open openV) (vanishing (plane_open openV))
    data (v := v) c (fun i x hx => compatible.1 i x hx.1 hx.2)
      (fun i j x hx => compatible.2 i j x hx.1.1 hx.2.1 hx.1.2)
  exact ⟨w,hol,fun i x a b => nonzero i x ⟨a,b⟩, fun i j _ a b t => eq i j ⟨⟨a,t⟩,b,t⟩⟩

-- Transitions cancel in the ratio of two solutions. The resulting
-- function is a single holomorphic unit on the whole overlap.
lemma quotient (openV : IsOpen V) (openW : IsOpen W) (sub : V ⊆ point ⁻¹' U)
    (first : Hol A h V v) (second : Hol A h W w) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (V ∩ W) ∧ (∀ z ∈ V ∩ W, f z ≠ 0) ∧
      ∀ i x, x ∈ A.W i → x 0 ∈ V → x 0 ∈ W → f (x 0) = v i x / w i x := by
  let S (i : ι) := (point ⁻¹' A.W i) ∩ (V ∩ W)
  let F (i : ι) (z : ℂ) := v i (point z) / w i (point z)
  have pointHol : Differentiable ℂ point := by unfold point; fun_prop
  obtain ⟨f,agrees⟩ := glue S F (by
    intro i j z hz
    obtain ⟨⟨hi,hv,hw⟩,hj,_⟩ := hz
    have eq := (first.2.2 i j (point z) hi hj hv).trans (second.2.2 i j (point z) hi hj hw).symm
    exact (div_eq_div_iff (second.2.1 i _ hi hw) (second.2.1 j _ hj hw)).mpr
      (by rw [mul_comm (v j _)]; exact (div_eq_div_iff (first.2.1 j _ hj hv)
        (second.2.1 j _ hj hw)).mp eq))
  refine ⟨f,fun z hz => ?_,fun z hz => ?_,fun i x hi hv hw => ?_⟩
  · obtain ⟨i,hi⟩ := A.hit (point z) (sub hz.1)
    have openS : IsOpen (S i) := ((A.op i).preimage pointHol.continuous).inter (openV.inter openW)
    have df : DifferentiableOn ℂ (F i) (S i) :=
      ((first.1 i).comp pointHol.differentiableOn fun _ h => ⟨h.1,h.2.1⟩).div
        ((second.1 i).comp pointHol.differentiableOn fun _ h => ⟨h.1,h.2.2⟩)
        (fun _ h => second.2.1 i _ h.1 h.2.2)
    exact ((df.congr (agrees i)).differentiableAt (openS.mem_nhds ⟨hi,hz⟩)).differentiableWithinAt
  · obtain ⟨i,hi⟩ := A.hit (point z) (sub hz.1)
    rw [agrees i (show z ∈ S i from ⟨hi,hz⟩)]
    exact div_ne_zero (first.2.1 i _ hi hz.1) (second.2.1 i _ hi hz.2)
  have m : point (x 0) ∈ A.W i := by rwa [recover]
  rw [agrees i (show x 0 ∈ S i from ⟨m,hv,hw⟩)]
  simp [F,recover]

lemma adjust {a : ℂ → ℂ} (solution : Hol A h V v) (sub : K ⊆ V)
    (unit : UnitOn K a) (adjusted : ∀ i x, x ∈ A.W i → x 0 ∈ K → w i x = v i x / a (x 0)) :
    (∀ i, ContinuousOn (w i) (A.W i ∩ plane K)) ∧ Compatible A h K w := by
  refine ⟨fun i => ?_,fun i x hi hx => ?_,fun i j x hi hj hx => ?_⟩
  · apply ContinuousOn.congr _ (fun x hx => adjusted i x hx.1 hx.2)
    exact ((solution.1 i).continuousOn.mono fun _ hx => ⟨hx.1,sub hx.2⟩).div
      (unit.1.comp (continuous_apply 0).continuousOn (fun _ hx => hx.2)) (fun _ hx => unit.2 _ hx.2)
  · rw [adjusted i x hi hx]
    exact div_ne_zero (solution.2.1 _ _ hi (sub hx)) (unit.2 _ hx)
  rw [adjusted i x hi hx,adjusted j x hj hx,div_div_div_cancel_right₀ (unit.2 _ hx)]
  exact solution.2.2 _ _ _ hi hj (sub hx)

-- Thicken both pieces slightly inside their solution neighborhoods.
-- A linear factor without zeros on the intersection is a unit on at
-- least one piece. Factor the transition ratio, divide each solution
-- by the corresponding factor and paste on the open thickenings.
lemma combine (cocycle : definition_4_6_7 A h) (compactK : IsCompact K) (compactL : IsCompact L)
    (goodK : Good A h K) (goodL : Good A h L) : Good A h (K ∪ L) := by
  classical
  obtain ⟨V,v,openV,sv,kv,solV⟩ := goodK
  obtain ⟨W,w,openW,sw,lw,solW⟩ := goodL
  obtain ⟨r,pr,hr⟩ := compactK.exists_cthickening_subset_open openV kv
  obtain ⟨s,ps,hs⟩ := compactL.exists_cthickening_subset_open openW lw
  let M := cthickening r K
  let N := cthickening s L
  let D := thickening r K
  let E := thickening s L
  have dm : D ⊆ M := thickening_subset_cthickening _ _
  have en : E ⊆ N := thickening_subset_cthickening _ _
  obtain ⟨f,hol,nonzero,eq⟩ := quotient openV openW sv solV solW
  have linear (a : ℂ) (ha : a ∉ M ∩ N) : Splits M N (M ∩ N) (fun z => z - a) := by
    by_cases m : a ∈ M
    · exact right ⟨by fun_prop,fun z hz => sub_ne_zero.mpr fun e => ha ⟨m,e ▸ hz⟩⟩
    exact left ⟨by fun_prop,fun z hz => sub_ne_zero.mpr fun e => m (e ▸ hz)⟩
  obtain ⟨a,b,unitA,unitB,ratio⟩ := split (compactK.cthickening.inter compactL.cthickening) linear
    (openV.inter openW) (inter_subset_inter hr hs) hol nonzero
  let u (i : ι) (x : Space 1) := if x 0 ∈ D then v i x / a (x 0) else w i x / b (x 0)
  have first := adjust (w := u) solV (dm.trans hr)
    (a := a) ⟨unitA.1.mono dm,fun _ hx => unitA.2 _ (dm hx)⟩ (fun _ _ _ hx => if_pos hx)
  have second := adjust (w := u) solW (en.trans hs)
    (a := b) ⟨unitB.1.mono en,fun _ hx => unitB.2 _ (en hx)⟩ (by
      intro i x hi hx
      unfold u
      split_ifs with hy
      · have crossRatio := (eq i x hi (hr (dm hy)) (hs (en hx))).symm.trans
          (ratio (show x 0 ∈ M ∩ N from ⟨dm hy,en hx⟩))
        rw [div_eq_div_iff (unitA.2 _ (dm hy)) (unitB.2 _ (en hx)),mul_comm (w i x)]
        exact (div_eq_div_iff (solW.2.1 _ _ hi (hs (en hx))) (unitB.2 _ (en hx))).mp crossRatio
      rfl)
  have openUnion : IsOpen (D ∪ E) := isOpen_thickening.union isOpen_thickening
  have insideUnion := union_subset ((dm.trans hr).trans sv) ((en.trans hs).trans sw)
  obtain ⟨y,hy⟩ := improve (v := u) cocycle openUnion insideUnion (by
    intro i
    change ContinuousOn _ (A.W i ∩ (plane D ∪ plane E))
    rw [inter_union_distrib_left]
    exact (first.1 i).union_of_isOpen (second.1 i)
      ((A.op i).inter (plane_open isOpen_thickening))
      ((A.op i).inter (plane_open isOpen_thickening)))
    ⟨fun i x hi hx => hx.elim (first.2.1 i x hi) (second.2.1 i x hi),
      fun i j x hi hj hx => hx.elim (first.2.2 i j x hi hj) (second.2.2 i j x hi hj)⟩
  exact ⟨D ∪ E,y,openUnion,insideUnion,
    union_subset_union (self_subset_thickening pr _) (self_subset_thickening ps _),hy⟩

-- Start inside one chart j with the functions h i j. Compact induction
-- uses the stronger property of lying in a good compact set.
lemma compact_solution (cocycle : definition_4_6_7 A h) (compactK : IsCompact K)
    (sub : K ⊆ point ⁻¹' U) : Good A h K := by
  have largerPiece : ∃ T, IsCompact T ∧ K ⊆ T ∧ Good A h T := by
    apply compactK.induction_on (p := fun S => ∃ T, IsCompact T ∧ S ⊆ T ∧ Good A h T)
    · refine ⟨∅,isCompact_empty,Subset.rfl,∅,fun _ _ => 1,isOpen_empty,empty_subset _,Subset.rfl,
        fun _ => differentiableOn_const _,fun _ _ _ hx => ?_,fun _ _ _ _ _ hx => ?_⟩
      all_goals exact hx.elim
    · rintro S T st ⟨R,c,t,g⟩
      exact ⟨R,c,st.trans t,g⟩
    · rintro S T ⟨M,m,a,g⟩ ⟨N,n,b,k⟩
      exact ⟨M ∪ N,m.union n,union_subset_union a b,combine cocycle m n g k⟩
    intro z hz
    obtain ⟨j,hj⟩ := A.hit (point z) (sub hz)
    have o : IsOpen (point ⁻¹' A.W j) := (A.op j).preimage (by unfold point; fun_prop)
    obtain ⟨T,c,e,s⟩ := exists_compact_subset o hj
    refine ⟨T,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp e),T,c,Subset.rfl,
      point ⁻¹' A.W j,fun i => h i j,o,preimage_mono (A.sub j),s,fun i => ?_,
      fun i x hi hx => ?_,fun i k x hi hk hx => ?_⟩
    · exact (cocycle.1 i j).mono fun x hx => ⟨hx.1,by
        have t : point (x 0) ∈ A.W j := hx.2
        rwa [recover] at t⟩
    · change point (x 0) ∈ A.W j at hx
      rw [recover] at hx
      exact (cocycle.2.1 _ _ _ hi hx).1
    change point (x 0) ∈ A.W j at hx
    rw [recover] at hx
    exact (div_eq_iff (cocycle.2.1 k j x hk hx).1).mpr
      (mul_right_cancel₀ (cocycle.2.1 j i x hx hi).1
        ((cocycle.2.1 i j x hi hx).2.trans (cocycle.2.2 i k j x hi hk hx).symm))
  obtain ⟨_,_,s,V,v,o,t,k,g⟩ := largerPiece
  exact ⟨V,v,o,t,s.trans k,g⟩

-- For two successive solutions, both factors of their quotient can be
-- chosen on the entire domain, by moving the zeros outside the core.
lemma extend_ratio (P : Set ℂ) (k : ℕ) (openV : IsOpen V) (openW : IsOpen W)
    (s : V ⊆ point ⁻¹' U) (t : core P k ⊆ V) (u : core P k ⊆ W)
    (first : Hol A h V v) (second : Hol A h W w) :
    ∃ g, UnitOn P g ∧ ∀ i x, x ∈ A.W i → x 0 ∈ core P k → v i x = g (x 0) * w i x := by
  obtain ⟨f,df,nf,quotientEq⟩ := quotient openV openW s first second
  obtain ⟨c,d,unitC,unitD,factors⟩ := split (compact_core P k) (linear_core P k)
    (openV.inter openW) (subset_inter t u) df nf
  refine ⟨fun z => c z / d z,⟨unitC.1.div unitD.1 unitD.2,fun _ hx =>
    div_ne_zero (unitC.2 _ hx) (unitD.2 _ hx)⟩,fun i x hi hx => ?_⟩
  exact (div_eq_iff (second.2.1 i x hi (u hx))).mp
    ((quotientEq i x hi (t hx) (u hx)).symm.trans (factors hx))

lemma solve_plane (openU : IsOpen U) (cocycle : definition_4_6_7 A h) : p154_l32 A h := by
  let P := point ⁻¹' U
  have openP : IsOpen P := openU.preimage (by unfold point; fun_prop)
  have insideP (i : ι) (x) (hi : x ∈ A.W i) : x 0 ∈ P := by
    change point (x 0) ∈ U
    rw [recover]
    exact A.sub i hi
  choose V v openedV sub stageIn solution using fun k => compact_solution cocycle
    (compact_core P k) (in_domain P k)
  choose g correction nextRatio using fun k => extend_ratio P k (openedV k) (openedV (k+1))
    (sub k) (stageIn k) ((nested_core P k).trans (stageIn (k+1))) (solution k) (solution (k+1))
  -- Accumulate the corrections. On each core all subsequent products
  -- times their local solutions agree exactly, so no limit is needed.
  let G (k : ℕ) (z : ℂ) := ∏ j ∈ Finset.range k, g j z
  have unit (k : ℕ) : UnitOn P (G k) :=
    ⟨continuousOn_finsetProd _ fun j _ => (correction j).1,fun z hz =>
      Finset.prod_ne_zero_iff.mpr fun j _ => (correction j).2 z hz⟩
  let F (i : ι) (k : ℕ) (x : Space 1) := G k (x 0) * v k i x
  let S (i : ι) (k : ℕ) := A.W i ∩ plane (core P k)
  have stable (i : ι) (k m : ℕ) (le : k ≤ m) (x) (hx : x ∈ S i k) :
      F i k x = F i m x := by
    have mono : Monotone (core P) := monotone_nat_of_le_succ (nested_core P)
    induction m, le using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [ih]
      unfold F G
      rw [Finset.prod_range_succ,mul_assoc,← nextRatio m i x hx.1 (mono hm hx.2)]
  choose u agrees using fun i => glue (S i) (F i) (by
    intro k m x hx
    rcases le_total k m with le | le
    · exact stable i k m le x hx.1
    exact (stable i m k le x hx.2).symm)
  refine p155_l25 openU (vanishing openU) cocycle (v := u) (fun i x hi => ?_)
    (fun i x hi => ?_) (fun i j x hx => ?_)
  · obtain ⟨k,hk⟩ := covers_core openP (x 0) (insideP _ _ hi)
    have neighborhood : S i k ∈ 𝓝 x := inter_mem ((A.op i).mem_nhds hi)
      ((continuous_apply 0).continuousAt.preimage_mem_nhds hk)
    have cont : ContinuousOn (F i k) (S i k) :=
      ((unit k).1.comp (continuous_apply 0).continuousOn (fun _ hx => in_domain P k hx.2)).mul
        (((solution k).1 i).continuousOn.mono fun _ hx => ⟨hx.1,stageIn k hx.2⟩)
    exact ((cont.congr (agrees i k)).continuousAt neighborhood).continuousWithinAt
  · have m := insideP _ _ hi
    obtain ⟨k,hk⟩ := covers_core openP (x 0) m
    have onStage := mem_of_mem_nhds hk
    rw [agrees i k (show x ∈ S i k from ⟨hi,onStage⟩)]
    exact mul_ne_zero ((unit k).2 _ m) ((solution k).2.1 i _ hi (stageIn k onStage))
  have m := insideP i x hx.1
  obtain ⟨k,hk⟩ := covers_core openP (x 0) m
  have onStage := mem_of_mem_nhds hk
  dsimp only
  rw [agrees i k (show x ∈ S i k from ⟨hx.1,onStage⟩),
    agrees j k (show x ∈ S j k from ⟨hx.2,onStage⟩)]
  unfold F
  rw [mul_div_mul_left _ _ ((unit k).2 _ m)]
  exact (solution k).2.2 i j x hx.1 hx.2 (stageIn k onStage)

end PlaneCousin

-- The construction works on all open subsets, without connectedness.
theorem p156_l03 {U : Set (Space 1)} (o : IsOpen U) {ι : Type*} {A : Cover U ι}
    {h : ι → ι → Space 1 → ℂ} (d : definition_4_6_7 A h) : p154_l32 A h :=
  PlaneCousin.solve_plane o d
abbrev CousinIIOnPlaneDomains := @p156_l03

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
