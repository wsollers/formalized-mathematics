import Kinsey.TopologyOfSurfaces.Chapter09.TupleChains
import Kinsey.TopologyOfSurfaces.Chapter09.SingularPaths

/-! Singular chains as finite combinations of continuous simplices, with natural
subdivision and the prism of a homotopy. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09.Small
open Finsupp Set unitInterval SingularPaths Tuples
noncomputable section
variable {R : Type*} [CommRing R] {X Y Z Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace Q] {m n k : ℕ}

abbrev Ch (R : Type*) [CommRing R] (n : ℕ) (X : Type*) [TopologicalSpace X] := C(Simp n,X) →₀ R

def side (f : C(Simp (n+1),X)) : Ch R n X :=
  ∑ i : Fin (n+2), ((-1:R)^(i:ℕ)) • single (f.comp (pick i)) 1
def bd : Ch R (n+1) X →ₗ[R] Ch R n X := lin side
def total : Ch R 0 X →ₗ[R] R := lin fun _ => 1
def carry (g : C(X,Y)) : Ch R n X →ₗ[R] Ch R n Y := lin fun f => single (g.comp f) 1

lemma bd_one (f : C(Simp (n+1),X)) : bd (single f (1:R)) = side f := lin_one _ _
lemma total_one (f : C(Simp 0,X)) : total (single f (1:R)) = 1 := lin_one _ _
lemma carry_one (g : C(X,Y)) (f : C(Simp n,X)) : carry g (single f (1:R)) = single (g.comp f) 1 :=
  lin_one _ _
lemma carry_bd (g : C(X,Y)) (c : Ch R (n+1) X) : bd (carry g c) = carry g (bd c) := by
  suffices h : bd ∘ₗ carry g = carry (R := R) (n := n) g ∘ₗ bd from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,bd_one,carry_one,side,map_sum,map_smul]
  rfl
lemma carry_total (g : C(X,Y)) (c : Ch R 0 X) : total (carry g c) = total c := by
  suffices h : total ∘ₗ carry g = (total : Ch R 0 X →ₗ[R] R) from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,carry_one,total_one]
lemma carry_carry (g : C(X,Y)) (h : C(Y,Z)) (c : Ch R n X) :
    carry h (carry g c) = carry (h.comp g) c := by
  suffices e : carry h ∘ₗ carry g = carry (R := R) (n := n) (h.comp g) from LinearMap.congr_fun e c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,carry_one]
  rfl
lemma carry_id (c : Ch R n X) : carry (ContinuousMap.id X) c = c := by
  suffices e : carry (ContinuousMap.id X) = (LinearMap.id : Ch R n X →ₗ[R] Ch R n X) from
    LinearMap.congr_fun e c
  refine ext_one fun v => ?_
  rw [carry_one]; rfl

/-- Spaces in which weighted means of finite lists are available. -/
class Mixes (Q : Type*) [TopologicalSpace Q] where
  mix : ∀ {n : ℕ}, (Fin (n+1) → Q) → C(Simp n,Q)
  mix_face : ∀ {n : ℕ} (v : Fin (n+2) → Q) (i : Fin (n+2)), mix (v ∘ i.succAbove) = (mix v).comp (pick i)
  mix_corner : ∀ {n : ℕ} (v : Fin (n+1) → Q) (i : Fin (n+1)), mix v (corner i) = v i
open Mixes

lemma pick_sum (w : Simp n) (i : Fin (n+2)) (φ : Fin (n+2) → ℝ) :
    ∑ j, pick i w j * φ j = ∑ j, w j * φ (i.succAbove j) := by
  change ∑ j, FunOnFinite.linearMap ℝ ℝ i.succAbove w j * φ j = _
  simp only [FunOnFinite.linearMap_apply_apply,Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ i.succAbove]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2]
lemma corner_sum (i : Fin (n+1)) (φ : Fin (n+1) → ℝ) : ∑ j, (corner i : Simp n) j * φ j = φ i := by
  change ∑ j, (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) j * φ j = _
  simp [Pi.single_apply]

def blend (v : Fin (n+1) → Simp m) : C(Simp n,Simp m) where
  toFun w := ⟨fun j => ∑ i, w i * v i j,fun j => Finset.sum_nonneg fun i _ =>
      mul_nonneg (w.2.1 i) ((v i).2.1 j),by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => (congrArg (w i * ·) (v i).2.2).trans (mul_one _)).trans w.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_) _
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
lemma blend_val (v : Fin (n+1) → Simp m) (w : Simp n) (j : Fin (m+1)) :
    blend v w j = ∑ i, w i * v i j := rfl

instance : Mixes (Simp m) where
  mix := blend
  mix_face v i := by
    ext w j
    change ∑ a, w a * v (i.succAbove a) j = ∑ a, pick i w a * v a j
    exact (pick_sum w i fun a => v a j).symm
  mix_corner v i := by
    ext j
    exact corner_sum i fun a => v a j
instance : Mixes I where
  mix := weigh
  mix_face v i := (weigh_pick v i).symm
  mix_corner v i := Subtype.ext (corner_sum i fun a => (v a : ℝ))
instance [Mixes X] [Mixes Y] : Mixes (X × Y) where
  mix v := (mix fun i => (v i).1).prodMk (mix fun i => (v i).2)
  mix_face v i := by
    ext w : 1
    exact Prod.ext (DFunLike.congr_fun (mix_face (fun i => (v i).1) i) w)
      (DFunLike.congr_fun (mix_face (fun i => (v i).2) i) w)
  mix_corner v i := Prod.ext (mix_corner (fun i => (v i).1) i) (mix_corner (fun i => (v i).2) i)

/-- The point with equal weights. -/
def centre (n : ℕ) : Simp n := ⟨fun _ => ((n:ℝ)+1)⁻¹,fun _ => by positivity,by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)⟩
def mid [Mixes Q] (n : ℕ) (v : Fin (n+1) → Q) : Q := mix v (centre n)

/-- Maps that respect weighted means. -/
structure Affine [Mixes X] [Mixes Y] (g : C(X,Y)) : Prop where
  keeps : ∀ {n : ℕ} (v : Fin (n+1) → X), g.comp (mix v) = mix (g ∘ v)
lemma blend_affine (u : Fin (n+1) → Simp m) : Affine (mix u : C(Simp n,Simp m)) := by
  refine ⟨fun {k} v => ?_⟩
  ext w j
  change ∑ i, (∑ a, w a * v a i) * u i j = ∑ a, w a * ∑ i, v a i * u i j
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
def beside (g : C(X,Y)) : C(I × X,I × Y) := (ContinuousMap.id I).prodMap g
lemma beside_affine [Mixes X] [Mixes Y] {g : C(X,Y)} (h : Affine g) : Affine (beside g) := by
  refine ⟨fun {k} v => ?_⟩
  ext w : 1
  exact Prod.ext rfl (DFunLike.congr_fun (h.keeps fun i => (v i).2) w)
lemma Affine.mid [Mixes X] [Mixes Y] {g : C(X,Y)} (h : Affine g) (n : ℕ) (v : Fin (n+1) → X) :
    g (mid n v) = Small.mid n (g ∘ v) := DFunLike.congr_fun (h.keeps v) _

/-- Turn formal lists in `Q` into singular simplices. -/
def draw [Mixes Q] (F : C(Q,X)) : Tup R n Q →ₗ[R] Ch R n X := lin fun v => single (F.comp (mix v)) 1
lemma draw_one [Mixes Q] (F : C(Q,X)) (v : Fin (n+1) → Q) :
    draw F (single v (1:R)) = single (F.comp (mix v)) 1 := lin_one _ _
lemma draw_d [Mixes Q] (F : C(Q,X)) (c : Tup R (n+1) Q) : bd (draw F c) = draw F (d c) := by
  suffices h : bd ∘ₗ draw F = draw (R := R) (n := n) F ∘ₗ d from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,draw_one,bd_one,d_one,side,face,map_sum,map_smul,mix_face]
  rfl
lemma draw_push [Mixes X] [Mixes Y] {g : C(X,Y)} (h : Affine g) (F : C(Y,Z)) (c : Tup R n X) :
    draw (F.comp g) c = draw F (push g c) := by
  suffices e : draw (F.comp g) = draw (R := R) (n := n) F ∘ₗ push g from LinearMap.congr_fun e c
  refine ext_one fun v => ?_
  simp only [LinearMap.comp_apply,draw_one,push_one,← h.keeps,ContinuousMap.comp_assoc]

/-- The list of corners. -/
abbrev whole (R : Type*) [CommRing R] (n : ℕ) : Tup R n (Simp n) := single (corner : Fin (n+1) → Simp n) 1
lemma mix_whole : (mix (corner : Fin (n+1) → Simp n)) = ContinuousMap.id (Simp n) := by
  ext w j
  change ∑ i, w i * (corner i : Simp n) j = w j
  change ∑ i, w i * (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) j = w j
  simp [Pi.single_apply]
lemma draw_whole (f : C(Simp n,X)) : draw f (whole R n) = single f 1 := by
  rw [draw_one,mix_whole]; rfl
lemma push_whole (v : Fin (n+1) → Simp m) : push (mix v) (whole R n) = single v 1 := by
  rw [push_one]; exact congrArg (fun f => single f 1) (funext (mix_corner v))

def sd (n : ℕ) : Ch R n X →ₗ[R] Ch R n X := lin fun f => draw f (cut mid n (whole R n))
def tie (n : ℕ) : Ch R n X →ₗ[R] Ch R (n+1) X :=
  lin fun f => draw f (join (fun _ => LinearMap.id) (cut mid) mid n (whole R n))

lemma sd_draw (F : C(Simp m,X)) (c : Tup R n (Simp m)) : sd n (draw F c) = draw F (cut mid n c) := by
  suffices h : sd n ∘ₗ draw F = draw F ∘ₗ cut (R := R) mid n from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,draw_one,sd,lin_one,draw_push (blend_affine v),
    cut_push (mix v) (b' := mid) (blend_affine v).mid,push_whole]
lemma tie_draw (F : C(Simp m,X)) (c : Tup R n (Simp m)) :
    tie n (draw F c) = draw F (join (fun _ => LinearMap.id) (cut mid) mid n c) := by
  suffices h : tie n ∘ₗ draw F = draw F ∘ₗ join (R := R) (fun _ => LinearMap.id) (cut mid) mid n from
    LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,draw_one,tie,lin_one,draw_push (blend_affine v),
    join_push (mix v) (mix v) (A' := fun _ => LinearMap.id) (B' := cut mid) (b' := mid)
      (fun _ _ => rfl) (cut_push (mix v) (blend_affine v).mid) (blend_affine v).mid,push_whole]

theorem sd_bd (c : Ch R (n+1) X) : bd (sd (n+1) c) = sd n (bd c) := by
  suffices h : bd ∘ₗ sd (n+1) = sd (R := R) (X := X) n ∘ₗ bd from LinearMap.congr_fun h c
  refine ext_one fun f => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← draw_whole,sd_draw,draw_d,draw_d,sd_draw,cut_step]

omit [TopologicalSpace Q] in
lemma same_chain : Tuples.Chain fun n => (LinearMap.id : Tup R n Q →ₗ[R] Tup R n Q) :=
  ⟨fun _ _ => rfl,fun _ => rfl⟩

theorem tie_bd (c : Ch R (n+1) X) : bd (tie (n+1) c) + tie n (bd c) = c - sd (n+1) c := by
  suffices h : bd ∘ₗ tie (n+1) + tie n ∘ₗ bd = LinearMap.id - sd (R := R) (X := X) (n+1) from
    LinearMap.congr_fun h c
  refine ext_one fun f => ?_
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,
    ← draw_whole,tie_draw,draw_d,draw_d,tie_draw,sd_draw,← map_add,
    join_step same_chain (cut_chain mid),map_sub]
  rfl

/-- The prism over a simplex, pushed along a homotopy. -/
def prism (H : C(I × X,Y)) (n : ℕ) : Ch R n X →ₗ[R] Ch R (n+1) Y := lin fun f =>
  draw (H.comp (beside f)) (join (fun _ => push fun x => ((0:I),x)) (fun _ => push fun x => ((1:I),x))
    (fun n v => mid n fun i => ((0:I),v i)) n (whole R n))

lemma prism_draw (H : C(I × X,Y)) (F : C(Simp m,X)) (c : Tup R n (Simp m)) :
    prism H n (draw F c) = draw (H.comp (beside F))
      (join (fun _ => push fun x => ((0:I),x)) (fun _ => push fun x => ((1:I),x))
        (fun n v => mid n fun i => ((0:I),v i)) n c) := by
  suffices h : prism H n ∘ₗ draw F = draw (H.comp (beside F)) ∘ₗ
      join (R := R) (fun _ => push fun x => ((0:I),x)) (fun _ => push fun x => ((1:I),x))
        (fun n v => mid n fun i => ((0:I),v i)) n from LinearMap.congr_fun h c
  refine ext_one fun v => ?_
  have e : H.comp (beside (F.comp (mix v))) = (H.comp (beside F)).comp (beside (mix v)) := rfl
  have a := beside_affine (blend_affine v)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,draw_one,prism,lin_one,e,draw_push a,
    join_push (mix v) (beside (mix v)) (A' := fun _ => push fun x => ((0:I),x))
      (B' := fun _ => push fun x => ((1:I),x)) (b' := fun n v => mid n fun i => ((0:I),v i))
      ?_ ?_ ?_,push_whole]
  · intro n c
    suffices h : push (beside (mix v)) ∘ₗ push (R := R) (n := n) (fun x => ((0:I),x)) =
        push (fun x => ((0:I),x)) ∘ₗ push (mix v) from LinearMap.congr_fun h c
    refine ext_one fun u => ?_
    simp only [LinearMap.comp_apply,push_one]; rfl
  · intro n c
    suffices h : push (beside (mix v)) ∘ₗ push (R := R) (n := n) (fun x => ((1:I),x)) =
        push (fun x => ((1:I),x)) ∘ₗ push (mix v) from LinearMap.congr_fun h c
    refine ext_one fun u => ?_
    simp only [LinearMap.comp_apply,push_one]; rfl
  · intro n u
    exact a.mid n _

def stage (H : C(I × X,Y)) (t : I) : C(X,Y) := H.comp ((ContinuousMap.const X t).prodMk (ContinuousMap.id X))

lemma draw_level (H : C(I × X,Y)) (f : C(Simp n,X)) (t : I) :
    draw (H.comp (beside f)) (push (fun x => (t,x)) (whole R n)) = single ((stage H t).comp f) 1 := by
  rw [push_one,draw_one]
  refine congrArg (fun f => single f 1) (ContinuousMap.ext fun w => ?_)
  change H (weigh (fun _ => t) w,f (mix (corner : Fin (n+1) → Simp n) w)) = H (t,f w)
  rw [mix_whole]
  refine congrArg (fun s => H (s,f w)) (Subtype.ext ?_)
  change ∑ i, w i * (t:ℝ) = t
  rw [← Finset.sum_mul,show ∑ i, w i = 1 from w.2.2,one_mul]

theorem prism_bd (H : C(I × X,Y)) (c : Ch R (n+1) X) :
    bd (prism H (n+1) c) + prism H n (bd c) = carry (stage H 0) c - carry (stage H 1) c := by
  suffices h : bd ∘ₗ prism H (n+1) + prism H n ∘ₗ bd =
      carry (R := R) (n := n+1) (stage H 0) - carry (stage H 1) from LinearMap.congr_fun h c
  refine ext_one fun f => ?_
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,
    carry_one,carry_one,← draw_whole,prism_draw,draw_d,draw_d,prism_draw,← map_add,
    join_step (push_chain _) (push_chain _),map_sub,draw_level,draw_level]
theorem prism_zero (H : C(I × X,Y)) (c : Ch R 0 X) :
    bd (prism H 0 c) = carry (stage H 0) c - carry (stage H 1) c := by
  suffices h : bd ∘ₗ prism H 0 = carry (R := R) (n := 0) (stage H 0) - carry (stage H 1) from
    LinearMap.congr_fun h c
  refine ext_one fun f => ?_
  rw [LinearMap.comp_apply,LinearMap.sub_apply,carry_one,carry_one,← draw_whole,prism_draw,draw_d,
    join_zero (push_chain _) (push_chain _),map_sub,draw_level,draw_level]

/-- Chains all of whose simplices lie in a set. -/
def On (R : Type*) [CommRing R] (A : Set X) (n : ℕ) : Submodule R (Ch R n X) :=
  Finsupp.supported R R {f | ∀ w, f w ∈ A}

lemma lin_on {M : Type*} [AddCommGroup M] [Module R M] {g : C(Simp n,X) → M} {A : Set X}
    {N : Submodule R M} (h : ∀ f : C(Simp n,X), (∀ w, f w ∈ A) → g f ∈ N) {c : Ch R n X}
    (hc : c ∈ On R A n) : lin g c ∈ N := by
  rw [linearCombination_apply]
  exact N.sum_mem fun v hv => N.smul_mem _ (h v (hc hv))
lemma one_on {A : Set X} {f : C(Simp n,X)} (h : ∀ w, f w ∈ A) : single f (1:R) ∈ On R A n :=
  Finsupp.single_mem_supported R 1 h
lemma draw_on [Mixes Q] {A : Set X} {F : C(Q,X)} (h : ∀ q, F q ∈ A) (c : Tup R n Q) :
    draw F c ∈ On R A n := by
  rw [draw,linearCombination_apply]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (one_on fun w => h _)
lemma bd_on {A : Set X} {c : Ch R (n+1) X} (h : c ∈ On R A (n+1)) : bd c ∈ On R A n :=
  lin_on (fun _ hv => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (one_on fun w => hv (pick _ w))) h
lemma carry_on {g : C(X,Y)} {A : Set X} {B : Set Y} (hg : MapsTo g A B) {c : Ch R n X}
    (h : c ∈ On R A n) : carry g c ∈ On R B n :=
  lin_on (fun _ hv => one_on fun w => hg (hv w)) h
lemma sd_on {A : Set X} {c : Ch R n X} (h : c ∈ On R A n) : sd n c ∈ On R A n :=
  lin_on (fun _ hv => draw_on hv _) h
lemma tie_on {A : Set X} {c : Ch R n X} (h : c ∈ On R A n) : tie n c ∈ On R A (n+1) :=
  lin_on (fun _ hv => draw_on hv _) h
lemma prism_on {H : C(I × X,Y)} {A : Set X} {B : Set Y} (hH : ∀ t, ∀ x ∈ A, H (t,x) ∈ B)
    {c : Ch R n X} (h : c ∈ On R A n) : prism H n c ∈ On R B (n+1) :=
  lin_on (fun f hv => draw_on (F := H.comp (beside f)) (fun q => hH q.1 _ (hv q.2)) _) h

lemma on_mono {A B : Set X} (h : A ⊆ B) : On R A n ≤ On R B n :=
  Finsupp.supported_mono fun _ hf w => h (hf w)
lemma on_inter (A B : Set X) : On R (A ∩ B) n = On R A n ⊓ On R B n := by
  rw [On,On,On,← Finsupp.supported_inter]
  refine congrArg _ (Set.ext fun f => ?_)
  exact forall_and
lemma on_univ : On R (univ : Set X) n = ⊤ := by
  rw [On,show {f : C(Simp n,X) | ∀ w, f w ∈ univ} = univ from Set.ext fun f => by simp,
    Finsupp.supported_univ]

end
end Kinsey.TopologyOfSurfaces.Chapter09.Small
