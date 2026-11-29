/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Multilinear.Basis]
   utility: none
   digest: Perfect products for m > 0. Automorphisms for m ≥ 2 and loopless weight support. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
import Mathlib.LinearAlgebra.Multilinear.Basis
import OmegaBuild.Commands

/-!
# Weighted paired digraph evolution algebras over a field

For arity `m ≥ 2` and weights supported exactly on a loopless directed relation,
the automorphisms are paired graph permutations with root-of-unity phases that
intertwine the weights.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra

open PairedDigraphEvolutionAlgebra (Coordinates GraphAut pairedPerm Support paired_of_support)
open PairedDigraphRingPoints (naturalBasis diagonal diagonal_basis diagonal_mixed Aut)
open Function
open scoped BigOperators

variable {K V : Type*}

section Product

variable [CommRing K] [Fintype V] {m : ℕ}

/-- The incoming weighted adjacency operator on vertex coordinates. -/
private def adjacency (w : V → V → K) : (V → K) →ₗ[K] (V → K) :=
  LinearMap.pi fun u => ∑ v, w v u • LinearMap.proj v

/-- On the two coordinate families this sends `(a, b)` to `((I + W)a + b, a)`. -/
private def block (w : V → V → K) : Coordinates K V ≃ₗ[K] Coordinates K V :=
  let split := LinearEquiv.sumArrowLequivProdArrow V V K K
  let id := LinearEquiv.refl K (V → K)
  split.trans ((id.skewProd id (LinearMap.id + adjacency w)).trans
    ((LinearEquiv.prodComm K (V → K) (V → K)).trans split.symm))

/-- The constant products are a basis, obtained by transporting the natural basis. -/
def productBasis (w : V → V → K) : Module.Basis (V ⊕ V) K (Coordinates K V) :=
  naturalBasis.map (block w)

/-- The diagonal `m`-linear multiplication of the weighted paired digraph. -/
def product (w : V → V → K) (m : ℕ) :
    MultilinearMap K (fun _ : Fin m => Coordinates K V) (Coordinates K V) :=
  diagonal naturalBasis (productBasis w) m

section Coefficients

variable (w : V → V → K)

open Classical in
@[simp] theorem coeff_ee (v u : V) :
    productBasis w (.inl v) (.inl u) = (if u = v then 1 else 0) + w v u := by
  classical
  simp [productBasis, block, adjacency, LinearMap.sum_apply, naturalBasis, Pi.basisFun_apply,
    Pi.single_apply, mul_ite]

open Classical in
@[simp] theorem coeff_ef (v u : V) :
    productBasis w (.inl v) (.inr u) = if u = v then 1 else 0 := by
  classical
  change naturalBasis (K := K) (.inl v) (.inl u) = _
  simp [naturalBasis, eq_comm]

open Classical in
@[simp] theorem coeff_fe (v u : V) :
    productBasis w (.inr v) (.inl u) = if u = v then 1 else 0 := by
  classical
  simp [productBasis, block, adjacency, LinearMap.sum_apply, naturalBasis, Pi.basisFun_apply,
    Pi.single_apply]

@[simp] theorem coeff_ff (v u : V) :
    productBasis w (.inr v) (.inr u) = 0 := by
  classical
  change naturalBasis (K := K) (.inr v) (.inl u) = _
  simp [naturalBasis, eq_comm]

end Coefficients

end Product

section FieldProducts

variable [Field K] [Fintype V] {m : ℕ} (w : V → V → K)

theorem product_e (hm : 0 < m) (v : V) :
    product w m (fun _ => naturalBasis (.inl v)) =
      naturalBasis (.inl v) + naturalBasis (.inr v) +
        ∑ u, w v u • naturalBasis (.inl u) := by
  rw [product, diagonal_basis hm]
  classical
  funext i
  cases i <;>
    simp [naturalBasis, Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply, mul_ite]

theorem product_f (hm : 0 < m) (v : V) :
    product w m (fun _ => naturalBasis (.inr v)) = naturalBasis (.inl v) := by
  rw [product, diagonal_basis hm]
  classical
  funext i
  cases i <;> simp [naturalBasis, eq_comm]

end FieldProducts

section WeightedData

variable [CommRing K] [Fintype V] {m : ℕ}
variable {R : V → V → Prop} {w : V → V → K}

/-- Admissible weighted monomial data on the two vertex copies. -/
structure Parameters (R : V → V → Prop) (w : V → V → K) (m : ℕ) where
  perm : GraphAut R
  phase : V → rootsOfUnity (m - 1) K
  weight_mul_phase : ∀ v u,
    w v u * (phase u |>.val : K) = (phase v |>.val : K) * w (perm.val v) (perm.val u)

def tagPhase (t : Parameters R w m) (i : V ⊕ V) : rootsOfUnity (m - 1) K :=
  Sum.elim t.phase t.phase i

private theorem phase_pow (hm : 0 < m) (a : rootsOfUnity (m - 1) K) :
    (a.val : K) ^ m = a.val := by
  calc
    (a.val : K) ^ m = (a.val : K) ^ (m - 1 + 1) :=
      congrArg (fun n : ℕ => (a.val : K) ^ n) (by omega)
    _ = a.val := by rw [pow_succ, (mem_rootsOfUnity' _ _).mp a.property, one_mul]

def actionLinear (t : Parameters R w m) : Coordinates K V ≃ₗ[K] Coordinates K V :=
  (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (tagPhase t i).val).trans
    (LinearEquiv.funCongrLeft K K (pairedPerm t.perm.val).symm)

omit [Fintype V] in
theorem actionLinear_apply (t : Parameters R w m) (x : Coordinates K V) (i : V ⊕ V) :
    actionLinear t x (pairedPerm t.perm.val i) = (tagPhase t i |>.val : K) * x i := by
  change (LinearEquiv.smulOfUnit (tagPhase t ((pairedPerm t.perm.val).symm
    (pairedPerm t.perm.val i))).val) (x ((pairedPerm t.perm.val).symm
      (pairedPerm t.perm.val i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem actionLinear_basis (t : Parameters R w m) (i : V ⊕ V) :
    actionLinear t (naturalBasis i) =
      (tagPhase t i |>.val : K) • naturalBasis (pairedPerm t.perm.val i) := by
  classical
  funext j
  obtain ⟨j, rfl⟩ := (pairedPerm t.perm.val).surjective j
  rw [actionLinear_apply]
  by_cases h : i = j
  · subst j
    simp [naturalBasis]
  · simp [naturalBasis, h, Ne.symm h]

private theorem action_coeff (t : Parameters R w m) (i j : V ⊕ V) :
    (tagPhase t j |>.val : K) * productBasis w i j =
      (tagPhase t i |>.val : K) *
        productBasis w (pairedPerm t.perm.val i) (pairedPerm t.perm.val j) := by
  classical
  cases i with
  | inl v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        change ((t.phase v).val : K) * productBasis w (.inl v) (.inl v) =
          ((t.phase v).val : K) *
            productBasis w (.inl (t.perm.val v)) (.inl (t.perm.val v))
        simp only [coeff_ee, ite_true, mul_add, mul_one, add_right_inj]
        exact (mul_comm _ _).trans (t.weight_mul_phase v v)
      · simpa [pairedPerm, tagPhase, h, t.perm.val.injective.ne h, mul_comm (w v u)] using
          t.weight_mul_phase v u
    | inr u =>
      by_cases h : u = v
      · subst u
        simp [pairedPerm, tagPhase]
      · simp [pairedPerm, h, t.perm.val.injective.ne h]
  | inr v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        simp [pairedPerm, tagPhase]
      · simp [pairedPerm, h, t.perm.val.injective.ne h]
    | inr u => simp [pairedPerm]

/-- Admissible weighted monomial data act by automorphisms of the actual product. -/
def actionAut (hm : 0 < m) (t : Parameters R w m) : Aut (product w m) :=
  ⟨actionLinear t, by
    let L := actionLinear t
    let μ := product w m
    have he : L.toLinearMap.compMultilinearMap μ = μ.compLinearMap (fun _ => L.toLinearMap) := by
      apply Module.Basis.ext_multilinear (fun _ => naturalBasis)
      intro i
      change L (diagonal naturalBasis (productBasis w) m (naturalBasis ∘ i)) =
        diagonal naturalBasis (productBasis w) m (fun k => L (naturalBasis (i k)))
      simp only [L, actionLinear_basis, MultilinearMap.map_smul_univ]
      by_cases h : ∃ k l, i k ≠ i l
      · obtain ⟨k, l, hkl⟩ := h
        rw [diagonal_mixed _ _ _ ⟨k, l, hkl⟩, map_zero]
        have hmix : ∃ k l, pairedPerm t.perm.val (i k) ≠ pairedPerm t.perm.val (i l) :=
          ⟨k, l, (pairedPerm t.perm.val).injective.ne hkl⟩
        rw [show (fun k => naturalBasis (pairedPerm t.perm.val (i k))) =
          naturalBasis ∘ (fun k => pairedPerm t.perm.val (i k)) from rfl,
          diagonal_mixed _ _ _ hmix, smul_zero]
      · let k₀ : Fin m := ⟨0, hm⟩
        have hi : i = fun _ => i k₀ := by
          funext k
          by_contra hne
          exact h ⟨k, k₀, hne⟩
        rw [hi]
        change actionLinear t
          (diagonal naturalBasis (productBasis w) m (fun _ => naturalBasis (i k₀))) = _
        rw [diagonal_basis hm, diagonal_basis hm]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, phase_pow hm]
        funext j
        obtain ⟨j, rfl⟩ := (pairedPerm t.perm.val).surjective j
        rw [actionLinear_apply]
        exact action_coeff t (i k₀) j
    intro x
    exact congrArg (fun map : MultilinearMap K (fun _ : Fin m => Coordinates K V) _ => map x) he⟩

theorem actionAut_basis (hm : 0 < m) (t : Parameters R w m) (v : V) :
    (actionAut hm t).val (naturalBasis (.inl v)) =
      (t.phase v |>.val : K) • naturalBasis (.inl (t.perm.val v)) ∧
    (actionAut hm t).val (naturalBasis (.inr v)) =
      (t.phase v |>.val : K) • naturalBasis (.inr (t.perm.val v)) :=
  ⟨actionLinear_basis t (.inl v), actionLinear_basis t (.inr v)⟩

omit [Fintype V] in
/-- On a nonempty weakly connected graph, phases over the same permutation
differ by exactly one global scalar root of unity. -/
theorem phase_fiber (v₀ : V) (hc : ∀ v, Relation.EqvGen R v₀ v)
    (hw : ∀ v u, R v u → IsUnit (w v u))
    (t s : Parameters R w m) (hp : t.perm = s.perm) :
    ∃! ζ : rootsOfUnity (m - 1) K, ∀ v, t.phase v = ζ * s.phase v := by
  let ratio (v : V) := t.phase v / s.phase v
  have hstep {v u : V} (hu : R v u) : ratio u = ratio v := by
    dsimp only [ratio]
    apply (div_eq_div_iff_mul_eq_mul).2
    apply Subtype.ext
    apply Units.ext
    change (t.phase u |>.val : K) * (s.phase v |>.val : K) =
      (t.phase v |>.val : K) * (s.phase u |>.val : K)
    apply (hw v u hu).mul_left_cancel
    have hs := s.weight_mul_phase v u
    rw [← hp] at hs
    calc
      w v u * (((t.phase u).val : K) * (s.phase v).val) =
          (w v u * (t.phase u).val) * (s.phase v).val := (mul_assoc _ _ _).symm
      _ = ((t.phase v).val * w (t.perm.val v) (t.perm.val u)) * (s.phase v).val := by
        rw [t.weight_mul_phase]
      _ = (t.phase v).val * ((s.phase v).val * w (t.perm.val v) (t.perm.val u)) := by ring
      _ = w v u * ((t.phase v).val * (s.phase u).val) := by rw [← hs]; ring
  have along {a b : V} (h : Relation.EqvGen R a b) : ratio b = ratio a := by
    induction h with
    | rel _ _ hu => exact hstep hu
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  refine ⟨ratio v₀, fun v => ?_, fun ζ hζ => ?_⟩
  · exact div_eq_iff_eq_mul.mp (along (hc v))
  · exact (div_eq_iff_eq_mul.mpr (hζ v₀)).symm

/-- A group action by graph permutations and a compatible phase cocycle. -/
structure GroupAction (H : Type*) [Group H] (R : V → V → Prop) (w : V → V → K) (m : ℕ) where
  perm : H →* GraphAut R
  phase : H → V → rootsOfUnity (m - 1) K
  weight_mul_phase : ∀ g v u,
    w v u * (phase g u |>.val : K) =
      (phase g v |>.val : K) * w ((perm g).val v) ((perm g).val u)
  phase_mul : ∀ g h v, phase (g * h) v = phase g ((perm h).val v) * phase h v

namespace GroupAction

variable {H : Type*} [Group H]

/-- The weighted monomial parameters of a group element. -/
def parameters (A : GroupAction H R w m) (g : H) : Parameters R w m :=
  ⟨A.perm g, A.phase g, A.weight_mul_phase g⟩

/-- The group action on the algebra by product-preserving linear maps. -/
def actionHom (A : GroupAction H R w m) (hm : 0 < m) : H →* Aut (product w m) where
  toFun g := actionAut hm (A.parameters g)
  map_one' := by
    have hphase (v : V) : A.phase 1 v = 1 := by
      have h := A.phase_mul 1 1 v
      rw [one_mul, map_one] at h
      change A.phase 1 v = A.phase 1 v * A.phase 1 v at h
      exact mul_right_cancel (h.symm.trans (one_mul _).symm)
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    funext i
    change actionLinear (A.parameters 1) x i = x i
    have hp : pairedPerm (A.parameters 1).perm.val i = i := by
      change pairedPerm (A.perm 1).val i = i
      rw [map_one]
      cases i <;> rfl
    have he := actionLinear_apply (A.parameters 1) x i
    rw [hp] at he
    rw [he]
    cases i <;> simp [tagPhase, parameters, hphase]
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    funext i
    let pg := pairedPerm (A.perm g).val
    let ph := pairedPerm (A.perm h).val
    obtain ⟨i, rfl⟩ := (pairedPerm (A.perm (g * h)).val).surjective i
    have hp : pairedPerm (A.perm (g * h)).val i = pg (ph i) := by
      rw [map_mul]
      cases i <;> rfl
    change actionLinear (A.parameters (g * h)) x (pairedPerm (A.perm (g * h)).val i) =
      actionLinear (A.parameters g) (actionLinear (A.parameters h) x)
        (pairedPerm (A.perm (g * h)).val i)
    rw [show pairedPerm (A.perm (g * h)).val = pairedPerm (A.parameters (g * h)).perm.val from rfl]
    rw [actionLinear_apply]
    have he : pairedPerm (A.parameters (g * h)).perm.val i =
        pairedPerm (A.parameters g).perm.val (pairedPerm (A.parameters h).perm.val i) := hp
    rw [he, actionLinear_apply, actionLinear_apply]
    have hu : tagPhase (A.parameters (g * h)) i =
        tagPhase (A.parameters g) (ph i) * tagPhase (A.parameters h) i := by
      cases i <;> exact A.phase_mul g h _
    change ((tagPhase (A.parameters (g * h)) i).val : K) * x i =
      (tagPhase (A.parameters g) (ph i)).val * ((tagPhase (A.parameters h) i).val * x i)
    rw [hu]
    exact mul_assoc _ _ _

end GroupAction

end WeightedData

section FieldClassification

variable [Field K] [Fintype V] {m : ℕ} {R : V → V → Prop} {w : V → V → K}

omit [Fintype V] in
private theorem weight_loop (hR : ∀ v, ¬ R v v) (hw : ∀ v u, w v u ≠ 0 ↔ R v u)
    (v : V) : w v v = 0 :=
  not_ne_iff.mp (fun h => hR v ((hw v v).mp h))

private theorem coeff_support (hR : ∀ v, ¬ R v v) (hw : ∀ v u, w v u ≠ 0 ↔ R v u)
    (i j : V ⊕ V) : productBasis w i j ≠ 0 ↔ Support R i j := by
  classical
  cases i with
  | inl v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        simp [Support, weight_loop hR hw]
      · simp [Support, h, Ne.symm h, hw]
    | inr u =>
      by_cases h : u = v
      · subst u
        simp [Support]
      · simp [Support, h, Ne.symm h]
  | inr v =>
    cases j with
    | inl u =>
      by_cases h : u = v
      · subst u
        simp [Support]
      · simp [Support, h, Ne.symm h]
    | inr u => simp [Support]

/-- Every actual field automorphism has paired graph permutation and phase data. -/
theorem classify (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v) (hw : ∀ v u, w v u ≠ 0 ↔ R v u)
    (f : Aut (product w m)) :
    ∃ t : Parameters R w m, ∀ v,
      f.val (naturalBasis (.inl v)) =
        (t.phase v |>.val : K) • naturalBasis (.inl (t.perm.val v)) ∧
      f.val (naturalBasis (.inr v)) =
        (t.phase v |>.val : K) • naturalBasis (.inr (t.perm.val v)) := by
  classical
  let b : Module.Basis (V ⊕ V) K (Coordinates K V) := naturalBasis
  let c : Module.Basis (V ⊕ V) K (Coordinates K V) := productBasis w
  change PairedDigraphEvolutionAlgebra.Aut (PairedDigraphEvolutionAlgebra.diagonal b c m) at f
  obtain ⟨p, a, ha, h⟩ := PairedDigraphEvolutionAlgebra.monomial (m := m) hm b c c.linearIndependent f
  have heq (i j : V ⊕ V) : a j * productBasis w i j =
      a i ^ m * productBasis w (p i) (p j) := by
    have hcoeff := PairedDigraphEvolutionAlgebra.monomial_structure_eq (by omega : 0 < m) b c f p a h i j
    simpa only [b, c, naturalBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using hcoeff
  have hSupport (i j : V ⊕ V) : Support R (p i) (p j) ↔ Support R i j := by
    rw [← coeff_support hR hw, ← coeff_support hR hw,
      ← mul_ne_zero_iff_left (pow_ne_zero m (ha i)), ← heq,
      mul_ne_zero_iff_left (ha j)]
  obtain ⟨σ, rfl⟩ := paired_of_support R p hSupport hR
  have hself (v : V) : a (.inl v) = a (.inl v) ^ m := by
    simpa [pairedPerm, weight_loop hR hw] using heq (.inl v) (.inl v)
  have hpair (v : V) : a (.inr v) = a (.inl v) := by
    simpa [pairedPerm, ← hself v] using heq (.inl v) (.inr v)
  have hroot (v : V) : a (.inl v) ^ (m - 1) = 1 := by
    apply mul_right_cancel₀ (ha (.inl v))
    rw [← pow_succ, show m - 1 + 1 = m by omega, one_mul, ← hself]
  let phase (v : V) : rootsOfUnity (m - 1) K :=
    ⟨Units.mk0 _ (ha (.inl v)), (mem_rootsOfUnity' _ _).mpr (hroot v)⟩
  have hweight (v u : V) :
      w v u * a (.inl u) = a (.inl v) * w (σ.val v) (σ.val u) := by
    by_cases huv : u = v
    · subst u
      simp [weight_loop hR hw]
    · simpa [pairedPerm, huv, σ.val.injective.ne huv, ← hself v, mul_comm (w v u)] using
        heq (.inl v) (.inl u)
  refine ⟨⟨σ, phase, hweight⟩, fun v => ⟨h (.inl v), ?_⟩⟩
  change f.val (b (.inr v)) = a (.inl v) • b (pairedPerm σ.val (.inr v))
  rw [← hpair v]
  exact h (.inr v)

theorem actionAut_injective (hm : 0 < m) :
    Injective (actionAut (R := R) (w := w) hm) := by
  classical
  intro t s h
  have he (v : V) :
      (t.phase v |>.val : K) • naturalBasis (K := K) (.inl (t.perm.val v)) =
        (s.phase v |>.val : K) • naturalBasis (.inl (s.perm.val v)) := by
    rw [← (actionAut_basis hm t v).1, ← (actionAut_basis hm s v).1, h]
  have hp (v : V) : t.perm.val v = s.perm.val v := by
    by_contra hne
    have hv := congr_fun (he v) (.inl (t.perm.val v))
    simp [naturalBasis, Pi.basisFun_apply, Pi.single_apply, hne, Ne.symm hne] at hv
  have hphase : t.phase = s.phase := by
    funext v
    apply Subtype.ext
    apply Units.ext
    have hv := congr_fun (he v) (.inl (t.perm.val v))
    simpa [naturalBasis, hp] using hv
  have hperm : t.perm = s.perm := Subtype.ext (Equiv.ext hp)
  cases t
  cases s
  cases hperm
  cases hphase
  rfl

/-- The weighted monomial data parametrize the full field automorphism group as a type. -/
def parametersEquiv (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
    (hw : ∀ v u, w v u ≠ 0 ↔ R v u) : Parameters R w m ≃ Aut (product w m) := by
  have hm₀ : 0 < m := by omega
  refine Equiv.ofBijective (actionAut hm₀) ⟨actionAut_injective hm₀, ?_⟩
  intro f
  obtain ⟨t, ht⟩ := classify hm hR hw f
  refine ⟨t, Subtype.ext (LinearEquiv.toLinearMap_injective (naturalBasis.ext ?_))⟩
  intro i
  cases i with
  | inl v => exact (actionAut_basis hm₀ t v).1.trans (ht v).1.symm
  | inr v => exact (actionAut_basis hm₀ t v).2.trans (ht v).2.symm

namespace GroupAction

variable {H : Type*} [Group H]

/-- A faithful action gives the full automorphism group when it covers the
liftable graph permutations and realizes every scalar root over the identity. -/
def automorphismMulEquiv (A : GroupAction H R w m) (hm : 2 ≤ m)
    (hR : ∀ v, ¬ R v v) (hw : ∀ v u, w v u ≠ 0 ↔ R v u)
    (v₀ : V) (hc : ∀ v, Relation.EqvGen R v₀ v)
    (hfaithful : Injective A.parameters)
    (hperm : ∀ t : Parameters R w m, ∃ g, A.perm g = t.perm)
    (hscalar : ∀ ζ : rootsOfUnity (m - 1) K,
      ∃ d, A.perm d = 1 ∧ ∀ v, A.phase d v = ζ) :
    H ≃* Aut (product w m) := by
  have hm₀ : 0 < m := by omega
  refine MulEquiv.ofBijective (A.actionHom hm₀)
    ⟨(actionAut_injective hm₀).comp hfaithful, ?_⟩
  intro f
  obtain ⟨t, ht⟩ := (parametersEquiv hm hR hw).surjective f
  obtain ⟨g, hg⟩ := hperm t
  obtain ⟨ζ, hζ, _⟩ := phase_fiber v₀ hc (fun v u h => isUnit_iff_ne_zero.mpr ((hw v u).mpr h)) t
    (A.parameters g) hg.symm
  obtain ⟨d, hd, hphase⟩ := hscalar ζ
  have h : A.parameters (d * g) = t := by
    have hp : A.perm (d * g) = t.perm := by rw [map_mul, hd, one_mul, hg]
    have hph : A.phase (d * g) = t.phase := by
      funext v
      rw [A.phase_mul, hphase]
      exact (hζ v).symm
    cases t with
    | mk p a ha =>
      change A.perm (d * g) = p at hp
      change A.phase (d * g) = a at hph
      subst p
      subst a
      rfl
  exact ⟨d * g, show actionAut hm₀ (A.parameters (d * g)) = f from h ▸ ht⟩

end GroupAction

/-- The product span is nonzero, and every submodule absorbing products is trivial. -/
def IsSimple (μ : MultilinearMap K (fun _ : Fin m => Coordinates K V) (Coordinates K V)) : Prop :=
  Submodule.span K (Set.range μ) ≠ ⊥ ∧
    ∀ I : Submodule K (Coordinates K V),
      (∀ x, (∃ k, x k ∈ I) → μ x ∈ I) → I = ⊥ ∨ I = ⊤

private theorem product_isolate (hm : 2 ≤ m) (x : Coordinates K V) (i : V ⊕ V) :
    product w m (fun k => if k = ⟨0, by omega⟩ then x else naturalBasis i) =
      x i • productBasis w i := by
  classical
  let k₀ : Fin m := ⟨0, by omega⟩
  let k₁ : Fin m := ⟨1, by omega⟩
  have h₁₀ : k₁ ≠ k₀ := by
    intro h
    cases congrArg Fin.val h
  let t (k : Fin m) := if k = k₀ then x else naturalBasis (K := K) i
  have h (j : V ⊕ V) : (∏ k : Fin m, t k j) = if j = i then x i else 0 := by
    by_cases hij : j = i
    · subst j
      rw [ite_eq_left rfl, Finset.prod_eq_single k₀]
      · simp [t]
      · intro k _ hk
        simp [t, hk, naturalBasis]
      · simp
    · rw [ite_eq_right hij, Finset.prod_eq_zero (Finset.mem_univ k₁)]
      simp [t, h₁₀, naturalBasis, hij]
  have hprod : product w m t = ∑ j, (if j = i then x i else 0) • productBasis w j := by
    rw [product, diagonal, MultilinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply]
    simpa [naturalBasis, Module.Basis.coord_apply] using
      congrArg (fun a : K => a • productBasis w j) (h j)
  rw [show (fun k : Fin m => if k = ⟨0, by omega⟩ then x else naturalBasis i) = t from rfl,
    hprod, Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj, zero_smul]
  · simp

private theorem stronglyConnected_of_simple (hs : IsSimple (product w m)) :
    ∀ v u, Relation.ReflTransGen (fun a b => w a b ≠ 0) v u := by
  classical
  intro v u
  let reachable := Relation.ReflTransGen (fun a b => w a b ≠ 0) v
  let vertex : V ⊕ V → V := Sum.elim id id
  let I : Submodule K (Coordinates K V) :=
    { carrier := {x | ∀ i, ¬ reachable (vertex i) → x i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      smul_mem' := fun c _ hx i hi => by simp [hx i hi] }
  have hsupp (i j : V ⊕ V) (hi : reachable (vertex i)) (hj : ¬ reachable (vertex j)) :
      productBasis w i j = 0 := by
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        have hne : b ≠ a := fun h => hj (h ▸ hi)
        have hz : w a b = 0 := not_ne_iff.mp (fun h => hj (hi.tail h))
        simp [coeff_ee, hne, hz]
      | inr b =>
        have hne : b ≠ a := fun h => hj (h ▸ hi)
        simp [coeff_ef, hne]
    | inr a =>
      cases j with
      | inl b =>
        have hne : b ≠ a := fun h => hj (h ▸ hi)
        simp [coeff_fe, hne]
      | inr b => exact coeff_ff w a b
  have habsorb : ∀ x, (∃ k, x k ∈ I) → product w m x ∈ I := by
    rintro x ⟨k, hk⟩ j hj
    change ∀ i, ¬ reachable (vertex i) → x k i = 0 at hk
    rw [product, diagonal, sum_apply, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply]
    by_cases hi : reachable (vertex i)
    · simp [hsupp i j hi hj]
    · rw [Finset.prod_eq_zero (Finset.mem_univ k) (show naturalBasis.coord i (x k) = 0 from
        by simpa [naturalBasis, Module.Basis.coord_apply] using hk i hi), zero_smul]
      rfl
  have hmem (a : V) (ha : reachable a) : naturalBasis (K := K) (.inl a) ∈ I := by
    intro i hi
    have hne : i ≠ .inl a := fun h => hi (h ▸ ha)
    simp [naturalBasis, Ne.symm hne]
  have hbot : I ≠ ⊥ := by
    intro h
    have hz := hmem v Relation.ReflTransGen.refl
    rw [h, Submodule.mem_bot] at hz
    exact naturalBasis.ne_zero (.inl v) hz
  have htop := (hs.2 I habsorb).resolve_left hbot
  by_contra hu
  have hu' : naturalBasis (K := K) (.inl u) ∈ I := htop ▸ Submodule.mem_top
  change ∀ i, ¬ reachable (vertex i) → naturalBasis (K := K) (.inl u) i = 0 at hu'
  have hz := hu' (.inl u) hu
  simp [naturalBasis] at hz

private theorem simple_of_stronglyConnected [Nonempty V] (hm : 2 ≤ m)
    (hc : ∀ v u, Relation.ReflTransGen (fun a b => w a b ≠ 0) v u) :
    IsSimple (product w m) := by
  have hm₀ : 0 < m := by omega
  have constant_product (j : V ⊕ V) :
      product w m (fun _ => naturalBasis j) = productBasis w j := by
    rw [product, diagonal_basis hm₀]
  have hspan : Submodule.span K (Set.range (product w m)) = ⊤ := by
    rw [← (productBasis w).span_eq]
    apply le_antisymm (by rw [(productBasis w).span_eq]; exact le_top)
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    exact ⟨fun _ => naturalBasis j, constant_product j⟩
  refine ⟨hspan ▸ top_ne_bot, ?_⟩
  intro I hI
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hx, hxn⟩ := I.ne_bot_iff.mp hbot
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hxn (funext h)
  have isolate {y : Coordinates K V} (hy : y ∈ I) {j : V ⊕ V} (hj : y j ≠ 0) :
      productBasis w j ∈ I := by
    classical
    let k₀ : Fin m := ⟨0, by omega⟩
    have hmem := hI (fun k => if k = k₀ then y else naturalBasis j) ⟨k₀, by simpa using hy⟩
    rw [product_isolate hm] at hmem
    exact (I.smul_mem_iff hj).mp hmem
  have first_of_second (v : V) (hv : productBasis w (.inr v) ∈ I) :
      productBasis w (.inl v) ∈ I := by
    classical
    have matching : productBasis w (.inr v) = naturalBasis (.inl v) :=
      (constant_product (.inr v)).symm.trans (product_f w hm₀ v)
    have hv' : naturalBasis (K := K) (.inl v) ∈ I := matching ▸ hv
    exact isolate (j := .inl v) hv' (by simp [naturalBasis, Pi.basisFun_apply, Pi.single_apply])
  have second_of_first (v : V) (hv : productBasis w (.inl v) ∈ I) :
      productBasis w (.inr v) ∈ I :=
    isolate hv (by simp)
  obtain ⟨v, hv⟩ : ∃ v, productBasis w (.inl v) ∈ I := by
    cases i with
    | inl v => exact ⟨v, isolate hx hi⟩
    | inr v => exact ⟨v, first_of_second v (isolate hx hi)⟩
  have allFirst (u : V) : productBasis w (.inl u) ∈ I := by
    induction hc v u with
    | refl => exact hv
    | @tail u z _ hed ih =>
      classical
      by_cases h : z = u
      · exact h.symm ▸ ih
      · have row : productBasis w (.inl u) =
            naturalBasis (.inl u) + naturalBasis (.inr u) +
              ∑ a, w u a • naturalBasis (.inl a) :=
          (constant_product (.inl u)).symm.trans (product_e w hm₀ u)
        have coord : productBasis w (.inl u) (.inl z) = w u z :=
          (congrArg (fun x : Coordinates K V => x (.inl z)) row).trans (by
            simp [naturalBasis, Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply, mul_ite, h])
        exact isolate ih (coord.symm ▸ hed)
  apply top_unique
  rw [← (productBasis w).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  cases j with
  | inl u => exact allFirst u
  | inr u => exact second_of_first u (allFirst u)

/-- For arbitrary weights, simplicity is equivalent to directed strong connectivity
of the nonzero weight support. -/
theorem simple_iff [Nonempty V] (hm : 2 ≤ m) :
    IsSimple (product w m) ↔ ∀ v u, Relation.ReflTransGen (fun a b => w a b ≠ 0) v u :=
  ⟨stronglyConnected_of_simple, simple_of_stronglyConnected hm⟩

end FieldClassification

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
