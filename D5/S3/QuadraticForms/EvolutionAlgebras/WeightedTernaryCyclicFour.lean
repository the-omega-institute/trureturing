/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A weighted ternary evolution algebra realizes the cyclic group of order four. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Batteries.Tactic.OpenPrivate
import OmegaBuild.Commands

/-!
# A nonsplit cyclic-four ternary evolution algebra

The two directed edges on the core vertices have weights 1 and −1.
The signed simultaneous swap generates all automorphisms over a field of
characteristic different from two.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour

open scoped BigOperators Matrix
open PairedDigraphEvolutionAlgebra (Support pairedPerm paired_of_support)
open private diagonal diagonal_apply diagonal_basis diagonal_mixed Aut from
  D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
open private monomial_structure_eq from
  D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra

abbrev Index := Bool ⊕ Bool
abbrev Coordinates (R : Type*) := Index → R

variable {R : Type*} [CommRing R]

abbrev basis : Module.Basis Index R (Coordinates R) := Pi.basisFun R _

private def vertex : Index → Bool := Sum.elim id id

private def sign (v : Bool) : R := if v then -1 else 1

private def core (x : Bool → R) (v : Bool) : R := x v - sign v * x (!v)

/-- With the two paired families as blocks, the constant products are the
columns of `(x,y) ↦ (Lx+y,x)` for the signed core operator `L`. -/
private def transport : Coordinates R ≃ₗ[R] Coordinates R where
  toFun x := Sum.elim (fun v => core (fun w => x (.inl w)) v + x (.inr v))
    (fun v => x (.inl v))
  invFun y := Sum.elim (fun v => y (.inr v))
    (fun v => y (.inl v) - core (fun w => y (.inr w)) v)
  left_inv x := by
    funext i
    cases i <;> simp
  right_inv x := by
    funext i
    cases i <;> simp
  map_add' x y := by
    funext i
    cases i <;> (simp [core, mul_add] <;> ring)
  map_smul' a x := by
    funext i
    cases i <;> (simp [core] <;> ring)

private def products : Module.Basis Index R (Coordinates R) := basis.map transport

/-- The actual ternary product on the four natural basis vectors. -/
def product : MultilinearMap R (fun _ : Fin 3 => Coordinates R) (Coordinates R) :=
  diagonal basis products 3

private def coeff (i j : Index) : R :=
  match i, j with
  | .inl v, .inl w => if v = w then 1 else sign v
  | .inl v, .inr w => if v = w then 1 else 0
  | .inr v, .inl w => if v = w then 1 else 0
  | .inr _, .inr _ => 0

private theorem products_apply (i j : Index) : products (R := R) i j = coeff i j := by
  rcases i with (i | i) <;> rcases j with (j | j) <;> cases i <;> cases j <;>
    simp [products, transport, core, sign, coeff, Pi.basisFun_apply, Pi.single_apply]

/-- The full basis table, with the first summand indexing the two core vectors. -/
theorem multiplication_table :
    let e (v : Bool) := basis (R := R) (.inl v)
    let f (v : Bool) := basis (R := R) (.inr v)
    product (fun _ => e false) = e false + f false + e true ∧
    product (fun _ => e true) = e true + f true - e false ∧
    product (fun _ => f false) = e false ∧
    product (fun _ => f true) = e true ∧
    (∀ t : Fin 3 → Index, (∃ k l, t k ≠ t l) → product (basis (R := R) ∘ t) = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · exact diagonal_mixed (m := 3) (basis (R := R)) (products (R := R))
  all_goals
    rw [product, diagonal_basis (by decide : 0 < 3)] <;>
    funext j <;> rcases j with (j | j) <;> cases j <;>
    simp [products_apply, coeff, sign, Pi.basisFun_apply]

abbrev Automorphisms (R : Type*) [CommRing R] := Aut (K := R) (A := Coordinates R) (m := 3) product

private def swap := Equiv.swap false true
private def flip : Equiv.Perm Index := pairedPerm swap

@[simp] private theorem swap_apply (v : Bool) : swap v = !v := by cases v <;> decide

private def turn (x : Coordinates R) : Coordinates R :=
  Sum.elim (fun v => -sign v * x (.inl (!v))) (fun v => -sign v * x (.inr (!v)))

private theorem turn_turn (x : Coordinates R) : turn (turn x) = -x := by
  funext i
  rcases i with (v | v) <;> cases v <;> simp [turn, sign]

private def turnLinear : Coordinates R ≃ₗ[R] Coordinates R where
  toFun := turn
  invFun x := -turn x
  left_inv x := by
    change -turn (turn x) = x
    rw [turn_turn, neg_neg]
  right_inv x := by
    change turn (-turn x) = x
    funext i
    rcases i with (v | v) <;> cases v <;> simp [turn, sign]
  map_add' x y := by
    funext i
    cases i <;> simp [turn, mul_add]
  map_smul' a x := by
    funext i
    cases i <;> simp [turn] <;> ring

private def pointwiseProduct (x : Fin 3 → Coordinates R) : Coordinates R :=
  fun i => ∏ k, x k i

private theorem product_eq (x : Fin 3 → Coordinates R) :
    product x = transport (pointwiseProduct x) := by
  rw [product, diagonal_apply]
  change (∑ i, pointwiseProduct x i • transport (basis i)) = _
  simp_rw [← map_smul]
  rw [← map_sum]
  exact congrArg transport (basis.sum_equivFun (pointwiseProduct x))

private theorem turn_preserves (x : Fin 3 → Coordinates R) :
    turn (product x) = product (turn ∘ x) := by
  rw [product_eq, product_eq]
  funext i
  rcases i with (v | v) <;> cases v <;>
    (simp [turn, transport, core, sign, pointwiseProduct, Fin.prod_univ_succ] <;> ring)

/-- The signed simultaneous swap, acting by composition in the full automorphism group. -/
def J : Automorphisms R := ⟨turnLinear, turn_preserves⟩

theorem J_square (x : Coordinates R) : ((J (R := R) ^ 2).val) x = -x :=
  turn_turn x

private theorem J_four : J (R := R) ^ 4 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  change (J (R := R) ^ 2).val ((J (R := R) ^ 2).val x) = x
  rw [J_square, J_square, neg_neg]

private theorem J_basis (i : Index) :
    (J (R := R)).val (basis i) = sign (R := R) (vertex i) • basis (R := R) (flip i) := by
  funext j
  rcases i with (v | v) <;> rcases j with (w | w) <;> cases v <;> cases w <;>
    simp [J, turnLinear, turn, vertex, sign, flip, pairedPerm,
      Pi.basisFun_apply, Pi.single_apply]

private theorem coeff_support [Nontrivial R] (i j : Index) :
    coeff (R := R) i j ≠ 0 ↔ Support (fun v w : Bool => v ≠ w) i j := by
  rcases i with (v | v) <;> rcases j with (w | w) <;> cases v <;> cases w <;>
    simp [coeff, sign, Support]

private def weight (s : Bool) (i : Index) : R :=
  if s then sign (vertex i) else 1

private def perm (s : Bool) : Equiv.Perm Index := if s then flip else 1

/-- The support restricts the permutation to a paired swap or the identity.
The two signed edges determine the relative weights. -/
private theorem classify_weights [Nontrivial R] (p : Equiv.Perm Index) (a : Index → R)
    (ha : ∀ i, IsUnit (a i))
    (heq : ∀ i j, a j * coeff i j = a i ^ 3 * coeff (p i) (p j)) :
    ∃ s : Bool, p = perm s ∧ (a (.inl false)) ^ 2 = 1 ∧
      ∀ i, a i = a (.inl false) * weight s i := by
  have hs (i j : Index) :
      Support (fun v w : Bool => v ≠ w) (p i) (p j) ↔
      Support (fun v w : Bool => v ≠ w) i j := by
    rw [← coeff_support (R := R), ← coeff_support (R := R)]
    have cancel (u c : R) (hu : IsUnit u) : u * c = 0 ↔ c = 0 :=
      ⟨fun h => hu.mul_left_cancel (h.trans (mul_zero u).symm), fun h => by simp [h]⟩
    change (¬ coeff (p i) (p j) = 0) ↔ (¬ coeff i j = 0)
    exact not_congr (((cancel _ _ ((ha i).pow 3)).symm.trans
      (by rw [← heq i j])).trans (cancel _ _ (ha j)))
  obtain ⟨σ, hp⟩ := paired_of_support (fun v w : Bool => v ≠ w) p hs (fun _ h => h rfl)
  have hperm : ∃ s : Bool, p = perm s := by
    rw [hp]
    cases h : σ.val false with
    | false =>
      have ht : σ.val true = true := by
        cases ht : σ.val true
        · exact False.elim (Bool.false_ne_true (σ.val.injective (h.trans ht.symm)))
        · rfl
      refine ⟨false, ?_⟩
      have hσ : σ.val = 1 := Equiv.ext (fun v => by
        cases v
        · exact h
        · exact ht)
      rw [hσ]
      apply Equiv.ext
      intro i
      cases i <;> rfl
    | true =>
      have ht : σ.val true = false := by
        cases ht : σ.val true
        · rfl
        · exact False.elim (Bool.false_ne_true (σ.val.injective (h.trans ht.symm)))
      refine ⟨true, ?_⟩
      have hσ : σ.val = swap := Equiv.ext (fun v => by
        cases v
        · simpa using h
        · simpa using ht)
      rw [hσ]
      rfl
  obtain ⟨s, rfl⟩ := hperm
  have cube (v : Bool) : a (.inl v) ^ 3 = a (.inl v) := by
    have h := heq (.inl v) (.inl v)
    cases s <;> cases v <;> simpa [perm, flip, pairedPerm, coeff] using h.symm
  have hf (v : Bool) : a (.inr v) = a (.inl v) := by
    have h := heq (.inl v) (.inr v)
    cases s <;> cases v <;> simpa [perm, flip, pairedPerm, coeff, cube] using h
  have h01 := heq (.inl false) (.inl true)
  refine ⟨s, rfl, (ha (.inl false)).mul_left_cancel ?_, ?_⟩
  · rw [mul_one, ← pow_succ', cube]
  · intro i
    rcases i with (v | v) <;> cases v <;> cases s <;>
      simp [hf, weight, vertex, sign] <;>
      simpa [perm, flip, pairedPerm, coeff, sign, cube] using h01

private abbrev CyclicFour := Multiplicative (ZMod 4)

private def powers : CyclicFour →* Automorphisms R where
  toFun g := J ^ g.toAdd.val
  map_one' := by change J ^ 0 = 1; exact pow_zero _
  map_mul' g h := by
    change J ^ (g.toAdd + h.toAdd).val = J ^ g.toAdd.val * J ^ h.toAdd.val
    rw [← pow_add, ZMod.val_add]
    generalize g.toAdd.val + h.toAdd.val = n
    conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, J_four, one_pow, mul_one]

private theorem exists_power {K : Type*} [Field K] (f : Automorphisms K)
    : ∃ g : CyclicFour, powers g = f := by
  let b := basis (R := K)
  let c := products (R := K)
  let g : PairedDigraphEvolutionAlgebra.Aut
      (PairedDigraphEvolutionAlgebra.diagonal b c 3) := f
  obtain ⟨p, a, hu, h⟩ := PairedDigraphEvolutionAlgebra.monomial (m := 3)
    (by decide) b c c.linearIndependent g
  change ∀ i, f.val (basis (R := K) i) = a i • basis (R := K) (p i) at h
  have heq (i j : Index) : a j * coeff i j = a i ^ 3 * coeff (p i) (p j) := by
    simpa only [b, c, basis, Pi.basisFun_equivFun, LinearEquiv.refl_apply, products_apply] using
      monomial_structure_eq (m := 3) (by decide) b c g p a h i j
  obtain ⟨s, rfl, hsq, ha⟩ := classify_weights p a (fun i => isUnit_iff_ne_zero.mpr (hu i)) heq
  have hsign : a (.inl false) = 1 ∨ a (.inl false) = -1 := sq_eq_one_iff.mp hsq
  obtain hsign | hsign := hsign
  · cases s
    · refine ⟨Multiplicative.ofAdd 0, Subtype.ext ?_⟩
      apply LinearEquiv.toLinearMap_injective
      apply basis.ext
      intro i
      simpa [powers, hsign, perm, weight, ha] using (h i).symm
    · refine ⟨Multiplicative.ofAdd 1, Subtype.ext ?_⟩
      apply LinearEquiv.toLinearMap_injective
      apply basis.ext
      intro i
      change (J ^ 1 : Automorphisms K).val (basis i) = f.val (basis i)
      rw [pow_one, J_basis, h i, ha i, hsign]
      simp [perm, weight]
  · cases s
    · refine ⟨Multiplicative.ofAdd 2, Subtype.ext ?_⟩
      apply LinearEquiv.toLinearMap_injective
      apply basis.ext
      intro i
      change (J ^ 2 : Automorphisms K).val (basis i) = f.val (basis i)
      rw [J_square, h i, ha i, hsign]
      simp [perm, weight]
    · refine ⟨Multiplicative.ofAdd 3, Subtype.ext ?_⟩
      apply LinearEquiv.toLinearMap_injective
      apply basis.ext
      intro i
      change (J ^ 3 : Automorphisms K).val (basis i) = f.val (basis i)
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
      change (J ^ 2 : Automorphisms K).val ((J (R := K)).val (basis (R := K) i)) = f.val (basis i)
      rw [J_square, J_basis, h i, ha i, hsign]
      simp [perm, weight]

private theorem powers_probe (n : Fin 4) :
    ((J (R := R) ^ (n : ℕ)).val (basis (.inl false))) =
      ![basis (.inl false), basis (.inl true), -basis (.inl false), -basis (.inl true)] n := by
  fin_cases n
  · rfl
  · change (J ^ 1 : Automorphisms R).val (basis (.inl false)) = _
    rw [pow_one, J_basis]
    simp [flip, pairedPerm, sign, vertex]
  · exact J_square _
  · change (J ^ 3 : Automorphisms R).val (basis (.inl false)) = _
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
    change (J ^ 2 : Automorphisms R).val ((J (R := R)).val (basis (R := R) (.inl false))) = _
    rw [J_square, J_basis]
    simp [flip, pairedPerm, vertex, sign]

/-- The exact field automorphism group, with the generator sent to the signed swap. -/
def fieldMulEquiv {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) :
    { φ : Multiplicative (ZMod 4) ≃* Automorphisms K //
      ∀ g, φ g = J ^ g.toAdd.val } := by
  have hinj : Function.Injective (powers (R := K)) := by
    intro g h he
    let g' : Fin 4 := ⟨g.toAdd.val, ZMod.val_lt _⟩
    let h' : Fin 4 := ⟨h.toAdd.val, ZMod.val_lt _⟩
    suffices g' = h' from ZMod.val_injective 4 (congrArg Fin.val this)
    have hv := congrArg (fun f : Automorphisms K => f.val (basis (.inl false))) he
    change (J ^ (g' : ℕ) : Automorphisms K).val (basis (.inl false)) =
      (J ^ (h' : ℕ) : Automorphisms K).val (basis (.inl false)) at hv
    rw [powers_probe, powers_probe] at hv
    have hn : (1 : K) ≠ -1 := by
      intro hh
      apply h₂
      linear_combination hh
    generalize hg : g' = a at hv ⊢
    generalize hh : h' = b at hv ⊢
    have h0 := congrFun hv (.inl false)
    have h1 := congrFun hv (.inl true)
    clear hv
    fin_cases a <;> fin_cases b <;>
      simp [Pi.basisFun_apply, hn, Ne.symm hn] at h0 h1 ⊢
  exact ⟨MulEquiv.ofBijective powers ⟨hinj, exists_power⟩, fun _ => rfl⟩

section RingPoints

open DiagonalRingMonomial

private abbrev matrix (f : Coordinates R ≃ₗ[R] Coordinates R) : Matrix Index Index R :=
  LinearMap.toMatrix' f.toLinearMap

private theorem matrix_inverse (f : Coordinates R ≃ₗ[R] Coordinates R) :
    matrix f * matrix f.symm = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact f.apply_symm_apply x

private theorem matrix_preserves (f : Automorphisms R) :
    ∀ x, Matrix.toLin basis basis (matrix f.val) (product x) =
      product (Matrix.toLin basis basis (matrix f.val) ∘ x) := by
  have h : Matrix.toLin basis basis (matrix f.val) = f.val.toLinearMap := by
    exact Matrix.toLin_toMatrix basis basis f.val.toLinearMap
  rw [h]
  exact f.property

private theorem constant_product (i : Index) :
    product (fun _ => basis (R := R) i) = products i := by
  unfold product
  exact diagonal_basis (m := 3) (by decide) (basis (R := R)) (products (R := R)) i

private theorem mixed_product (t : Fin 3 → Index) (ht : ∃ k l, t k ≠ t l) :
    product (basis (R := R) ∘ t) = 0 := by
  unfold product
  exact diagonal_mixed (m := 3) (basis (R := R)) (products (R := R)) t ht

open Classical in
private theorem ringMonomial (f : Automorphisms R) :
    PermutationDecomposition (matrix f.val) (matrix f.val.symm) :=
  product_preserving_monomial (basis (R := R)) products product (by decide : 2 ≤ 3)
    _ _ (matrix_inverse f.val) constant_product mixed_product (matrix_preserves f)

private def firstAxis : Index := .inl false
private def secondAxis : Index := .inl true

private def u (f : Automorphisms R) : R := f.val (basis (R := R) firstAxis) firstAxis
private def v (f : Automorphisms R) : R := f.val (basis (R := R) firstAxis) secondAxis

private theorem projected_turn (s : Bool) (x : Coordinates R) (i : Index) :
    weight s (perm s i) * x (perm s i) = if s then turn x i else x i := by
  cases s
  · simp [weight, perm]
  · rcases i with (b | b) <;> cases b <;>
      simp [weight, perm, flip, pairedPerm, vertex, sign, turn]

private theorem ring_shape (f : Automorphisms R) :
    u f ^ 2 + v f ^ 2 = 1 ∧ u f * v f = 0 ∧
    ∀ x i, f.val x i = u f * x i + v f * turn x i := by
  classical
  let A := matrix f.val
  let B := matrix f.val.symm
  let h := ringMonomial f
  let e := permutationIdempotent A B
  have localShape (σ : Equiv.Perm Index) :
      e σ * (u f ^ 2 + v f ^ 2) = e σ * 1 ∧ e σ * (u f * v f) = e σ * 0 ∧
      ∀ x i, e σ * f.val x i = e σ * (u f * x i + v f * turn x i) := by
    by_cases hz : e σ = 0
    · simp [hz]
    let C := (h.partition.idem σ).Corner
    let _ : Nontrivial C :=
      nontrivial_of_ne 1 0 (fun hh => hz (congrArg Subtype.val hh))
    let proj : R →+* C := cornerProjection h.partition σ
    have hval (a : R) : (proj a).val = e σ * a :=
      cornerProjection_val h.partition σ a
    have hmul (a : R) : proj (e σ * a) = proj a := by
      apply Subtype.ext
      rw [hval, hval, ← mul_assoc]
      exact congrArg (· * a) (h.partition.idem σ).eq
    let a (i : Index) := proj (A (σ.symm i) i)
    have hu (i : Index) : IsUnit (a i) := by
      simpa only [a, σ.apply_symm_apply] using h.corner_unit σ (σ.symm i)
    have hcoeff (i j : Index) :
        a j * coeff i j = a i ^ 3 * coeff (σ.symm i) (σ.symm j) := by
      have hc := projected_structure_coefficients (basis (R := R)) products product
        (by decide : 2 ≤ 3) A B (matrix_inverse f.val) constant_product mixed_product
        (matrix_preserves f) σ (σ.symm j) i
      simp only [basis, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
        σ.apply_symm_apply, products_apply] at hc
      change (e σ * A (σ.symm j) j) * coeff i j =
        (e σ * A (σ.symm i) i) ^ 3 * coeff (σ.symm i) (σ.symm j) at hc
      have hmap (k l : Index) : proj (coeff k l) = coeff k l := by
        rcases k with (k | k) <;> rcases l with (l | l) <;> cases k <;> cases l <;>
          simp [coeff, sign]
      simpa only [map_mul, map_pow, hmul, hmap] using congrArg proj hc
    obtain ⟨s, hs, hsq, ha⟩ := classify_weights σ.symm a hu hcoeff
    have hp (i : Index) : σ i = perm s i := by
      have hh := congrArg Equiv.symm hs
      cases s
      · have hi := congrFun (congrArg Equiv.toFun hh) i
        change σ i = i at hi
        exact hi
      · have hflip : flip.symm = flip := by
          apply Equiv.ext
          intro j
          rcases j with (w | w) <;> cases w <;> rfl
        have hi := congrFun (congrArg Equiv.toFun hh) i
        simpa [perm, hflip] using hi
    have hweight (i : Index) : proj (weight s i) = weight s i := by
      rcases i with (i | i) <;> cases i <;> cases s <;> simp [weight, sign, vertex]
    have hact (x : Coordinates R) (i : Index) :
        proj (f.val x i) = a firstAxis * proj (if s then turn x i else x i) := by
      have hx := h.action σ x i
      change e σ * (A *ᵥ x) i = (e σ * A i (σ i)) * x (σ i) at hx
      rw [LinearMap.toMatrix'_mulVec] at hx
      have hx' := congrArg proj hx
      simp only [map_mul, hmul, LinearEquiv.coe_coe] at hx'
      have hai : a (σ i) = proj (A i (σ i)) := by simp [a]
      rw [← hai, ha, hp, ← hweight, mul_assoc, ← map_mul, projected_turn] at hx'
      exact hx'
    have hprobe0 : proj (u f) = if s then 0 else a firstAxis := by
      unfold u
      rw [hact]
      cases s <;> simp [firstAxis, turn, sign]
    have hprobe1 : proj (v f) = if s then a firstAxis else 0 := by
      unfold v
      rw [hact]
      cases s <;> simp [firstAxis, secondAxis, turn, sign]
    have projEq {a b : R} (eq : proj a = proj b) : e σ * a = e σ * b := by
      rw [← hval, ← hval, eq]
    refine ⟨projEq ?_, projEq ?_, fun x i => projEq ?_⟩
    · cases s <;> simpa [hprobe0, hprobe1] using (show a firstAxis ^ 2 = 1 from hsq)
    · cases s <;> simp [hprobe0, hprobe1]
    · rw [hact]
      cases s <;> simp [hprobe0, hprobe1]
  have global {a b : R} (heq : ∀ σ, e σ * a = e σ * b) : a = b := by
    have hsum : ∑ σ, e σ = 1 := h.partition.complete
    rw [← one_mul a, ← one_mul b, ← hsum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun σ _ => heq σ)
  exact ⟨global (fun σ => (localShape σ).1), global (fun σ => (localShape σ).2.1),
    fun x i => global (fun σ => (localShape σ).2.2 x i)⟩

private theorem pow_three_apply (x : Coordinates R) :
    ((J (R := R) ^ 3).val) x = -turn x := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
  change (J (R := R) ^ 2).val (turn x) = -turn x
  exact J_square _

private def mixture (q : Fin 4 → R) (x : Coordinates R) : Coordinates R :=
  ∑ n, q n • (J (R := R) ^ (n : ℕ)).val x

private theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

private theorem mixture_apply (q : Fin 4 → R) (x : Coordinates R) (i : Index) :
    mixture q x i = (q 0 - q 2) * x i + (q 1 - q 3) * turn x i := by
  unfold mixture
  rw [Fin.sum_univ_four]
  change q 0 * (J (R := R) ^ 0).val x i + q 1 * (J (R := R) ^ 1).val x i +
    q 2 * (J (R := R) ^ 2).val x i + q 3 * (J (R := R) ^ 3).val x i = _
  rw [pow_zero, pow_one, J_square, pow_three_apply]
  change q 0 * x i + q 1 * turn x i + q 2 * (-x i) + q 3 * (-turn x i) = _
  ring

private theorem exists_mixture (h₂ : IsUnit (2 : R)) (f : Automorphisms R) :
    ∃ q : Fin 4 → R, CompleteOrthogonalIdempotents q ∧ ∀ x, f.val x = mixture q x := by
  obtain ⟨hs, hv, hf⟩ := ring_shape f
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp h₂
  let a := u f
  let b := v f
  change a ^ 2 + b ^ 2 = 1 at hs
  change a * b = 0 at hv
  have aCube : a ^ 3 = a := by linear_combination a * hs - b * hv
  have bCube : b ^ 3 = b := by linear_combination b * hs - a * hv
  have hA : (a ^ 2 + a) * (a ^ 2 - a) = 0 := by linear_combination a * aCube
  have hB : (b ^ 2 + b) * (b ^ 2 - b) = 0 := by linear_combination b * bCube
  let q : Fin 4 → R := ![d * (a ^ 2 + a), d * (b ^ 2 + b),
    d * (a ^ 2 - a), d * (b ^ 2 - b)]
  have q0 : q 0 = d * (a ^ 2 + a) := rfl
  have q1 : q 1 = d * (b ^ 2 + b) := rfl
  have q2 : q 2 = d * (a ^ 2 - a) := rfl
  have q3 : q 3 = d * (b ^ 2 - b) := rfl
  refine ⟨q, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    rcases four_cases i with rfl | rfl | rfl | rfl <;>
      rcases four_cases j with rfl | rfl | rfl | rfl <;>
      (try exact (hij rfl).elim) <;> simp only [q0, q1, q2, q3] <;>
      first
      | linear_combination d ^ 2 * hA
      | linear_combination d ^ 2 * hB
      | linear_combination d ^ 2 * (a + 1) * (b + 1) * hv
      | linear_combination d ^ 2 * (a + 1) * (b - 1) * hv
      | linear_combination d ^ 2 * (a - 1) * (b + 1) * hv
      | linear_combination d ^ 2 * (a - 1) * (b - 1) * hv
  · rw [Fin.sum_univ_four]
    change d * (a ^ 2 + a) + d * (b ^ 2 + b) +
      d * (a ^ 2 - a) + d * (b ^ 2 - b) = 1
    linear_combination 2 * d * hs + hd
  · intro x
    funext i
    rw [mixture_apply, hf]
    change a * x i + b * turn x i =
      (d * (a ^ 2 + a) - d * (a ^ 2 - a)) * x i +
      (d * (b ^ 2 + b) - d * (b ^ 2 - b)) * turn x i
    linear_combination -(a * x i + b * turn x i) * hd

private theorem mixture_injective (h₂ : IsUnit (2 : R))
    (q r : Fin 4 → R) (hq : CompleteOrthogonalIdempotents q)
    (hr : CompleteOrthogonalIdempotents r) (h : ∀ x, mixture q x = mixture r x) : q = r := by
  have hprobe (i : Index) := congrFun (h (basis (R := R) firstAxis)) i
  simp only [mixture_apply] at hprobe
  have h02 : q 0 - q 2 = r 0 - r 2 := by
    simpa [firstAxis, turn, sign] using hprobe firstAxis
  have h13 : q 1 - q 3 = r 1 - r 3 := by
    simpa [firstAxis, secondAxis, turn, sign] using hprobe secondAxis
  have hsum (p : Fin 4 → R) (hp : CompleteOrthogonalIdempotents p)
      (i j : Fin 4) (hne : i ≠ j) : (p i - p j) ^ 2 = p i + p j := by
    linear_combination (hp.idem i).eq + (hp.idem j).eq - 2 * hp.ortho hne
  have hsum02 := congrArg (· ^ (2 : ℕ)) h02
  have hsum13 := congrArg (· ^ (2 : ℕ)) h13
  rw [hsum q hq 0 2 (by decide), hsum r hr 0 2 (by decide)] at hsum02
  rw [hsum q hq 1 3 (by decide), hsum r hr 1 3 (by decide)] at hsum13
  funext n
  apply h₂.mul_left_cancel
  rcases four_cases n with rfl | rfl | rfl | rfl
  · linear_combination hsum02 + h02
  · linear_combination hsum13 + h13
  · linear_combination hsum02 - h02
  · linear_combination hsum13 - h13

/-- Every automorphism over a commutative ring in which 2 is a unit is a unique
orthogonal idempotent mixture of the four powers of the signed swap. -/
theorem unique_idempotent_mixture (h₂ : IsUnit (2 : R)) (f : Automorphisms R) :
    ∃! q : Fin 4 → R, CompleteOrthogonalIdempotents q ∧
      ∀ x, f.val x = ∑ n, q n • (J (R := R) ^ (n : ℕ)).val x := by
  obtain ⟨q, hq, hf⟩ := exists_mixture h₂ f
  refine ⟨q, ⟨hq, hf⟩, ?_⟩
  intro r hr
  exact mixture_injective h₂ r q hr.1 hq (fun x => (hr.2 x).symm.trans (hf x))

private def sumAction (q : Fin 4 → R) (F : Fin 4 → Coordinates R ≃ₗ[R] Coordinates R) :
    Coordinates R →ₗ[R] Coordinates R :=
  ∑ n, q n • (F n).toLinearMap

private theorem project_sumAction {q : Fin 4 → R} (hq : CompleteOrthogonalIdempotents q)
    (F : Fin 4 → Coordinates R ≃ₗ[R] Coordinates R) (n : Fin 4) (x : Coordinates R) :
    q n • sumAction q F x = q n • F n x := by
  simp only [sumAction, LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_eq_single n]
  · rw [(hq.idem n).eq]
  · intro k _ hk
    rw [hq.ortho hk.symm, zero_smul]
  · simp

private theorem eq_of_partition {q : Fin 4 → R} (hq : CompleteOrthogonalIdempotents q)
    {x y : Coordinates R} (h : ∀ n, q n • x = q n • y) : x = y := by
  rw [← one_smul R x, ← one_smul R y, ← hq.complete, Finset.sum_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun n _ => h n)

private def partitionAction {q : Fin 4 → R} (hq : CompleteOrthogonalIdempotents q) :
    Automorphisms R := by
  let F (n : Fin 4) := (J (R := R) ^ (n : ℕ)).val
  let T := sumAction q F
  let S := sumAction q (fun n => (F n).symm)
  have hT (n : Fin 4) (x : Coordinates R) : q n • T x = q n • F n x :=
    project_sumAction hq F n x
  have hS (n : Fin 4) (x : Coordinates R) : q n • S x = q n • (F n).symm x :=
    project_sumAction hq _ n x
  refine ⟨{ T with invFun := S, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · intro x
    apply eq_of_partition hq
    intro n
    change q n • S (T x) = q n • x
    rw [hS, ← map_smul, hT, map_smul, LinearEquiv.symm_apply_apply]
  · intro x
    apply eq_of_partition hq
    intro n
    change q n • T (S x) = q n • x
    rw [hT, ← map_smul, hS, map_smul, LinearEquiv.apply_symm_apply]
  · intro x
    change T (product x) = product (T ∘ x)
    apply eq_of_partition hq
    intro n
    rw [hT]
    have scale (y : Fin 3 → Coordinates R) :
        product (fun k => q n • y k) = q n • product y := by
      rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        (hq.idem n).pow_eq (by decide : 3 ≠ 0)]
    change q n • (J (R := R) ^ (n : ℕ)).val (product x) = _
    rw [(J (R := R) ^ (n : ℕ)).property x]
    rw [← scale, ← scale]
    congr 1
    funext k
    exact (hT n (x k)).symm

/-- The full ring-point classification, in both directions, by the action of the four powers. -/
def ringPointsEquiv (h₂ : IsUnit (2 : R)) :
    { φ : {q : Fin 4 → R // CompleteOrthogonalIdempotents q} ≃ Automorphisms R //
      ∀ q x, (φ q).val x = ∑ n, q.val n • (J (R := R) ^ (n : ℕ)).val x } := by
  have apply (q : {q : Fin 4 → R // CompleteOrthogonalIdempotents q}) (x : Coordinates R) :
      (partitionAction q.property).val x = mixture q.val x := by
    simp only [partitionAction, sumAction, mixture, LinearEquiv.ofLinear_apply,
      LinearEquiv.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
  let act (q : {q : Fin 4 → R // CompleteOrthogonalIdempotents q}) := partitionAction q.property
  have hinj : Function.Injective act := by
    intro q r h
    apply Subtype.ext
    apply mixture_injective h₂ q.val r.val q.property r.property
    intro x
    rw [← apply, ← apply]
    exact congrArg (fun f : Automorphisms R => f.val x) h
  have hsurj : Function.Surjective act := by
    intro f
    obtain ⟨q, hq, hf⟩ := exists_mixture h₂ f
    refine ⟨⟨q, hq⟩, Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
    exact (apply ⟨q, hq⟩ x).trans (hf x).symm
  exact ⟨Equiv.ofBijective act ⟨hinj, hsurj⟩, apply⟩

end RingPoints

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedTernaryCyclicFour
