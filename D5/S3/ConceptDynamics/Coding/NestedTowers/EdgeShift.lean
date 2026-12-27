/- GID: D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Towers form the edge shift of the transfer matrix, with zeta function 1 / det(1 - zM). -/

import D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
import D5.S3.Zeros.GRH.Lib.GaloisRep.Pseudocharacter.FibreSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The edge shift of the transfer matrix

The transfer matrix of a family of maps `g : B → A → A` counts the letters that move `a` to `a'`:
`M_{a,a'} = #{b : g_b(a) = a'}`. Every row sums to `|B|`.

* `conjugate_towerShift_edgeShift`: the layer shift of towers is conjugate to the edge shift of the
  transfer matrix of the maps `g_b`, and each row of that matrix sums to the number `N` of bodies.
* `zeta_towers`: the towers of period `n ≥ 1` number `tr(M^n)`, and for `|z| < 1/N` the zeta series
  `∑ p_n z^n / n` has exponential `1 / det(1 - zM)`.
* `conjugate_fullShift_conditions`: a conjugacy to the full shift on `R` symbols forces `R = N`,
  `tr(M^n) = N^n` and `det(x - M) = x^{|A|-1}(x - N)`; equal rows of `M`, or injectivity of the body
  map, give a conjugacy to the full shift on `N` symbols.
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift

open Set SymbolicDynamics SymbolicDynamics.FullShift
open D5.S1.Dynamics.Symbolic.SkewProductOrbits D5.S1.Dynamics.Symbolic.SubshiftConjugacy
open D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates

/-- The transfer matrix `M_{a,a'} = #{b : g_b(a) = a'}`. -/
noncomputable def transfer {A B : Type*} (g : B → A → A) : Matrix A A ℕ :=
  fun a a' => Nat.card {b : B // g b a = a'}

/-- The two-sided edge shift of a matrix of natural numbers: bi-infinite paths in the directed graph
with `M a a'` edges from `a` to `a'`, as a Mathlib subshift over a discrete vertex set. For
`A = Fin n` the points are the paths `Path M` of
`D5.S3.ConceptDynamics.Coding.CountedMatrixOverlap`. -/
def edgeShift {A : Type*} [TopologicalSpace A] [DiscreteTopology A] (M : Matrix A A ℕ) :
    Subshift (Σ p : A × A, Fin (M p.1 p.2)) ℤ where
  carrier := {e | ∀ k, (e k).1.2 = (e (k + 1)).1.1}
  isClosed := by
    have : {e : ℤ → Σ p : A × A, Fin (M p.1 p.2) | ∀ k, (e k).1.2 = (e (k + 1)).1.1} =
        ⋂ k : ℤ, {e | (e k).1.2 = (e (k + 1)).1.1} := by ext e; simp
    rw [this]
    refine isClosed_iInter fun k => isClosed_eq ?_ ?_
    · exact (continuous_of_discreteTopology
        (f := fun c : Σ p : A × A, Fin (M p.1 p.2) => c.1.2)).comp (continuous_apply _)
    · exact (continuous_of_discreteTopology
        (f := fun c : Σ p : A × A, Fin (M p.1 p.2) => c.1.1)).comp (continuous_apply _)
  mapsTo := by
    intro n e he k
    simpa [shift_apply, add_assoc] using he (n + k)

private theorem conjugate_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {S : Subshift X ℤ} {T : Subshift Y ℤ} {U : Subshift Z ℤ}
    (h : Conjugate S T) (h' : Conjugate T U) : Conjugate S U := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun x => ?_⟩
  have h2 : e ⟨shift 1 (x : ℤ → X), S.mapsTo 1 x.2⟩ = ⟨shift 1 (e x : ℤ → Y), T.mapsTo 1 (e x).2⟩ :=
    Subtype.ext (he x)
  simp only [Homeomorph.trans_apply]
  rw [h2, hf]

private theorem conjugate_of_letter {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {S : Subshift X ℤ} {T : Subshift Y ℤ} {φ : X → Y}
    (hφ : Continuous φ) (h : BijOn (fun x k => φ (x k)) S.carrier T.carrier) : Conjugate S T := by
  obtain ⟨e, -, he⟩ := exists_homeomorph_of_letter hφ h
  exact ⟨e, he⟩

private theorem sum_transfer {A B : Type*} [Fintype A] [Finite B] (g : B → A → A) (a : A) :
    ∑ a', transfer g a a' = Nat.card B := by
  classical
  have := Fintype.ofFinite B
  simp only [transfer, Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun b => g b a)

private theorem bijOn_letter {X Y : Type*} {φ : X → Y} (hφ : Function.Bijective φ)
    {S : Set (ℤ → X)} {T : Set (ℤ → Y)} (h : ∀ x, x ∈ S ↔ (fun k => φ (x k)) ∈ T) :
    BijOn (fun (x : ℤ → X) k => φ (x k)) S T := by
  refine ⟨fun x hx => (h x).1 hx, fun x _ x' _ hx => funext fun k => hφ.1 (congrFun hx k),
    fun y hy => ?_⟩
  choose f hf using hφ.2
  exact ⟨fun k => f (y k), (h _).2 (by simpa only [hf] using hy), funext fun k => hf (y k)⟩

private theorem conjugate_edgeShift {A B : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [Finite B] [TopologicalSpace B] [DiscreteTopology B] (g : B → A → A) :
    Conjugate (orbitShift g) (edgeShift (transfer g)) := by
  let ε : ∀ a a', {b : B // g b a = a'} ≃ Fin (transfer g a a') := fun a a' => Finite.equivFin _
  let φ : B × A → Σ p : A × A, Fin (transfer g p.1 p.2) :=
    fun c => ⟨(c.2, g c.1 c.2), ε _ _ ⟨c.1, rfl⟩⟩
  let ψ : (Σ p : A × A, Fin (transfer g p.1 p.2)) → B × A :=
    fun e => (((ε e.1.1 e.1.2).symm e.2).1, e.1.1)
  have hψφ : Function.LeftInverse ψ φ := fun c => by simp [φ, ψ]
  have hφψ : Function.RightInverse ψ φ := by
    rintro ⟨⟨a, a'⟩, i⟩
    obtain ⟨⟨b, rfl⟩, rfl⟩ := (ε a a').surjective i
    simp [φ, ψ]
  refine conjugate_of_letter (φ := φ) continuous_of_discreteTopology
    (bijOn_letter ⟨hψφ.injective, hφψ.surjective⟩ fun x => ?_)
  simp only [orbitShift, edgeShift, orbits, mem_ofPred_eq, φ]
  exact forall_congr' fun k => eq_comm

/-- Weighted path sums are entries of matrix powers. -/
private theorem sum_paths {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℕ) (n : ℕ)
    (f : A → A → ℕ) :
    ∑ p : Fin (n + 1) → A, (∏ i : Fin n, M (p i.castSucc) (p i.succ)) * f (p 0) (p (Fin.last n)) =
      ∑ a, ∑ a', (M ^ n) a a' * f a a' := by
  induction n generalizing f with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) A) _ (fun a => f a a)]
    · simp [Matrix.one_apply]
    · intro p
      exact (congrArg (· * f (p 0) (p 0)) (Fin.prod_univ_zero _)).trans (one_mul _)
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => A)).sum_comp, Fintype.sum_prod_type_right]
    have h : ∀ p : Fin (n + 1) → A, ∀ a : A,
        (∏ i : Fin (n + 1), M (Fin.snocEquiv (fun _ => A) (a, p) i.castSucc)
            (Fin.snocEquiv (fun _ => A) (a, p) i.succ)) *
          f (Fin.snocEquiv (fun _ => A) (a, p) 0)
            (Fin.snocEquiv (fun _ => A) (a, p) (Fin.last (n + 1))) =
        (∏ i : Fin n, M (p i.castSucc) (p i.succ)) * (M (p (Fin.last n)) a * f (p 0) a) := by
      intro p a
      have h0 : (Fin.snoc p a : Fin (n + 2) → A) 0 = p 0 := by
        exact Fin.snoc_castSucc (α := fun _ => A) a p 0
      have hs : ∀ i : Fin n, (Fin.snoc p a : Fin (n + 2) → A) (i.castSucc).succ = p i.succ := by
        intro i
        rw [← Fin.castSucc_succ]
        exact Fin.snoc_castSucc (α := fun _ => A) a p i.succ
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, hs, h0, Fin.succ_last, Fin.snoc_last]
      ring
    simp_rw [h, ← Finset.mul_sum]
    rw [ih (fun x y => ∑ a, M y a * f x a)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    ring

/-- Closed weighted paths of length `n + 1` are counted by the trace. -/
private theorem sum_cycles {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℕ) (n : ℕ) :
    ∑ y : ZMod (n + 1) → A, ∏ k, M (y k) (y (k + 1)) = (M ^ (n + 1)).trace := by
  change ∑ y : Fin (n + 1) → A, ∏ k, M (y k) (y (k + 1)) = (M ^ (n + 1)).trace
  have h := sum_paths M n (fun a a' => M a' a)
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, pow_succ, Matrix.mul_apply]
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp
  · simp

/-- Sequences of period `n` are functions on `ZMod n`. -/
private def unroll (n : ℕ) [NeZero n] (Z : Type*) :
    {x : ℤ → Z // ∀ k, x (k + n) = x k} ≃ (ZMod n → Z) where
  toFun x i := x.1 i.val
  invFun y := ⟨fun k => y k, fun k => by simp⟩
  left_inv x := by
    apply Subtype.ext
    funext k
    have h : ∀ m : ℤ, ∀ k, x.1 (k + m * n) = x.1 k := by
      intro m k
      have := (show Function.Periodic x.1 (n : ℤ) from x.2).int_mul m k
      simpa using this
    simp only [ZMod.val_intCast]
    rw [← h (k / n) (k % n), Int.emod_add_ediv_mul]
  right_inv y := by
    funext i
    simp

private theorem encard_periodic_orbits {A B : Type*} [Fintype A] [DecidableEq A] [Finite B]
    (g : B → A → A) {n : ℕ} (hn : 1 ≤ n) :
    {p : ℤ → B × A | (fun k => (p k).2) ∈ orbits g (fun k => (p k).1) ∧
      ∀ k, p (k + n) = p k}.encard = ((transfer g ^ n).trace : ℕ) := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let E := unroll (m + 1) (B × A)
  have hE : ∀ x : {x : ℤ → B × A // ∀ k, x (k + (m + 1 : ℕ)) = x k},
      ((fun k => (x.1 k).2) ∈ orbits g fun k => (x.1 k).1) ↔
        ∀ i, (E x (i + 1)).2 = g (E x i).1 (E x i).2 := by
    intro x
    have hx : ∀ k : ℤ, x.1 k = E x (k : ZMod (m + 1)) := fun k =>
      (congrFun (congrArg Subtype.val (E.symm_apply_apply x)) k).symm
    constructor
    · intro h i
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      have : (x.1 (k + 1)).2 = g (x.1 k).1 (x.1 k).2 := h k
      rw [hx (k + 1), hx k] at this
      push_cast at this
      exact this
    · intro h k
      change (x.1 (k + 1)).2 = g (x.1 k).1 (x.1 k).2
      rw [hx, hx k]
      push_cast
      exact h k
  let e₁ : {p : ℤ → B × A | (fun k => (p k).2) ∈ orbits g (fun k => (p k).1) ∧
      ∀ k, p (k + (m + 1 : ℕ)) = p k} ≃
      {p : ZMod (m + 1) → B × A // ∀ i, (p (i + 1)).2 = g (p i).1 (p i).2} :=
    { toFun := fun p => ⟨E ⟨p.1, p.2.2⟩, (hE ⟨p.1, p.2.2⟩).1 p.2.1⟩
      invFun := fun p => ⟨(E.symm p.1).1, (hE _).2 (by simpa using p.2), (E.symm p.1).2⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let e₂ : {p : ZMod (m + 1) → B × A // ∀ i, (p (i + 1)).2 = g (p i).1 (p i).2} ≃
      Σ y : ZMod (m + 1) → A, ∀ i, {b : B // g b (y i) = y (i + 1)} :=
    { toFun := fun p => ⟨fun i => (p.1 i).2, fun i => ⟨(p.1 i).1, (p.2 i).symm⟩⟩
      invFun := fun t => ⟨fun i => ((t.2 i).1, t.1 i), fun i => ((t.2 i).2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Set.encard, ENat.card_congr (e₁.trans e₂), ENat.card_eq_coe_fintype_card, Fintype.card_sigma,
    ← sum_cycles]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => by rw [transfer, Nat.card_eq_fintype_card]

private theorem exp_multiset_zeta (z : ℂ) (rs : Multiset ℂ) (h : ∀ x ∈ rs, ‖x * z‖ < 1) :
    ∃ S : ℂ, HasSum (fun k : ℕ => (rs.map (· ^ (k + 1))).sum * z ^ (k + 1) / (k + 1)) S ∧
      Complex.exp S = ((rs.map fun x => 1 - x * z).prod)⁻¹ := by
  induction rs using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons x rs ih =>
    obtain ⟨S, hS, he⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have hx := h x (Multiset.mem_cons_self x rs)
    refine ⟨-Complex.log (1 - x * z) + S, ?_, ?_⟩
    · refine ((Complex.hasSum_taylorSeries_neg_log' hx).add hS).congr_fun ?_
      intro k
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [mul_pow]
      ring
    · have hne : 1 - x * z ≠ 0 := by
        intro h0
        rw [← sub_eq_zero.1 h0] at hx
        simp at hx
      rw [Complex.exp_add, he, Complex.exp_neg, Complex.exp_log hne]
      simp [mul_comm]

/-- The Bowen–Lanford identity for a complex matrix whose eigenvalues lie in a disc. -/
private theorem exp_trace_zeta {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ)
    (h : ∀ x ∈ A.charpoly.roots, ‖x * z‖ < 1) :
    ∃ S : ℂ, HasSum (fun k : ℕ => (A ^ (k + 1)).trace * z ^ (k + 1) / (k + 1)) S ∧
      Complex.exp S = (Matrix.det (1 - z • A))⁻¹ := by
  obtain ⟨S, hS, he⟩ := exp_multiset_zeta z _ h
  have htr : ∀ m : ℕ, (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := fun m => by
    classical
    convert trace_pow_eq_sum_roots A m
  have hdet : (1 - z • A).det = (A.charpoly.roots.map fun x => 1 - x * z).prod := by
    classical
    have h1 := det_one_sub_smul_eq_prod_roots A z
    simp only [mul_comm z] at h1
    convert h1
  exact ⟨S, by simpa only [htr] using hS, by rw [he, hdet]⟩

/-- A complex matrix whose powers have the traces `R^m` for `m ≥ 1` has the characteristic
polynomial `x^{n-1} (x - R)`: compare it with a zero matrix of size `n - 1` and the number `R`. -/
private theorem charpoly_of_trace_pow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) (R : ℂ) (h : ∀ m, 1 ≤ m → (A ^ m).trace = R ^ m) :
    A.charpoly = Polynomial.X ^ (Fintype.card n - 1) * (Polynomial.X - Polynomial.C R) := by
  classical
  have key := charpoly_eq_mul_of_trace_pow_add (A := A)
    (B := (0 : Matrix (Fin (Fintype.card n - 1)) (Fin (Fintype.card n - 1)) ℂ))
    (S := ({()} : Finset Unit)) (α := fun _ => R) (h := fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h0 : (A ^ 0).trace = (Fintype.card n : ℂ) := by rw [pow_zero, Matrix.trace_one]
        have h1 : (Fintype.card n : ℂ) = ((Fintype.card n - 1 : ℕ) : ℂ) + 1 := by
          rw [Nat.cast_sub Fintype.card_pos]; simp
        simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, Finset.sum_singleton]
        rw [← h1, ← h0]
        convert rfl
      · have h2 := h m hm
        simp only [zero_pow hm.ne', Matrix.trace_zero, zero_add, Finset.sum_singleton]
        convert h2)
  rw [Finset.prod_singleton] at key
  have h0 : (0 : Matrix (Fin (Fintype.card n - 1)) (Fin (Fintype.card n - 1)) ℂ).charpoly =
      Polynomial.X ^ (Fintype.card n - 1) := by simp [Matrix.charpoly_zero]
  rw [← h0]
  convert key

private theorem norm_root_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℕ) (N : ℕ)
    (hM : ∀ a, ∑ a', M a a' = N) {x : ℂ} (hx : x ∈ (M.map (Nat.cast : ℕ → ℂ)).charpoly.roots) :
    ‖x‖ ≤ N := by
  have h1 : x ∈ spectrum ℂ (M.map (Nat.cast : ℕ → ℂ)) :=
    Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hx)
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h1
  obtain ⟨a, ha⟩ := eigenvalue_mem_ball h1
  rw [mem_closedBall_iff_norm] at ha
  have h2 : ‖(M.map (Nat.cast : ℕ → ℂ)) a a‖ + ∑ j ∈ Finset.univ.erase a,
      ‖(M.map (Nat.cast : ℕ → ℂ)) a j‖ = N := by
    rw [Finset.add_sum_erase _ (fun j => ‖(M.map (Nat.cast : ℕ → ℂ)) a j‖) (Finset.mem_univ a),
      ← hM a]
    simp
  calc ‖x‖ = ‖(x - (M.map (Nat.cast : ℕ → ℂ)) a a) + (M.map (Nat.cast : ℕ → ℂ)) a a‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ N := by rw [← h2]; linarith

private theorem trace_map_pow {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℕ) (k : ℕ) :
    ((M.map (Nat.cast : ℕ → ℂ)) ^ k).trace = ((M ^ k).trace : ℕ) := by
  have h : (M ^ k).map (Nat.cast : ℕ → ℂ) = (M.map (Nat.cast : ℕ → ℂ)) ^ k :=
    map_pow (Nat.castRingHom ℂ).mapMatrix M k
  rw [← h]
  simp [Matrix.trace]

/-- The full shift on `Y` has `|Y|^n` points of period `n`. -/
private theorem encard_periodic_fullShift {Y : Type*} [Finite Y] [TopologicalSpace Y] {n : ℕ}
    (hn : 1 ≤ n) :
    {x | x ∈ (fullShift Y ℤ).carrier ∧ ∀ k, x (k + n) = x k}.encard = (Nat.card Y ^ n : ℕ) := by
  have : NeZero n := ⟨by omega⟩
  have := Fintype.ofFinite Y
  have e : {x | x ∈ (fullShift Y ℤ).carrier ∧ ∀ k, x (k + n) = x k} ≃ (ZMod n → Y) :=
    (Equiv.subtypeEquivRight fun x => by simp [fullShift]).trans (unroll n Y)
  rw [Set.encard, ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fun, ZMod.card,
    Nat.card_eq_fintype_card]

/-- If all rows of the transfer matrix agree, the orbits over `g` are conjugate to a full shift. -/
private theorem conjugate_fullShift_of_rows {A B : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [Finite B] [TopologicalSpace B] [DiscreteTopology B]
    (g : B → A → A) (h : ∀ a a' c, transfer g a c = transfer g a' c) :
    Conjugate (orbitShift g) (fullShift (Fin (Nat.card B)) ℤ) := by
  have a₀ : A := Classical.arbitrary A
  let ε : ∀ a c, {b : B // g b a = c} ≃ Fin (transfer g a₀ c) := fun a c =>
    Finite.equivFinOfCardEq (h a a₀ c)
  let l : A → (B ≃ Σ c, Fin (transfer g a₀ c)) := fun a =>
    (Equiv.sigmaFiberEquiv fun b => g b a).symm.trans (Equiv.sigmaCongrRight (ε a))
  have hl : ∀ a b, (l a b).1 = g b a := fun _ _ => rfl
  let θ : (Σ c, Fin (transfer g a₀ c)) ≃ Fin (Nat.card B) :=
    Finite.equivFinOfCardEq (Nat.card_congr (l a₀).symm)
  refine conjugate_of_letter (φ := fun c : B × A => θ (l c.2 c.1)) continuous_of_discreteTopology
    ⟨fun _ _ => mem_univ _, ?_, ?_⟩
  · intro x hx x' hx' hxx
    have h1 : ∀ k, l (x k).2 (x k).1 = l (x' k).2 (x' k).1 := fun k =>
      θ.injective (congrFun hxx k)
    have h2 : ∀ k, (x k).2 = (x' k).2 := by
      intro k
      have h3 := hx (k - 1)
      have h4 := hx' (k - 1)
      simp only [sub_add_cancel] at h3 h4
      rw [h3, h4, ← hl, ← hl, h1]
    funext k
    refine Prod.ext ?_ (h2 k)
    have := h1 k
    rw [h2 k] at this
    exact (l _).injective this
  · intro t _
    let s : ℤ → Σ c, Fin (transfer g a₀ c) := fun k => θ.symm (t k)
    refine ⟨fun k => ((l (s (k - 1)).1).symm (s k), (s (k - 1)).1), fun k => ?_, ?_⟩
    · simp only [add_sub_cancel_right]
      rw [← hl, Equiv.apply_symm_apply]
    · funext k
      simp [s]

private theorem conjugate_fullShift_fin {Y : Type*} [Finite Y] [TopologicalSpace Y]
    [DiscreteTopology Y] : Conjugate (fullShift Y ℤ) (fullShift (Fin (Nat.card Y)) ℤ) :=
  conjugate_of_letter (φ := Finite.equivFin Y) continuous_of_discreteTopology
    (bijOn_letter (Finite.equivFin Y).bijective fun _ => by simp [fullShift])

variable {A I : Type*} [Finite I] [DecidableEq I]

/-- **Edge shift.** The layer shift of towers is conjugate to the edge shift of the transfer matrix
`M_{a,a'} = #{b : g_b(a) = a'}` of the maps `g_b`, and every row of `M` sums to the number of
bodies. -/
theorem conjugate_towerShift_edgeShift [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (i₀ : I) (q : (I → A) → A) :
    Conjugate (towerShift i₀ q) (edgeShift (transfer (feed i₀ q))) ∧
      ∀ a, ∑ a', transfer (feed i₀ q) a a' = Nat.card (Body A i₀) := by
  obtain ⟨e, -, -, he⟩ := tower_coordinates i₀ q
  exact ⟨conjugate_trans ⟨e, he⟩ (conjugate_edgeShift _), sum_transfer _⟩

private theorem encard_periodic_towers [Fintype A] [DecidableEq A] (i₀ : I) (q : (I → A) → A)
    {n : ℕ} (hn : 1 ≤ n) :
    {w : ℤ → I → I → A | IsTower i₀ q w ∧ ∀ k, w (k + n) = w k}.encard =
      ((transfer (feed i₀ q) ^ n).trace : ℕ) := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨e, -, -, he⟩ := tower_coordinates i₀ q
  exact (encard_periodic_of_conjugate ⟨e, he⟩ n).trans (encard_periodic_orbits _ hn)

/-- **Periodic towers and the zeta function.** For every `n ≥ 1` the number of towers with
`w_{k+n} = w_k` for all `k` is `tr(M^n)`. For `|z| < 1/N`, with `N` the number of bodies, the series
`∑ p_n z^n / n` over these numbers `p_n` converges, and its exponential is `1 / det(1 - z M)`. -/
theorem zeta_towers [Fintype A] [DecidableEq A] (i₀ : I) (q : (I → A) → A) :
    (∀ n : ℕ, 1 ≤ n → {w : ℤ → I → I → A | IsTower i₀ q w ∧ ∀ k, w (k + n) = w k}.encard =
      ((transfer (feed i₀ q) ^ n).trace : ℕ)) ∧
    ∀ z : ℂ, ‖z‖ < (Nat.card (Body A i₀) : ℝ)⁻¹ →
      ∃ S : ℂ, HasSum (fun k : ℕ =>
          ({w : ℤ → I → I → A | IsTower i₀ q w ∧ ∀ j, w (j + (k + 1 : ℕ)) = w j}.ncard : ℂ) *
            z ^ (k + 1) / (k + 1)) S ∧
        Complex.exp S =
          (Matrix.det (1 - z • (transfer (feed i₀ q)).map (Nat.cast : ℕ → ℂ)))⁻¹ := by
  refine ⟨fun n hn => encard_periodic_towers i₀ q hn, fun z hz => ?_⟩
  have hN : (0 : ℝ) < Nat.card (Body A i₀) := by
    have := (norm_nonneg z).trans_lt hz
    exact inv_pos.1 this
  obtain ⟨S, hS, he⟩ := exp_trace_zeta ((transfer (feed i₀ q)).map (Nat.cast : ℕ → ℂ)) z
    fun x hx => by
      have h1 := norm_root_le _ _ (sum_transfer (feed i₀ q)) hx
      rw [norm_mul]
      calc ‖x‖ * ‖z‖ ≤ Nat.card (Body A i₀) * ‖z‖ := by gcongr
        _ < Nat.card (Body A i₀) * (Nat.card (Body A i₀) : ℝ)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hN.ne'
  refine ⟨S, ?_, he⟩
  refine hS.congr_fun fun k => ?_
  rw [trace_map_pow, Set.ncard, encard_periodic_towers i₀ q (Nat.le_add_left 1 k),
    ENat.toNat_natCast]

/-- **Full shifts.** If the towers are conjugate to the full shift on `R` symbols, then `R = N`,
`tr(M^n) = N^n` for all `n ≥ 1`, and the characteristic polynomial of the transfer matrix is
`x^{|A|-1} (x - N)`. Conversely, if all rows of the transfer matrix are equal, or if the bodies
determine the tower, then the towers are conjugate to the full shift on `N` symbols. -/
theorem conjugate_fullShift_conditions [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] (i₀ : I) (q : (I → A) → A) :
    (∀ R : ℕ, Conjugate (towerShift i₀ q) (fullShift (Fin R) ℤ) →
      R = Nat.card (Body A i₀) ∧
        (∀ n : ℕ, 1 ≤ n → (transfer (feed i₀ q) ^ n).trace = Nat.card (Body A i₀) ^ n) ∧
        ((transfer (feed i₀ q)).map (Nat.cast : ℕ → ℤ)).charpoly =
          Polynomial.X ^ (Fintype.card A - 1) *
            (Polynomial.X - Polynomial.C (Nat.card (Body A i₀) : ℤ))) ∧
    ((∀ a a' c, transfer (feed i₀ q) a c = transfer (feed i₀ q) a' c) ∨
        InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} →
      Conjugate (towerShift i₀ q) (fullShift (Fin (Nat.card (Body A i₀))) ℤ)) := by
  refine ⟨fun R h => ?_, fun h => ?_⟩
  · set M := transfer (feed i₀ q) with hMdef
    have htr : ∀ n, 1 ≤ n → (M ^ n).trace = R ^ n := by
      intro n hn
      have h1 := encard_periodic_of_conjugate h n
      rw [encard_periodic_fullShift hn, Nat.card_fin] at h1
      have h2 := encard_periodic_towers i₀ q hn
      exact_mod_cast h2.symm.trans h1
    have hchar : (M.map (Nat.cast : ℕ → ℂ)).charpoly =
        Polynomial.X ^ (Fintype.card A - 1) * (Polynomial.X - Polynomial.C (R : ℂ)) := by
      refine charpoly_of_trace_pow _ _ fun m hm => ?_
      rw [trace_map_pow, htr m hm]
      simp
    have hN : (Nat.card (Body A i₀) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    have hroot : (M.map (Nat.cast : ℕ → ℂ)).charpoly.eval (Nat.card (Body A i₀) : ℂ) = 0 := by
      rw [Matrix.eval_charpoly]
      apply Matrix.exists_mulVec_eq_zero_iff.1
      refine ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 (Classical.arbitrary A)), ?_⟩
      funext a
      have h1 : ∑ a', (M a a' : ℂ) = (Nat.card (Body A i₀) : ℂ) := by
        exact_mod_cast sum_transfer (feed i₀ q) a
      have h2 : (M.map (Nat.cast : ℕ → ℂ)).mulVec (fun _ => 1) a = ∑ a', (M a a' : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, h2, h1, Matrix.scalar_apply, Matrix.mulVec_diagonal]
      simp
    have hR : R = Nat.card (Body A i₀) := by
      rw [hchar] at hroot
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff', hN, false_and, false_or] at hroot
      exact_mod_cast (sub_eq_zero.1 hroot).symm
    refine ⟨hR, fun n hn => hR ▸ htr n hn, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [← Matrix.charpoly_map, Matrix.map_map]
    have : ((Int.castRingHom ℂ : ℤ → ℂ) ∘ (Nat.cast : ℕ → ℤ)) = (Nat.cast : ℕ → ℂ) := by
      funext x; simp
    rw [this, hchar, hR]
    simp
  · rcases h with h | h
    · obtain ⟨e, -, -, he⟩ := tower_coordinates i₀ q
      exact conjugate_trans ⟨e, he⟩ (conjugate_fullShift_of_rows _ h)
    · obtain ⟨e, -, he⟩ := exists_homeomorph_of_injOn_body h
      exact conjugate_trans ⟨e, he⟩ conjugate_fullShift_fin

end D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
