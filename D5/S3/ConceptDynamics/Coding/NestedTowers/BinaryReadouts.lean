/- GID: D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Binary towers: fibre sizes, periodic counts N^n + s^n, full-shift criterion s = 0. -/

import D5.S0.Observation.MatrixTracePowerSum
import D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
import D5.S1.Dynamics.Symbolic.SkewProductGenericity

/-!
# Towers over two letters

For the alphabet `Bool` each map `g_b` of a body is the identity, the negation or a constant.

* `fibre_sizes_bool`: every fibre of the body map has one or two towers, two exactly when the maps
  `g_{b_k}` are bijective below some layer. The bodies determine the tower iff the readout ignores
  the coordinate `i₀`; every fibre has two towers iff `q(u) = u(i₀) + h(u|_{I'}) mod 2`; otherwise
  one tower occurs on a dense `G_δ` and two towers on a dense set.
* `periodic_towers_bool`: with `s` the number of bodies acting as the identity minus the number
  acting as the negation, there are `N^n + s^n` towers of period `n`, the zeta function is
  `1 / ((1 - Nz)(1 - sz))`, and the towers are conjugate to some full shift iff `s = 0`, then to the
  full shift on `N` symbols.
* `parity_two_to_one`: the parity readout has two towers over every body sequence; `s = 0` exactly
  for at least two indices, and then its towers are conjugate to the full shift on `N` symbols.
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts

open Set SymbolicDynamics SymbolicDynamics.FullShift
open D5.S1.Dynamics.Symbolic.SkewProductOrbits D5.S1.Dynamics.Symbolic.SkewProductGenericity
open D5.S1.Dynamics.Symbolic.SubshiftConjugacy
open D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift

-- The trace identities cited in `EdgeShift` come with a library that makes classical decidability a
-- global instance. This module uses the computing instances.
attribute [local instance 1] Classical.decEq Classical.propDecidable

variable {I : Type*}

/-- A map of two letters is bijective iff its two values differ. -/
private theorem bijective_iff_ne (f : Bool → Bool) : Function.Bijective f ↔ f true ≠ f false := by
  revert f; decide

private theorem ncard_orbits_bool {B : Type*} (g : B → Bool → Bool) (b : ℤ → B) :
    ((orbits g b).ncard = 1 ∨ (orbits g b).ncard = 2) ∧
      ((orbits g b).ncard = 2 ↔ ∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (g (b k))) := by
  obtain ⟨-, -, -, hr, hle, hge, -, hA⟩ := ncard_orbits g b
  have h1 := hr.2 inferInstance
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hge hA
  exact ⟨by omega, hA⟩

private theorem ncard_bodyFibre_bool [DecidableEq I] (i₀ : I) (q : (I → Bool) → Bool)
    (b : ℤ → Body Bool i₀) :
    ((bodyFibre i₀ q b).ncard = 1 ∨ (bodyFibre i₀ q b).ncard = 2) ∧
      ((bodyFibre i₀ q b).ncard = 2 ↔
        ∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (feed i₀ q (b k))) := by
  rw [((invOn_assemble i₀ q).2.2 b).2]
  exact ncard_orbits_bool _ b

variable [DecidableEq I]

private theorem feed_of_word {i₀ : I} {q : (I → Bool) → Bool} (hq : Function.Surjective q)
    (u : I → Bool) : ∃ b : Body Bool i₀, ∀ a, feed i₀ q b a = q (Function.update u i₀ a) := by
  choose f hf using hq
  refine ⟨fun j => f (u j), fun a => ?_⟩
  rw [feed]
  congr 1
  funext j
  by_cases hj : j = i₀
  · subst hj; simp
  · simp [hj, hf]

omit [DecidableEq I] in
private theorem surjective_of_ne {q : (I → Bool) → Bool} {u u' : I → Bool} (h : q u ≠ q u') :
    Function.Surjective q := by
  intro c
  cases hu : q u <;> cases hu' : q u' <;> cases c <;>
    first | exact ⟨u, hu⟩ | exact ⟨u', hu'⟩ | exact absurd (hu.trans hu'.symm) h

omit [DecidableEq I] in
private theorem injOn_body_bool_iff (i₀ : I) (q : (I → Bool) → Bool) :
    InjOn (fun (w : ℤ → I → I → Bool) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ u u' : I → Bool, (∀ j, j ≠ i₀ → u j = u' j) → q u = q u' := by
  classical
  rw [(injOn_body_iff i₀ q (n := 1) (by simp)).1]
  constructor
  · intro h u u' huu
    by_contra hne
    obtain ⟨b, hb⟩ := feed_of_word (i₀ := i₀) (surjective_of_ne hne) u
    have h1 := h [b] rfl (u i₀) (u' i₀)
    simp only [wordMap, List.foldl_cons, List.foldl_nil, hb, Function.update_eq_self] at h1
    apply hne
    rw [h1]
    congr 1
    funext j
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj, huu j hj]
  · intro h u hu a a'
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hu
    simp only [wordMap, List.foldl_cons, List.foldl_nil, feed]
    exact h _ _ fun j hj => by simp [hj]

private theorem forall_two_iff_bijective (i₀ : I) (q : (I → Bool) → Bool) :
    (∀ b, (bodyFibre i₀ q b).ncard = 2) ↔ ∀ c, Function.Bijective (feed i₀ q c) := by
  constructor
  · intro h c
    obtain ⟨k₀, h2⟩ := ((ncard_bodyFibre_bool i₀ q fun _ => c).2).1 (h _)
    exact h2 (k₀ - 1) (by omega)
  · intro h b
    exact ((ncard_bodyFibre_bool i₀ q b).2).2 ⟨0, fun k _ => h _⟩

omit [DecidableEq I] in
private theorem forall_ncard_bodyFibre_eq_two_iff (i₀ : I) (q : (I → Bool) → Bool) :
    (∀ b, (bodyFibre i₀ q b).ncard = 2) ↔
      ∃ h : ({j : I // j ≠ i₀} → Bool) → Bool, ∀ u, q u = xor (u i₀) (h fun j => u j) := by
  classical
  rw [forall_two_iff_bijective]
  constructor
  · intro h
    have hq : Function.Surjective q := by
      intro c
      obtain ⟨a, ha⟩ := (h fun _ _ => false).2 c
      exact ⟨_, ha⟩
    refine ⟨fun c => q fun j => if hj : j = i₀ then false else c ⟨j, hj⟩, fun u => ?_⟩
    obtain ⟨b, hb⟩ := feed_of_word (i₀ := i₀) hq u
    have h1 := (bijective_iff_ne _).1 (h b)
    have h2 : (fun j => if hj : j = i₀ then false else u j) = Function.update u i₀ false := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
    simp only [dite_eq_ite] at h2 ⊢
    rw [h2, ← hb]
    have h3 : q u = feed i₀ q b (u i₀) := by rw [hb, Function.update_eq_self]
    rw [h3]
    cases u i₀
    · simp
    · revert h1; cases feed i₀ q b true <;> cases feed i₀ q b false <;> simp
  · rintro ⟨h, hh⟩ c
    have key : ∀ a, feed i₀ q c a = xor a (h fun j => q (c j)) := by
      intro a
      have h1 : (fun j : {j : I // j ≠ i₀} => if hj : (j : I) = i₀ then a else q (c ⟨j, hj⟩)) =
          fun j => q (c j) := by
        funext j; simp [j.2]
      rw [feed, hh, h1]
      simp
    rw [bijective_iff_ne, key, key]
    cases h fun j => q (c j) <;> simp

private theorem dense_fibre_sizes_bool [Finite I] {i₀ : I} {q : (I → Bool) → Bool}
    (h₁ : ¬ ∀ u u' : I → Bool, (∀ j, j ≠ i₀ → u j = u' j) → q u = q u')
    (h₂ : ¬ ∃ h : ({j : I // j ≠ i₀} → Bool) → Bool, ∀ u, q u = xor (u i₀) (h fun j => u j)) :
    IsGδ {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 1} ∧
      Dense {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 1} ∧
      Dense {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 2} := by
  rw [← forall_ncard_bodyFibre_eq_two_iff, forall_two_iff_bijective] at h₂
  rw [← injOn_body_bool_iff, (injOn_body_iff i₀ q (n := 1) (by simp)).1] at h₁
  push Not at h₁ h₂
  obtain ⟨c, hc⟩ := h₂
  have hr : minRank (feed i₀ q) = 1 := by
    refine le_antisymm ?_ ((ncard_orbits (feed i₀ q) fun _ => c).2.2.2.1.2 inferInstance)
    refine (Nat.sInf_le (mem_range_self [c])).trans ?_
    rw [bijective_iff_ne, not_not] at hc
    rw [ncard_le_one_iff]
    rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩
    cases a <;> cases a' <;> simp [wordMap, hc]
  have hset : ∀ r, {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = r} =
      {b | (orbits (feed i₀ q) b).ncard = r} := fun r => by
    ext b
    simp only [mem_ofPred_eq, ((invOn_assemble i₀ q).2.2 b).2]
  obtain ⟨u, hu, a, a', hne⟩ := h₁
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 hu
  have hd : Function.Bijective (feed i₀ q d) := by
    rw [bijective_iff_ne]
    intro he
    apply hne
    cases a <;> cases a' <;> simp [wordMap, he]
  obtain ⟨hG, hD, hB⟩ := isGδ_and_dense_minimal_orbits (feed i₀ q)
  rw [hr] at hG hD
  have h2 := (hB ⟨d⟩).2 ⟨d, hd⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at h2
  rw [hset, hset]
  exact ⟨hG, hD, h2⟩

/-- **Binary fibres.** Over every body sequence `b` there are one or two towers, and two exactly
when the maps `g_{b_k}` are bijective for all `k` below some layer. The bodies determine the tower
iff the readout ignores the coordinate `i₀`. Every fibre has two towers iff
`q(u) = u(i₀) + h(u|_{I'}) mod 2` for some `h`. If neither holds, the body sequences with one tower
form a dense `G_δ` and those with two towers a dense set. -/
theorem fibre_sizes_bool [Finite I] (i₀ : I) (q : (I → Bool) → Bool) :
    (∀ b : ℤ → Body Bool i₀,
      ((bodyFibre i₀ q b).ncard = 1 ∨ (bodyFibre i₀ q b).ncard = 2) ∧
      ((bodyFibre i₀ q b).ncard = 2 ↔ ∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (feed i₀ q (b k)))) ∧
    (InjOn (fun (w : ℤ → I → I → Bool) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ u u' : I → Bool, (∀ j, j ≠ i₀ → u j = u' j) → q u = q u') ∧
    ((∀ b, (bodyFibre i₀ q b).ncard = 2) ↔
      ∃ h : ({j : I // j ≠ i₀} → Bool) → Bool, ∀ u, q u = xor (u i₀) (h fun j => u j)) ∧
    ((¬ ∀ u u' : I → Bool, (∀ j, j ≠ i₀ → u j = u' j) → q u = q u') →
      (¬ ∃ h : ({j : I // j ≠ i₀} → Bool) → Bool, ∀ u, q u = xor (u i₀) (h fun j => u j)) →
      IsGδ {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 1} ∧
        Dense {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 1} ∧
        Dense {b : ℤ → Body Bool i₀ | (bodyFibre i₀ q b).ncard = 2}) :=
  ⟨ncard_bodyFibre_bool i₀ q, injOn_body_bool_iff i₀ q, forall_ncard_bodyFibre_eq_two_iff i₀ q,
    fun h₁ h₂ => dense_fibre_sizes_bool h₁ h₂⟩

/-- `s`: the number of bodies acting on the hidden letter as the identity minus the number acting as
the negation. -/
noncomputable def signedCount (i₀ : I) (q : (I → Bool) → Bool) : ℤ :=
  (Nat.card {b : Body Bool i₀ // feed i₀ q b = id} : ℤ) -
    Nat.card {b : Body Bool i₀ // feed i₀ q b = not}

/-- The `2 × 2` matrices with row sums `N`. -/
private def rowMatrix {R : Type*} [CommRing R] (N p s : R) : Matrix Bool Bool R
  | false, false => N - p
  | false, true => p
  | true, false => N - (p + s)
  | true, true => p + s

private theorem transfer_bool [Finite I] (i₀ : I) (q : (I → Bool) → Bool) :
    ∃ p : ℤ, (transfer (feed i₀ q)).map (Nat.cast : ℕ → ℤ) =
      rowMatrix (Nat.card (Body Bool i₀) : ℤ) p (signedCount i₀ q) := by
  classical
  have := Fintype.ofFinite I
  set g := feed i₀ q
  have hsum : ∀ a, (transfer g a false : ℤ) + transfer g a true = Nat.card (Body Bool i₀) := by
    intro a
    have : ∑ a', transfer g a a' = Nat.card (Body Bool i₀) :=
      (conjugate_towerShift_edgeShift i₀ q).2 a
    rw [Fintype.sum_bool] at this
    omega
  have hs : (transfer g true true : ℤ) - transfer g false true = signedCount i₀ q := by
    have h1 : ∀ P : (Bool → Bool) → Prop, ∀ [DecidablePred P],
        (Nat.card {b : Body Bool i₀ // P (g b)} : ℤ) =
          ∑ b : Body Bool i₀, if P (g b) then (1 : ℤ) else 0 := by
      intro P _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    have h2 := h1 (fun f => f true = true)
    have h3 := h1 (fun f => f false = true)
    have h4 := h1 (fun f => f = id)
    have h5 := h1 (fun f => f = not)
    rw [signedCount, transfer, transfer, h2, h3, h4, h5, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    generalize g b = f
    revert f
    decide
  refine ⟨transfer g false true, ?_⟩
  ext a a'
  have h1 := hsum false
  have h2 := hsum true
  cases a <;> cases a' <;> simp only [Matrix.map_apply, rowMatrix] <;> linarith

private theorem trace_pow_bool {R : Type*} [CommRing R] (N p s : R) (n : ℕ) :
    (rowMatrix N p s ^ n).trace = N ^ n + s ^ n := by
  have ht (P : Matrix Bool Bool R) :
      (Matrix.reindexAlgEquiv R R finTwoEquiv.symm P).trace = P.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp _ fun i => P i i
  have hd (P : Matrix Bool Bool R) :
      (Matrix.reindexAlgEquiv R R finTwoEquiv.symm P).det =
        P false false * P true true - P false true * P true false := by
    rw [Matrix.det_fin_two]
    rfl
  have h := D5.S0.Observation.MatrixTracePowerSum.trace_pow_eq_add_pow
    (Matrix.reindexAlgEquiv R R finTwoEquiv.symm (rowMatrix N p s)) N s
    (by rw [ht]; simp [Matrix.trace, rowMatrix]; ring)
    (by rw [hd]; simp only [rowMatrix]; ring) n
  rwa [← map_pow, ht] at h

private theorem ncard_periodic_towers_bool [Finite I] (i₀ : I) (q : (I → Bool) → Bool) {n : ℕ}
    (hn : 1 ≤ n) :
    {w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ k, w (k + n) = w k}.Finite ∧
      ({w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ k, w (k + n) = w k}.ncard : ℤ) =
        (Nat.card (Body Bool i₀) : ℤ) ^ n + signedCount i₀ q ^ n := by
  have h := (zeta_towers i₀ q).1 n hn
  refine ⟨finite_of_encard_eq_coe h, ?_⟩
  rw [Set.ncard, h, ENat.toNat_natCast]
  obtain ⟨p, hp⟩ := transfer_bool i₀ q
  have h1 : ((transfer (feed i₀ q) ^ n).map (Nat.cast : ℕ → ℤ)) =
      ((transfer (feed i₀ q)).map (Nat.cast : ℕ → ℤ)) ^ n :=
    map_pow (Nat.castRingHom ℤ).mapMatrix _ n
  rw [← trace_pow_bool _ p, ← hp, ← h1]
  simp [Matrix.trace]

private theorem zeta_towers_bool [Finite I] (i₀ : I) (q : (I → Bool) → Bool) {z : ℂ}
    (hz : ‖z‖ < (Nat.card (Body Bool i₀) : ℝ)⁻¹) :
    ∃ S : ℂ, HasSum (fun k : ℕ =>
        ({w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ j, w (j + (k + 1 : ℕ)) = w j}.ncard : ℂ) *
          z ^ (k + 1) / (k + 1)) S ∧
      Complex.exp S = ((1 - Nat.card (Body Bool i₀) * z) * (1 - signedCount i₀ q * z))⁻¹ := by
  obtain ⟨S, hS, he⟩ := (zeta_towers i₀ q).2 z hz
  refine ⟨S, hS, he.trans (congrArg _ ?_)⟩
  obtain ⟨p, hp⟩ := transfer_bool i₀ q
  have h1 : ∀ a a', (transfer (feed i₀ q) a a' : ℂ) =
      ((rowMatrix (Nat.card (Body Bool i₀) : ℤ) p (signedCount i₀ q) a a' : ℤ) : ℂ) := by
    intro a a'
    rw [← hp]
    simp
  have h2 : ∀ B : Matrix Bool Bool ℂ,
      B.det = B false false * B true true - B false true * B true false := by
    intro B
    rw [← Matrix.det_submatrix_equiv_self finTwoEquiv, Matrix.det_fin_two]
    rfl
  rw [h2]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, h1, rowMatrix]
  simp
  ring

private theorem conjugate_of_signedCount [Finite I] (i₀ : I) (q : (I → Bool) → Bool)
    (hs : signedCount i₀ q = 0) :
    Conjugate (towerShift i₀ q) (fullShift (Fin (Nat.card (Body Bool i₀))) ℤ) := by
  refine (conjugate_fullShift_conditions i₀ q).2 (Or.inl ?_)
  obtain ⟨p, hp⟩ := transfer_bool i₀ q
  intro a a' c
  have h2 := congrFun (congrFun hp a) c
  have h3 := congrFun (congrFun hp a') c
  rw [hs] at h2 h3
  simp only [Matrix.map_apply] at h2 h3
  have : (transfer (feed i₀ q) a c : ℤ) = transfer (feed i₀ q) a' c := by
    rw [h2, h3]
    cases a <;> cases a' <;> cases c <;> simp [rowMatrix]
  exact_mod_cast this

/-- **Binary periodic towers.** Let `s` be the number of bodies acting on the hidden letter as the
identity minus the number acting as the negation. For every `n ≥ 1` there are finitely many towers
with `w_{k+n} = w_k` for all `k`, namely `N^n + s^n`. For `|z| < 1/N` the zeta series has
exponential `1 / ((1 - N z)(1 - s z))`. The towers are conjugate to some full shift iff `s = 0`,
and then to the full shift on `N` symbols. -/
theorem periodic_towers_bool [Finite I] (i₀ : I) (q : (I → Bool) → Bool) :
    (∀ n : ℕ, 1 ≤ n →
      {w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ k, w (k + n) = w k}.Finite ∧
      ({w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ k, w (k + n) = w k}.ncard : ℤ) =
        (Nat.card (Body Bool i₀) : ℤ) ^ n + signedCount i₀ q ^ n) ∧
    (∀ z : ℂ, ‖z‖ < (Nat.card (Body Bool i₀) : ℝ)⁻¹ →
      ∃ S : ℂ, HasSum (fun k : ℕ =>
          ({w : ℤ → I → I → Bool | IsTower i₀ q w ∧ ∀ j, w (j + (k + 1 : ℕ)) = w j}.ncard : ℂ) *
            z ^ (k + 1) / (k + 1)) S ∧
        Complex.exp S = ((1 - Nat.card (Body Bool i₀) * z) * (1 - signedCount i₀ q * z))⁻¹) ∧
    ((∃ R : ℕ, Conjugate (towerShift i₀ q) (fullShift (Fin R) ℤ)) ↔ signedCount i₀ q = 0) ∧
    (signedCount i₀ q = 0 →
      Conjugate (towerShift i₀ q) (fullShift (Fin (Nat.card (Body Bool i₀))) ℤ)) := by
  refine ⟨fun n hn => ncard_periodic_towers_bool i₀ q hn, fun z hz => zeta_towers_bool i₀ q hz,
    ⟨fun ⟨R, hR⟩ => ?_, fun hs => ⟨_, conjugate_of_signedCount i₀ q hs⟩⟩,
    conjugate_of_signedCount i₀ q⟩
  have h3 := (ncard_periodic_towers_bool i₀ q (n := 1) le_rfl).2
  have h5 := (zeta_towers i₀ q).1 1 le_rfl
  rw [((conjugate_fullShift_conditions i₀ q).1 R hR).2.1 1 le_rfl] at h5
  rw [Set.ncard, h5, ENat.toNat_natCast] at h3
  have : (Nat.card (Body Bool i₀) : ℤ) = Nat.card (Body Bool i₀) + signedCount i₀ q := by
    simpa using h3
  linarith

/-- The parity readout: the sum of the letters modulo two. -/
def parity [Fintype I] (u : I → Bool) : Bool := decide (Odd (∑ j, (u j).toNat))

private theorem parity_update [Fintype I] (u : I → Bool) (i : I) :
    parity (Function.update u i (!u i)) = !parity u := by
  have h1 : ∀ v : I → Bool, ∑ j, (v j).toNat =
      (v i).toNat + ∑ j ∈ Finset.univ.erase i, (v j).toNat :=
    fun v => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h2 : ∑ j ∈ Finset.univ.erase i, (Function.update u i (!u i) j).toNat =
      ∑ j ∈ Finset.univ.erase i, (u j).toNat :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [parity, parity, h1, h1 u, h2, Function.update_self]
  generalize ∑ j ∈ Finset.univ.erase i, (u j).toNat = m
  rw [← decide_not, decide_eq_decide, Nat.not_odd_iff_even]
  cases u i <;> simp [Nat.odd_add, Nat.even_add, parity_simps]

private theorem feed_parity_bijective [Fintype I] (i₀ : I) (c : Body Bool i₀) :
    feed i₀ parity c true = !feed i₀ parity c false := by
  rw [feed, feed, ← parity_update _ i₀]
  congr 1
  funext j
  by_cases hj : j = i₀
  · subst hj; simp
  · simp [hj]

private theorem signedCount_parity [Fintype I] (i₀ : I) :
    signedCount i₀ (parity (I := I)) = 0 ↔ 2 ≤ Fintype.card I := by
  constructor
  · intro h
    by_contra hI
    have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have : IsEmpty {i : I // i ≠ i₀} := ⟨fun i => i.2 (Subsingleton.elim _ _)⟩
    have hid : ∀ b : Body Bool i₀, feed i₀ parity b = id := fun b => funext fun a => by
      have h1 : (Finset.univ : Finset I) = {i₀} := by
        ext i; simp [Subsingleton.elim i i₀]
      rw [feed, parity, h1, Finset.sum_singleton]
      cases a <;> simp
    have h1 : Nat.card {b : Body Bool i₀ // feed i₀ parity b = id} = 1 := by
      simp [hid]
    have h2 : Nat.card {b : Body Bool i₀ // feed i₀ parity b = not} = 0 := by
      have h3 : (id : Bool → Bool) ≠ not := by decide
      simp [hid, h3]
    rw [signedCount, h1, h2] at h
    exact absurd h (by decide)
  · intro hI
    obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card I by omega) i₀
    let i : {i : I // i ≠ i₀} := ⟨i₁, hi₁⟩
    let σ : Body Bool i₀ → Body Bool i₀ := fun b =>
      Function.update b i (Function.update (b i) i₀ (!b i i₀))
    have hσ : Function.Involutive σ := by
      intro b
      funext j k
      by_cases hj : j = i
      · subst hj
        by_cases hk : k = i₀
        · subst hk; simp [σ]
        · simp [σ, hk]
      · simp [σ, hj]
    have hf : ∀ b a, feed i₀ parity (σ b) a = !feed i₀ parity b a := by
      intro b a
      rw [feed, feed, ← parity_update _ i₁]
      congr 1
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [hi₁.symm]
      · by_cases hj' : j = i₁
        · subst hj'
          simp [hi₁, σ, i, parity_update]
        · have : (⟨j, hj⟩ : {i : I // i ≠ i₀}) ≠ i := fun h => hj' (congrArg Subtype.val h)
          simp [hj, hj', σ, this]
    have h1 : Nat.card {b : Body Bool i₀ // feed i₀ parity b = id} =
        Nat.card {b : Body Bool i₀ // feed i₀ parity b = not} := by
      refine Nat.card_congr (hσ.toPerm.subtypeEquiv fun b => ?_)
      change feed i₀ parity b = id ↔ feed i₀ parity (σ b) = not
      simp only [funext_iff, hf, id, Bool.not_inj_iff]
    rw [signedCount, h1, sub_self]

/-- **Parity.** For the parity readout on any finite index set every fibre has two towers. The
number `s` vanishes exactly if there are at least two indices, and then the towers are conjugate to
the full shift on `N` symbols although the bodies do not determine them. -/
theorem parity_two_to_one [Fintype I] (i₀ : I) :
    (∀ b, (bodyFibre i₀ parity b).ncard = 2) ∧
      (signedCount i₀ (parity (I := I)) = 0 ↔ 2 ≤ Fintype.card I) ∧
      (2 ≤ Fintype.card I → Conjugate (towerShift i₀ (parity (I := I)))
        (fullShift (Fin (Nat.card (Body Bool i₀))) ℤ)) := by
  refine ⟨(forall_two_iff_bijective i₀ parity).2 fun c => ?_, signedCount_parity i₀,
    fun hI => conjugate_of_signedCount i₀ parity ((signedCount_parity i₀).2 hI)⟩
  rw [bijective_iff_ne, feed_parity_bijective]
  cases feed i₀ parity c false <;> simp

end D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
