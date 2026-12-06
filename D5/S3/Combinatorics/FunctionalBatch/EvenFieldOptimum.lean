/- GID: D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For even field order at least four and dimension at least three, doubling the projective points attains the least full-rank length for one more request than points. -/

module

public import D5.S3.Combinatorics.FunctionalBatch.ProjectiveOrbit
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Basic

/-! Optimal functional batch length at one more than the projective point count. -/

namespace D5.S3.Combinatorics.FunctionalBatch.EvenFieldOptimum

open D5.S3.Combinatorics.FunctionalBatch.Coefficient
open D5.S3.Combinatorics.FunctionalBatch.ProjectiveOrbit

section

open scoped BigOperators Classical

noncomputable section

variable {T P : Type*} [Fintype T]

private def directionCounts (d : T → P) : P →₀ ℕ :=
  ∑ i : T, Finsupp.single (d i) 1

private theorem directionCounts_apply (d : T → P) (p : P) :
    directionCounts d p = (Finset.univ.filter fun i => d i = p).card := by
  classical
  simp only [directionCounts, Finsupp.finsetSum_apply, Finsupp.single_apply]
  exact Finset.sum_boole (fun i => d i = p) Finset.univ

private theorem directionCounts_total [Fintype P] (d : T → P) :
    (directionCounts d).sum (fun _ k => k) = Fintype.card T := by
  classical
  rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl)]
  simp only [directionCounts, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  have hone (i : T) : (∑ p : P, (Finsupp.single (d i) 1 : P →₀ ℕ) p) = 1 :=
    Finsupp.univ_sum_single_apply (d i) 1
  simp [hone]

private theorem equiv_of_directionCounts_eq {I : Type*} [Fintype I] {r : T → P} {d : I → P}
    (h : directionCounts r = directionCounts d) :
    ∃ e : T ≃ I, ∀ i, d (e i) = r i := by
  classical
  have hc (p : P) : Fintype.card {i // r i = p} = Fintype.card {j // d j = p} := by
    rw [Fintype.card_subtype (fun i => r i = p), Fintype.card_subtype (fun j => d j = p),
      ← directionCounts_apply r p, ← directionCounts_apply d p, h]
  let fibers (p : P) : {i // r i = p} ≃ {j // d j = p} := Fintype.equivOfCardEq (hc p)
  exact ⟨Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

variable {I : Type*} [Fintype I] [DecidableEq I] [Fintype P]

/-- The second matrix argument is the slot index in the determinant expansion. -/
private theorem coeff_det_ne_zero_witness
    (B : Matrix I I (MvPolynomial P ℤ)) (m : I → I → P → ℕ)
    (hB : ∀ i j, B i j = ∑ p : P, MvPolynomial.C (m i j p : ℤ) * MvPolynomial.X p)
    (c : P →₀ ℕ) (hc : B.det.coeff c ≠ 0) :
    ∃ (σ : Equiv.Perm I) (d : I → P), directionCounts d = c ∧
      ∀ j, 0 < m (σ j) j (d j) := by
  classical
  have hproduct (σ : Equiv.Perm I) (d : I → P) :
      (∏ j : I, MvPolynomial.C (m (σ j) j (d j) : ℤ) * MvPolynomial.X (d j)) =
        MvPolynomial.monomial (directionCounts d) (∏ j : I, (m (σ j) j (d j) : ℤ)) := by
    simpa only [directionCounts, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] using
      (MvPolynomial.monomial_sum_prod Finset.univ
        (fun j : I => Finsupp.single (d j) 1)
        (fun j : I => (m (σ j) j (d j) : ℤ))).symm
  have hsign (σ : Equiv.Perm I) :
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial P ℤ) =
        MvPolynomial.C (Equiv.Perm.sign σ : ℤ) :=
    (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial P ℤ) (Equiv.Perm.sign σ : ℤ)).symm
  rw [Matrix.det_apply', MvPolynomial.coeff_sum] at hc
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hexpand : (∏ j : I, B (σ j) j) =
      ∑ d : I → P, ∏ j : I, MvPolynomial.C (m (σ j) j (d j) : ℤ) *
        MvPolynomial.X (d j) := by
    simp only [hB]
    exact Fintype.prod_sum
      (fun j : I => fun p : P => MvPolynomial.C (m (σ j) j p : ℤ) * MvPolynomial.X p)
  rw [hexpand, Finset.mul_sum, MvPolynomial.coeff_sum] at hσ
  obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  rw [hproduct, hsign, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial] at hd
  have hcounts : directionCounts d = c := by
    by_contra hne
    exact hd (ite_eq_right hne)
  rw [ite_eq_left hcounts] at hd
  have hnonzero : (∏ j : I, (m (σ j) j (d j) : ℤ)) ≠ 0 := by
    intro hz
    exact hd (by rw [hz, mul_zero])
  refine ⟨σ, d, hcounts, fun j => ?_⟩
  have hj := Finset.prod_ne_zero_iff.mp hnonzero j (Finset.mem_univ j)
  by_contra! h
  have hz : m (σ j) j (d j) = 0 := by omega
  exact hj (by simp [hz])

end

end

section

open scoped BigOperators Classical

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

local notation "P" => Projectivization K V
local notation "I" => Option P
local notation "Physical" => Fin 2 × P

@[expose] public def recoverySpan (K : Type*) {V C : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : C → V) (S : Finset C) : Submodule K V :=
  Submodule.span K (g '' (↑S : Set C))

@[expose] public def Recovers (K : Type*) {V C T : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : C → V) (r : T → V) (S : T → Finset C) : Prop :=
  (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    ∀ i, r i ∈ recoverySpan K g (S i)

@[expose] public def Serves (K : Type*) {V C : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : C → V) (t : ℕ) : Prop :=
  ∀ r : Fin t → V, (∀ i, r i ≠ 0) → ∃ S : Fin t → Finset C, Recovers K g r S

@[expose] public def doubledColumns (u : P → V) : Physical → V := fun i => u i.2

private theorem mem_of_same_orbit {v w : V} {W : Submodule K V}
    (h : projectiveOrbit (K := K) v = projectiveOrbit (K := K) w)
    (hwW : w ∈ W) : v ∈ W := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [projectiveOrbit, hv, hw] at h
  have he : Projectivization.mk K v hv = Projectivization.mk K w hw := by
    simpa [projectiveOrbit, hv, hw] using h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K v w hv hw).mp he
  rw [← ha]
  exact W.smul_mem a hwW

private theorem same_orbit_of_nonzero_mem_span_singleton {v w : V} (hv : v ≠ 0)
    (h : v ∈ Submodule.span K ({w} : Set V)) :
    projectiveOrbit (K := K) v = projectiveOrbit (K := K) w := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have hw : w ≠ 0 := by
    intro hz
    exact hv (by simpa [hz] using ha.symm)
  have he := (Projectivization.mk_eq_mk_iff' K v w hv hw).mpr ⟨a, ha⟩
  simp [projectiveOrbit, hv, hw, he]

private theorem card_pos_of_mem_recoverySpan {C : Type*} {g : C → V}
    {S : Finset C} {v : V} (hv : v ≠ 0) (h : v ∈ recoverySpan K g S) :
    0 < S.card := by
  by_contra! hn
  have hz : S.card = 0 := by omega
  exact hv (by simpa [recoverySpan, Finset.card_eq_zero.mp hz] using h)

private theorem doubledColumns_spans (u : P → V)
    (hu : ∀ p, projectiveOrbit (K := K) (u p) = some p) :
    Submodule.span K (Set.range (doubledColumns u)) = ⊤ := by
  apply top_unique
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  let p := Projectivization.mk K v hv
  have hvdir : projectiveOrbit (K := K) v = some p := by simp [projectiveOrbit, hv, p]
  apply mem_of_same_orbit (hvdir.trans (hu p).symm)
  exact Submodule.subset_span ⟨(0, p), rfl⟩

private def endpoint (copy : Fin 2) (i : I) : Finset Physical :=
  match i with
  | none => ∅
  | some p => {(copy, p)}

private theorem mem_endpoint {copy : Fin 2} {i : I} {a : Physical} :
    a ∈ endpoint copy i ↔ a.1 = copy ∧ i = some a.2 := by
  rcases a with ⟨b, p⟩
  cases i with
  | none => simp [endpoint]
  | some q =>
    change (b, p) ∈ ({(copy, q)} : Finset Physical) ↔ b = copy ∧ some q = some p
    simp only [Finset.mem_singleton, Prod.mk.injEq, Option.some.injEq]
    exact and_congr_right fun _ => eq_comm

private def edge (σ : Equiv.Perm I) (j : I) : Finset Physical :=
  endpoint 0 (σ j) ∪ endpoint 1 j

private theorem edge_disjoint (σ : Equiv.Perm I) (i j : I) (hne : i ≠ j) :
    Disjoint (edge σ i) (edge σ j) := by
  apply Finset.disjoint_left.mpr
  intro a hi hj
  simp only [edge, Finset.mem_union, mem_endpoint] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hne (σ.injective (hi.2.trans hj.2.symm))
  · exact (by decide : (0 : Fin 2) ≠ 1) (hi.1.symm.trans hj.1)
  · exact (by decide : (1 : Fin 2) ≠ 0) (hi.1.symm.trans hj.1)
  · exact hne (hi.2.trans hj.2.symm)

private theorem edge_card_le (σ : Equiv.Perm I) (j : I) : (edge σ j).card ≤ 2 := by
  have h (copy : Fin 2) (i : I) : (endpoint copy i).card ≤ 1 := by
    cases i <;> simp [endpoint]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h 0 (σ j)) (h 1 j))

private theorem mem_span_of_endpoint (u : P → V)
    (hu : ∀ p, projectiveOrbit (K := K) (u p) = some p) {v : V}
    {i : I} {copy : Fin 2} {S : Finset Physical}
    (hlabel : projectiveOrbit (K := K) v = i) (hS : endpoint copy i ⊆ S) :
    v ∈ recoverySpan K (doubledColumns u) S := by
  apply mem_of_same_orbit (hlabel.trans (projectiveOrbit_rep i).symm)
  cases i with
  | none => exact (recoverySpan K (doubledColumns u) S).zero_mem
  | some p =>
    apply mem_of_same_orbit ((projectiveOrbit_rep (some p)).trans (hu p).symm)
    exact Submodule.subset_span ⟨(copy, p), hS (by simp [endpoint]), rfl⟩

private theorem rep_mem_edge_span (u : P → V)
    (hu : ∀ p, projectiveOrbit (K := K) (u p) = some p)
    (σ : Equiv.Perm I) (j : I) (p : P) (a : Kˣ)
    (ha : projectiveOrbit (K := K) (projectiveOrbitRep (σ j) + (a : K) • p.rep) = j) :
    p.rep ∈ recoverySpan K (doubledColumns u) (edge σ j) := by
  let W := recoverySpan K (doubledColumns u) (edge σ j)
  have hrow : projectiveOrbitRep (σ j) ∈ W :=
    mem_span_of_endpoint u hu (projectiveOrbit_rep (σ j)) Finset.subset_union_left
  have hadd : projectiveOrbitRep (σ j) + (a : K) • p.rep ∈ W :=
    mem_span_of_endpoint u hu ha Finset.subset_union_right
  have hw : (a : K) • p.rep ∈ W := by
    simpa only [add_comm (projectiveOrbitRep (σ j)) ((a : K) • p.rep), add_sub_cancel_right]
      using W.sub_mem hadd hrow
  have hlabel := same_orbit_of_nonzero_mem_span_singleton
    (K := K) (v := (a : K) • p.rep) (w := p.rep) (smul_ne_zero a.ne_zero p.rep_nonzero)
    (Submodule.mem_span_singleton.mpr ⟨(a : K), rfl⟩)
  exact mem_of_same_orbit hlabel.symm hw

section UpperBound

private theorem doubledColumns_recovers_of_coeff [Finite K] [Fintype (Projectivization K V)]
    {T : Type*} [Fintype T]
    (u : P → V) (hu : ∀ p, projectiveOrbit (K := K) (u p) = some p)
    (r : T → V) (hr : ∀ i, r i ≠ 0)
    (hc : (projectiveOrbitMatrix (K := K) (V := V)).det.coeff
      (directionCounts (fun i => Projectivization.mk K (r i) (hr i))) ≠ 0) :
    ∃ S : T → Finset Physical,
      (∀ i, 0 < (S i).card ∧ (S i).card ≤ 2) ∧ Recovers K (doubledColumns u) r S := by
  classical
  let requestDirection (i : T) : P := Projectivization.mk K (r i) (hr i)
  obtain ⟨σ, d, hd, hpositive⟩ := coeff_det_ne_zero_witness
    (projectiveOrbitMatrix (K := K) (V := V)) projectiveOrbitMultiplicity
    (by intro i j; simp only [projectiveOrbitMatrix, Matrix.of_apply])
    (directionCounts requestDirection) hc
  obtain ⟨e, he⟩ := equiv_of_directionCounts_eq hd.symm
  let S (i : T) := edge σ (e i)
  have hspan (i : T) : r i ∈ recoverySpan K (doubledColumns u) (S i) := by
    obtain ⟨a, ha⟩ :=
      (projectiveOrbitMultiplicity_pos_iff (σ (e i)) (e i) (d (e i))).mp (hpositive (e i))
    have hp := rep_mem_edge_span u hu σ (e i) (d (e i)) a ha
    have hdir : projectiveOrbit (K := K) (r i) = some (d (e i)) := by
      rw [he i]
      simp [projectiveOrbit, requestDirection, hr i]
    exact mem_of_same_orbit (hdir.trans (projectiveOrbit_rep (some (d (e i)))).symm) hp
  exact ⟨S, fun i => ⟨card_pos_of_mem_recoverySpan (hr i) (hspan i), edge_card_le σ (e i)⟩,
    fun i j hij => edge_disjoint σ (e i) (e j) (fun h => hij (e.injective h)), hspan⟩

end UpperBound

section LowerBound

variable {C : Type*} [Fintype C]

private def directionCapacity (g : C → V) (p : P) : ℕ :=
  (Finset.univ.filter fun j => projectiveOrbit (K := K) (g j) = some p).card

private theorem repeated_request_bound (g : C → V) {t : ℕ} (hserves : Serves K g t) (p : P) :
    2 * t ≤ Fintype.card C + directionCapacity (K := K) g p := by
  classical
  obtain ⟨S, hdisj, hspan⟩ := hserves (fun _ => p.rep) (fun _ => p.rep_nonzero)
  let A : Finset (Fin t) := Finset.univ.filter fun i => (S i).card = 1
  have hs (s : Finset (Fin t)) : (↑s : Set (Fin t)).PairwiseDisjoint S :=
    fun _ _ _ _ hne => hdisj _ _ hne
  have hused : (∑ i : Fin t, (S i).card) ≤ Fintype.card C := by
    rw [← Finset.card_biUnion (hs Finset.univ)]
    exact Finset.card_le_univ _
  have hsingletons : A.card ≤ directionCapacity (K := K) g p := by
    have hcard : (A.biUnion S).card = A.card := by
      calc
        (A.biUnion S).card = ∑ i ∈ A, (S i).card := Finset.card_biUnion (hs A)
        _ = ∑ _i ∈ A, 1 := Finset.sum_congr rfl fun _i hi => (Finset.mem_filter.mp hi).2
        _ = A.card := (Finset.card_eq_sum_ones A).symm
    rw [← hcard]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2
    have hjk : j = k := Finset.mem_singleton.mp (hk ▸ hij)
    have hv : p.rep ∈ Submodule.span K ({g k} : Set V) := by
      simpa [hk, recoverySpan, Set.image_singleton] using hspan i
    have hlabel := same_orbit_of_nonzero_mem_span_singleton p.rep_nonzero hv
    subst j
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlabel.symm.trans (projectiveOrbit_rep (some p))⟩
  have hp : (∑ _i : Fin t, (2 : ℕ)) ≤
      (∑ i : Fin t, (S i).card) + ∑ i : Fin t, if (S i).card = 1 then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hn := card_pos_of_mem_recoverySpan p.rep_nonzero (hspan i)
    split <;> omega
  have htwo : (∑ _i : Fin t, (2 : ℕ)) = 2 * t := by simp [Nat.mul_comm]
  have hone : (∑ i : Fin t, if (S i).card = 1 then 1 else 0) = A.card :=
    Finset.sum_boole (fun i => (S i).card = 1) Finset.univ
  rw [htwo, hone] at hp
  exact hp.trans (Nat.add_le_add hused hsingletons)

private theorem sum_directionCapacity [Fintype P] (g : C → V) :
    (∑ p : P, directionCapacity (K := K) g p) =
      ((Finset.univ : Finset C).filter fun j => g j ≠ 0).card := by
  classical
  let e : P ↪ I := ⟨some, fun _ _ h => Option.some.inj h⟩
  let directions := (Finset.univ : Finset P).map e
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset C) directions
    (fun j => projectiveOrbit (K := K) (g j))
  rw [show (∑ p : P, directionCapacity (K := K) g p) =
      ∑ o ∈ directions, ((Finset.univ : Finset C).filter
        (fun j => projectiveOrbit (K := K) (g j) = o)).card by
      simp only [directions, Finset.sum_map, directionCapacity]
      rfl]
  rw [h]
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hz : g j = 0
  · simp [projectiveOrbit, hz, directions, Finset.mem_map, e]
  · constructor
    · intro _
      exact hz
    · intro _
      rw [projectiveOrbit, dite_eq_right hz]
      exact Finset.mem_map_of_mem e (Finset.mem_univ (Projectivization.mk K (g j) hz))

private theorem length_mul_bound [Fintype P] (g : C → V) {t : ℕ} (hserves : Serves K g t) :
    Fintype.card P * (2 * t) ≤ (Fintype.card P + 1) * Fintype.card C := by
  calc
    Fintype.card P * (2 * t) = ∑ _p : P, (2 * t) := by simp
    _ ≤ ∑ p : P, (Fintype.card C + directionCapacity (K := K) g p) :=
      Finset.sum_le_sum fun p _ => repeated_request_bound g hserves p
    _ = Fintype.card P * Fintype.card C + ∑ p : P, directionCapacity (K := K) g p := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ (Fintype.card P + 1) * Fintype.card C := by
      rw [Nat.add_mul, one_mul, sum_directionCapacity (K := K) g]
      exact Nat.add_le_add_left (Finset.card_le_univ _) _

public theorem length_lower_bound [Fintype P] (g : C → V)
    (hserves : Serves K g (Fintype.card P + 1)) :
    2 * Fintype.card P ≤ Fintype.card C := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (Fintype.card P))
  calc
    (2 * Fintype.card P) * (Fintype.card P + 1) =
        Fintype.card P * (2 * (Fintype.card P + 1)) := by ac_rfl
    _ ≤ (Fintype.card P + 1) * Fintype.card C := length_mul_bound g hserves
    _ = Fintype.card C * (Fintype.card P + 1) := Nat.mul_comm _ _

end LowerBound

end

end

section

open scoped Classical
open Module

noncomputable section

@[expose] public def admissibleLength (K : Type*) [Field K] (s t n : ℕ) : Prop :=
  ∃ G : Matrix (Fin s) (Fin n) K, G.rank = s ∧ Serves K G.col t

section FiniteField

variable {K : Type*} [Field K] [Finite K] {ℓ s : ℕ}

local notation "V" => (Fin s → K)
local notation "P" => Projectivization K V
local notation "H" => Projectivization K (Dual K V)
local notation "Physical" => (Fin 2 × P)
local notation "N" => projectiveCount (2 ^ ℓ) s

/-- Any choice of a representative for each point supplies a single fixed column family. -/
public theorem doubled_projective_upper (hℓ : 2 ≤ ℓ) (hs : 1 ≤ s) (hq : Nat.card K = 2 ^ ℓ)
    (u : P → V) (hu : ∀ p, projectiveOrbit (K := K) (u p) = some p) :
    Nat.card Physical = 2 * N ∧ Submodule.span K (Set.range (doubledColumns u)) = ⊤ ∧
    ∀ r : Fin (N + 1) → V, (∀ i, r i ≠ 0) →
      ∃ S : Fin (N + 1) → Finset Physical,
        (∀ i, 0 < (S i).card ∧ (S i).card ≤ 2) ∧ Recovers K (doubledColumns u) r S := by
  classical
  let _ : Finite (Dual K V) := Module.finite_of_finite K
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype H := Fintype.ofFinite H
  have hdim : finrank K V = s := Module.finrank_fin_fun K
  have hP : Fintype.card P = N := by
    rw [← Nat.card_eq_fintype_card, natCard_projectivization, hdim, hq]
  have hsize : Nat.card Physical = 2 * N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, hP]
  refine ⟨hsize, doubledColumns_spans u hu, ?_⟩
  intro r hr
  let d (i : Fin (N + 1)) : P := Projectivization.mk K (r i) (hr i)
  have hdegree : (directionCounts d).sum (fun _ k => k) =
      projectiveCount (Nat.card K) (finrank K V) + 1 := by
    rw [directionCounts_total, Fintype.card_fin, hdim, hq]
  have hs' : 1 ≤ finrank K V := hdim.symm ▸ hs
  exact doubledColumns_recovers_of_coeff u hu r hr
    (projectiveOrbitMatrix_det_coeff_ne_zero (K := K) («V» := V)
      hℓ hq hs' (directionCounts d) hdegree)

private theorem projectiveBatch_isLeast (hℓ : 2 ≤ ℓ) (hs : 3 ≤ s) (hq : Nat.card K = 2 ^ ℓ) :
    IsLeast {n : ℕ | admissibleLength K s (N + 1) n} (2 * N) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hP : Fintype.card P = N := by
    rw [← Nat.card_eq_fintype_card, natCard_projectivization, Module.finrank_fin_fun, hq]
  refine ⟨?_, ?_⟩
  · let u : P → V := fun p => p.rep
    have hu (p : P) : projectiveOrbit (K := K) (u p) = some p :=
      projectiveOrbit_rep (some p)
    obtain ⟨hnum, hspans, hrequests⟩ := doubled_projective_upper hℓ (by omega) hq u hu
    let e : Physical ≃ Fin (2 * N) :=
      Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := Physical)).symm.trans hnum)
    let G : Matrix (Fin s) (Fin (2 * N)) K :=
      Matrix.of fun i j => doubledColumns u (e.symm j) i
    have hrange : Set.range G.col = Set.range (doubledColumns u) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, rfl⟩
      · rintro ⟨p, rfl⟩
        refine ⟨e p, ?_⟩
        change doubledColumns u (e.symm (e p)) = doubledColumns u p
        rw [e.symm_apply_apply]
    have hrank : G.rank = s := by
      rw [Matrix.rank_eq_finrank_span_cols, hrange, hspans, finrank_top,
        Module.finrank_fin_fun]
    refine ⟨G, hrank, ?_⟩
    intro r hr
    obtain ⟨S, _, hdisj, hrec⟩ := hrequests r hr
    refine ⟨fun i => (S i).map e.toEmbedding, ?_, ?_⟩
    · intro i j hij
      exact (Finset.disjoint_map e.toEmbedding).mpr (hdisj i j hij)
    · intro i
      have himage : G.col '' (↑((S i).map e.toEmbedding) : Set (Fin (2 * N))) =
          doubledColumns u '' (↑(S i) : Set Physical) := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨e.symm j, Finset.mem_map_equiv.mp hj, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          refine ⟨e p, Finset.mem_map_of_mem e.toEmbedding hp, ?_⟩
          change doubledColumns u (e.symm (e p)) = doubledColumns u p
          rw [e.symm_apply_apply]
      simpa only [recoverySpan, himage] using hrec i
  · rintro n ⟨G, _hrank, hserves⟩
    have hlower := length_lower_bound (K := K) G.col
      (show Serves K G.col (Fintype.card P + 1) by simpa only [hP] using hserves)
    simpa only [hP, Fintype.card_fin] using hlower

public theorem projectiveBatch_isLeast_quotient (hℓ : 2 ≤ ℓ) (hs : 3 ≤ s)
    (hq : Nat.card K = 2 ^ ℓ) :
    let N' := ((2 ^ ℓ) ^ s - 1) / (2 ^ ℓ - 1)
    IsLeast {n : ℕ | admissibleLength K s (N' + 1) n} (2 * N') := by
  have hcount := projectiveCount_eq_quotient (K := K) s
  rw [hq] at hcount
  simpa only [hcount] using projectiveBatch_isLeast (K := K) hℓ hs hq

end FiniteField

end

end

end D5.S3.Combinatorics.FunctionalBatch.EvenFieldOptimum
