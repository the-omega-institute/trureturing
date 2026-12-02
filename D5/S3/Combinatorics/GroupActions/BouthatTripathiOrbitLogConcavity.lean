/- GID: D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.claim; result=D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.result; claim=D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.claim
   digest: The endpoint subset orbits refute eventual global log-concavity. -/

/-
admission_basis: escape-witness
Preregistration: the original approach in issue #37170 specifies the pair-orbit
separation by relative order and transfer by complementation.
escape_witness: `two_le_orbitCount_pairs` constructs distinct native quotient classes
of {1, u} and {1, v} from the different orders of the two nonidentity elements.
`pair_orbit_order` handles both matchings of the unordered pair. The lower bound
passes through `endpoint_counts`, `permutation_endpoint_counts` and `discrete_endpoint`
into the strict inequality in `midpoint_witness`. That inequality contradicts the
midpoint inequality in `result`.
Direct frozen dependencies: none.

proof_shape (content chain after helper expansion; live consumers):
  orbitCount_complement → endpoint_counts
  orbitCount_full → endpoint_counts
  orbitCount_singleton → endpoint_counts
  pair_orbit_order → two_le_orbitCount_pairs
  two_le_orbitCount_pairs → endpoint_counts
  endpoint_counts → permutation_endpoint_counts
  permutation_endpoint_counts → discrete_endpoint
  discrete_endpoint → midpoint_witness
  midpoint_witness → result (strict inequality)
  result → designated refutation of Problem 2

proof_shape (bind-only helpers; live consumers):
  orbitRel_iff → orbitCount_complement, orbitCount_singleton, two_le_orbitCount_pairs
  finiteOrbits (instance) → two_le_orbitCount_pairs
  map_complement → orbitCount_complement
  translated_order → pair_orbit_order
  factorial_ge_six → permutation_endpoint_counts, midpoint_witness
  scale_pos → floorIndex_indexPoint
  normalization_pos → B_nonneg, midpoint_witness
  B_nonneg → result
  floorIndex_indexPoint → B_indexPoint
  B_indexPoint → midpoint_witness

The local steps in endpoint_counts, permutation_endpoint_counts and
discrete_endpoint bind or normalize facts from the content chain.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace D5.S3.Combinatorics.GroupActions.BouthatTripathiOrbitLogConcavity

open scoped Nat

set_option autoImplicit false

noncomputable section

variable {G : Type*} [Group G]

private def SizedSubsets (G : Type*) (k : ℕ) := {s : Finset G // s.card = k}

private def translation (g h : G) : G ≃ G :=
  (Equiv.mulLeft g).trans (Equiv.mulRight h)

private instance subsetAction (k : ℕ) : MulAction (G × G) (SizedSubsets G k) where
  smul p s := ⟨s.val.map (translation p.1 p.2⁻¹).toEmbedding, by simp [s.property]⟩
  one_smul s := by
    apply Subtype.ext
    change s.val.map (translation 1 1⁻¹).toEmbedding = s.val
    ext x
    simp [translation]
  mul_smul p q s := by
    apply Subtype.ext
    change s.val.map (translation (p.1 * q.1) (p.2 * q.2)⁻¹).toEmbedding =
      (s.val.map (translation q.1 q.2⁻¹).toEmbedding).map
        (translation p.1 p.2⁻¹).toEmbedding
    rw [Finset.map_map]
    congr 1
    ext x
    simp [translation, mul_assoc]

private theorem orbitRel_iff {k : ℕ} (A B : SizedSubsets G k) :
    MulAction.orbitRel (G × G) (SizedSubsets G k) B A ↔
      ∃ g h : G, A.val.map (translation g h).toEmbedding = B.val := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, h⟩, e⟩
    exact ⟨g, h⁻¹, congrArg Subtype.val e⟩
  · rintro ⟨g, h, e⟩
    refine ⟨(g, h⁻¹), Subtype.ext ?_⟩
    change A.val.map (translation g (h⁻¹)⁻¹).toEmbedding = B.val
    simpa only [inv_inv] using e

private abbrev Orbits (G : Type*) [Group G] (k : ℕ) :=
  MulAction.orbitRel.Quotient (G × G) (SizedSubsets G k)

private instance finiteOrbits [Finite G] (k : ℕ) : Finite (Orbits G k) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Finite (SizedSubsets G k) := Finite.of_injective Subtype.val Subtype.val_injective
  unfold Orbits
  infer_instance

private def orbitCount (G : Type*) [Group G] (k : ℕ) : ℕ := Nat.card (Orbits G k)

variable [Fintype G] [DecidableEq G]

omit [Group G] in
private theorem map_complement (e : G ≃ G) (s : Finset G) :
    sᶜ.map e.toEmbedding = (s.map e.toEmbedding)ᶜ := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_map_equiv]

private def complement (k : ℕ) (hk : k ≤ Fintype.card G) :
    SizedSubsets G k ≃ SizedSubsets G (Fintype.card G - k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]⟩
  invFun s := ⟨s.valᶜ, by rw [Finset.card_compl, s.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv s := Subtype.ext (compl_compl s.val)

private theorem orbitCount_complement (k : ℕ) (hk : k ≤ Fintype.card G) :
    orbitCount G k = orbitCount G (Fintype.card G - k) := by
  apply Nat.card_congr
  refine Quotient.congr (complement k hk) ?_
  intro A B
  change MulAction.orbitRel (G × G) (SizedSubsets G k) A B ↔
    MulAction.orbitRel (G × G) (SizedSubsets G (Fintype.card G - k))
      (complement k hk A) (complement k hk B)
  simp only [orbitRel_iff]
  change (∃ g h : G, B.val.map (translation g h).toEmbedding = A.val) ↔
    ∃ g h : G, B.valᶜ.map (translation g h).toEmbedding = A.valᶜ
  simp only [map_complement, compl_inj_iff]

omit [DecidableEq G] in
private theorem orbitCount_full : orbitCount G (Fintype.card G) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  let top : SizedSubsets G (Fintype.card G) := ⟨Finset.univ, Finset.card_univ⟩
  refine ⟨Quotient.mk'' top, ?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ s =>
    have h : s = top := Subtype.ext (Finset.eq_univ_of_card _ s.property)
    exact congrArg Quotient.mk'' h

omit [Fintype G] [DecidableEq G] in
private theorem orbitCount_singleton : orbitCount G 1 = 1 := by
  classical
  apply Nat.card_eq_one_iff_exists.mpr
  let unitSet : SizedSubsets G 1 := ⟨{1}, Finset.card_singleton _⟩
  refine ⟨Quotient.mk'' unitSet, ?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ s =>
    apply Quotient.sound
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.property
    apply (orbitRel_iff unitSet s).mpr
    exact ⟨a, 1, by simp [unitSet, translation, ha]⟩

omit [Fintype G] [DecidableEq G] in
private theorem translated_order (g h u : G) :
    orderOf ((translation g h 1)⁻¹ * translation g h u) = orderOf u := by
  have hc : SemiconjBy h ((translation g h 1)⁻¹ * translation g h u) u := by
    unfold SemiconjBy
    simp [translation, mul_inv_rev, mul_assoc]
  exact hc.orderOf_eq h

omit [Fintype G] in
private theorem pair_orbit_order {u v : G} (hu : u ≠ 1) {g h : G}
    (e : ({1, u} : Finset G).map (translation g h).toEmbedding = {1, v}) :
    orderOf u = orderOf v := by
  let f := translation g h
  have h1 : f 1 ∈ ({1, v} : Finset G) :=
    e ▸ Finset.mem_map_of_mem f.toEmbedding (by simp)
  have h2 : f u ∈ ({1, v} : Finset G) :=
    e ▸ Finset.mem_map_of_mem f.toEmbedding (by simp)
  have hne : f u ≠ f 1 := fun hEq => hu (f.injective hEq)
  have ho : orderOf ((f 1)⁻¹ * f u) = orderOf u := translated_order g h u
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1
  · have hv : f u = v := h2.resolve_left (fun hEq => hne (hEq.trans h1.symm))
    simpa [h1, hv] using ho.symm
  · have hv : f u = 1 := h2.resolve_right (fun hEq => hne (hEq.trans h1.symm))
    simpa [h1, hv, orderOf_inv] using ho.symm

omit [Fintype G] in
private theorem two_le_orbitCount_pairs [Finite G] {u v : G}
    (hu : u ≠ 1) (hv : v ≠ 1) (hord : orderOf u ≠ orderOf v) :
    2 ≤ orbitCount G 2 := by
  let A : SizedSubsets G 2 := ⟨{1, u}, Finset.card_pair hu.symm⟩
  let B : SizedSubsets G 2 := ⟨{1, v}, Finset.card_pair hv.symm⟩
  have h : (Quotient.mk'' B : Orbits G 2) ≠ Quotient.mk'' A := by
    intro he
    obtain ⟨g, h, he⟩ := (orbitRel_iff A B).mp (Quotient.exact he)
    exact hord (pair_orbit_order hu he)
  exact Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, h⟩⟩

private theorem endpoint_counts {u v : G} (hm : 2 ≤ Fintype.card G)
    (hu : u ≠ 1) (hv : v ≠ 1) (hord : orderOf u ≠ orderOf v) :
    orbitCount G (Fintype.card G) = 1 ∧
    orbitCount G (Fintype.card G - 1) = 1 ∧
    2 ≤ orbitCount G (Fintype.card G - 2) := by
  refine ⟨orbitCount_full, ?_, ?_⟩
  · rw [← orbitCount_complement 1 (by omega), orbitCount_singleton]
  · rw [← orbitCount_complement 2 hm]
    exact two_le_orbitCount_pairs hu hv hord

/-- Two-sided translation orbit count for all natural size indices. -/
def T (n k : ℕ) : ℕ := orbitCount (Equiv.Perm (Fin n)) k

private theorem factorial_ge_six {n : ℕ} (hn : 3 ≤ n) : 6 ≤ n ! := by
  calc
    6 = Nat.factorial 3 := by decide
    _ ≤ n ! := Nat.factorial_le hn

private theorem permutation_endpoint_counts {n : ℕ} (hn : 3 ≤ n) :
    T n (n !) = 1 ∧ T n (n.factorial - 1) = 1 ∧ 2 ≤ T n (n.factorial - 2) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by
    intro e
    have h := congrArg Fin.val e
    norm_num [a, b, c] at h
  have hac : a ≠ c := by
    intro e
    have h := congrArg Fin.val e
    norm_num [a, b, c] at h
  have hbc : b ≠ c := by
    intro e
    have h := congrArg Fin.val e
    norm_num [a, b, c] at h
  let u := Equiv.swap a b
  let v := Equiv.swap a b * Equiv.swap a c
  have hu : orderOf u = 2 := (Equiv.Perm.swap_isSwap_iff.mpr hab).orderOf
  have hv : orderOf v = 3 := (Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc).orderOf
  have hm : 2 ≤ Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    have := factorial_ge_six hn
    omega
  have h := endpoint_counts hm (u := u) (v := v)
    (by intro e; simp [e] at hu) (by intro e; simp [e] at hv) (by rw [hu, hv]; decide)
  simpa only [Fintype.card_perm, Fintype.card_fin, T] using h

private theorem discrete_endpoint {n : ℕ} (hn : 3 ≤ n) :
    T n (n.factorial - 1) ^ 2 = 1 ∧ 2 ≤ T n (n.factorial - 2) * T n (n !) := by
  obtain ⟨hfull, hprev, hpairs⟩ := permutation_endpoint_counts hn
  simpa [hfull, hprev] using hpairs

/-- The integer index in Corollary 1.2, with its real center and scale. -/
def floorIndex (n : ℕ) (x : ℝ) : ℤ := ⌊(n ! : ℝ) / 2 + x * Real.sqrt ((n ! : ℝ) / 4)⌋

/-- The central binomial count divided by the square of the group cardinality. -/
def normalization (n : ℕ) : ℝ := (Nat.choose (n !) (n ! / 2) : ℝ) / (n ! : ℝ) ^ 2

/-- The normalized real function, with Corollary 1.2's one-based support. -/
def B (n : ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ floorIndex n x ∧ floorIndex n x ≤ (n ! : ℤ)
  then (T n (floorIndex n x).toNat : ℝ) / normalization n
  else 0

private def indexPoint (n k : ℕ) : ℝ :=
  ((k : ℝ) - (n ! : ℝ) / 2) / Real.sqrt ((n ! : ℝ) / 4)

private theorem scale_pos (n : ℕ) : 0 < Real.sqrt ((n ! : ℝ) / 4) := by
  have hm : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact Real.sqrt_pos.2 (by positivity)

private theorem normalization_pos (n : ℕ) : 0 < normalization n := by
  unfold normalization
  have h := Nat.choose_pos (Nat.div_le_self (n !) 2)
  have hm := Nat.factorial_pos n
  positivity

private theorem B_nonneg (n : ℕ) (x : ℝ) : 0 ≤ B n x := by
  unfold B
  have hp := normalization_pos n
  split <;> positivity

private theorem floorIndex_indexPoint (n k : ℕ) :
    floorIndex n (indexPoint n k) = (k : ℤ) := by
  have hs := (scale_pos n).ne'
  unfold floorIndex indexPoint
  rw [div_mul_cancel₀ _ hs]
  convert Int.floor_natCast (R := ℝ) k using 2
  ring

private theorem B_indexPoint {n k : ℕ} (hk : 1 ≤ k) (hm : k ≤ n !) :
    B n (indexPoint n k) = (T n k : ℝ) / normalization n := by
  have hguard : (1 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (n ! : ℤ) := by
    exact ⟨by exact_mod_cast hk, by exact_mod_cast hm⟩
  simp [B, floorIndex_indexPoint, hguard]

private theorem midpoint_witness {n : ℕ} (hn : 3 ≤ n) :
    let x := indexPoint n (n.factorial - 2)
    let y := indexPoint n (n !)
    (x + y) / 2 = indexPoint n (n.factorial - 1) ∧
      B n ((x + y) / 2) ^ 2 < B n x * B n y := by
  dsimp only
  have hm := factorial_ge_six hn
  have hmid : (indexPoint n (n.factorial - 2) + indexPoint n (n !)) / 2 =
      indexPoint n (n.factorial - 1) := by
    unfold indexPoint
    rw [Nat.cast_sub (by omega : 2 ≤ n !), Nat.cast_sub (by omega : 1 ≤ n !)]
    push_cast
    ring
  refine ⟨hmid, ?_⟩
  rw [hmid, B_indexPoint (by omega) (by omega), B_indexPoint (by omega) (by omega),
    B_indexPoint (by omega) (by omega)]
  rw [div_pow, div_mul_div_comm, ← pow_two]
  apply (div_lt_div_iff_of_pos_right (sq_pos_of_pos (normalization_pos n))).2
  obtain ⟨hprev, hproduct⟩ := discrete_endpoint hn
  have hstrict : T n (n.factorial - 1) ^ 2 < T n (n.factorial - 2) * T n (n !) :=
    hprev.trans_lt (lt_of_lt_of_le Nat.one_lt_two hproduct)
  exact_mod_cast hstrict

/-- Problem 2's global assertion with an integer threshold and real interpolation weights. -/
def claim : Prop :=
  ∃ N : ℤ, ∀ n : ℕ, N ≤ (n : ℤ) →
    ∀ x y t : ℝ, 0 < t → t < 1 →
      B n x ^ (1 - t) * B n y ^ t ≤ B n ((1 - t) * x + t * y)

/-- The global threshold assertion in Problem 2 is false. -/
theorem result : ¬ claim := by
  rintro ⟨N, h⟩
  let n := max 3 N.toNat
  have hn : 3 ≤ n := le_max_left _ _
  have hN : N ≤ (n : ℤ) :=
    (Int.self_le_toNat N).trans (by exact_mod_cast (le_max_right 3 N.toNat))
  let x := indexPoint n (n.factorial - 2)
  let y := indexPoint n (n !)
  have hhalf := h n hN x y (1 / 2) (by norm_num) (by norm_num)
  have ht : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [ht, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhalf
  have harg : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
  rw [harg] at hhalf
  have hw := (midpoint_witness hn).2
  change B n ((x + y) / 2) ^ 2 < B n x * B n y at hw
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hhalf 2
  rw [mul_pow, Real.sq_sqrt (B_nonneg n x), Real.sq_sqrt (B_nonneg n y)] at hs
  exact hw.not_ge hs

end

end D5.S3.Combinatorics.GroupActions.BouthatTripathiOrbitLogConcavity
