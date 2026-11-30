import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9DetectingAnchoredShell

/-! Local signed rows on a transverse edge restrict the five free shell
coefficients. The four projective projections force a five-point affine shape. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9AffineFiveShell

open Finset
local notation "𝔽₃" => ZMod 3

/-- The centred integral representative used by the signed Huang rows. -/
def centre (a : 𝔽₃) : ℤ := if a = 2 then -1 else (a.val : ℤ)

/-- Local regularity for an opposite vertex reconstructed by a signed row. -/
def validRow (row : ℤ) (degree : ℕ) : Prop :=
  row = 0 ∨ row.natAbs = 3 ∧ degree = 3

private instance (row : ℤ) (degree : ℕ) : Decidable (validRow row degree) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-- The three possible multiplicities of the two nonzero values. -/
def AdmissibleCounts (plus minus : ℕ) : Prop :=
  plus = 0 ∧ minus = 0 ∨ plus = 3 ∧ minus = 0 ∨ plus = 0 ∧ minus = 3 ∨
    plus = 2 ∧ minus = 2

private instance (plus minus : ℕ) : Decidable (AdmissibleCounts plus minus) :=
  inferInstanceAs (Decidable (_ ∧ _ ∨ _ ∧ _ ∨ _ ∧ _ ∨ _ ∧ _))

private def top (plus minus : ℕ) : 𝔽₃ := (plus : 𝔽₃) - (minus : 𝔽₃)

private def present (v : 𝔽₃) : ℕ := if v = 0 then 0 else 1

/-- At a transverse edge whose two endpoint fields are the same, only the
top row and the rows at positive and negative shell entries are needed.
The numbers of positive and negative entries are each at most five. -/
theorem dimer_projection_counts (plus minus : Fin 6)
    (hcount : plus.val + minus.val ≤ 5)
    (htop : validRow ((plus.val : ℤ) - minus.val - centre (top plus.val minus.val))
      (plus.val + minus.val + present (top plus.val minus.val)))
    (hplus : plus.val ≠ 0 →
      validRow (1 + (5 - (plus.val : ℤ) - minus.val) - minus.val +
        centre (top plus.val minus.val))
        (6 - plus.val + present (top plus.val minus.val)))
    (hminus : minus.val ≠ 0 →
      validRow (-1 - (5 - (plus.val : ℤ) - minus.val) + plus.val +
        centre (top plus.val minus.val))
        (6 - minus.val + present (top plus.val minus.val))) :
    AdmissibleCounts plus.val minus.val := by
  revert plus minus
  decide +kernel

/-- Each nonzero admissible scalar projection has three equal nonzero entries
or two entries of each sign. -/
def AdmissibleProjection (c : Fin 5 → 𝔽₃) : Prop :=
  let plus := (univ.filter fun i => c i = 1).card
  let minus := (univ.filter fun i => c i = 2).card
  AdmissibleCounts plus minus ∧ 0 < plus + minus

private instance (c : Fin 5 → 𝔽₃) : Decidable (AdmissibleProjection c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Representatives of the four projective linear forms on the ternary plane. -/
def project (k : Fin 4) (v : 𝔽₃ × 𝔽₃) : 𝔽₃ :=
  ![v.1, v.2, v.1 + v.2, v.1 - v.2] k

private def kernelAt (k : Fin 4) (c : Fin 5 → 𝔽₃ × 𝔽₃) : Finset (Fin 5) :=
  univ.filter fun i => project k (c i) = 0

private theorem admissible_zeroes : ∀ c : Fin 5 → 𝔽₃, AdmissibleProjection c →
    let zeros := (univ.filter fun i => c i = 0).card
    (zeros = 1 ∨ zeros = 2) ∧ (zeros = 2 → ∃ t : 𝔽₃, t ≠ 0 ∧ ∀ i, c i ≠ 0 → c i = t) ∧
      (∑ i, c i) = 0 := by
  decide +kernel

private theorem unique_kernel : ∀ v : 𝔽₃ × 𝔽₃, v ≠ 0 →
    ∃ k : Fin 4, project k v = 0 ∧ ∀ j, project j v = 0 → j = k := by
  decide +kernel

private theorem kernel_column_count : ∀ v : 𝔽₃ × 𝔽₃,
    (∑ k : Fin 4, if project k v = 0 then 1 else 0) = 1 + 3 * (if v = 0 then 1 else 0) := by
  decide +kernel

private theorem kernel_mass (c : Fin 5 → 𝔽₃ × 𝔽₃) :
    ∑ k, (kernelAt k c).card = 5 + 3 * (univ.filter fun i => c i = 0).card := by
  simp only [kernelAt, card_filter]
  rw [sum_comm]
  simp_rw [kernel_column_count]
  rw [sum_add_distrib, ← mul_sum]
  simp

private theorem fibre_geometry : ∀ (k : Fin 4) (v w : 𝔽₃ × 𝔽₃),
    v ≠ 0 → project k v = 0 → project k w ≠ 0 →
      let L : Finset (𝔽₃ × 𝔽₃) := {w, w + v, w - v}
      L.card = 3 ∧ (∑ z ∈ L, z) = 0 ∧
        v.1 * w.2 - v.2 * w.1 ≠ 0 ∧
        ∀ z, project k z = project k w → z ∈ L := by
  decide +kernel

open Classical in
private theorem zero_free {c : Fin 5 → 𝔽₃ × 𝔽₃}
    (h : ∀ k, AdmissibleProjection fun i => project k (c i)) : ∀ i, c i ≠ 0 := by
  let Z := univ.filter fun i => c i = 0
  have hbound (k : Fin 4) : (kernelAt k c).card ≤ 2 := by
    rcases (admissible_zeroes _ (h k)).1 with ht | ht <;>
      change (kernelAt k c).card = _ at ht <;> omega
  have hmass := kernel_mass c
  change (∑ k, (kernelAt k c).card) = 5 + 3 * Z.card at hmass
  have hupper : (∑ k, (kernelAt k c).card) ≤ ∑ _k : Fin 4, 2 :=
    sum_le_sum fun k _ => hbound k
  simp at hupper
  intro z hz
  have hzZ : z ∈ Z := mem_filter.mpr ⟨mem_univ _, hz⟩
  have hpos := card_pos.mpr ⟨z, hzZ⟩
  have hZ : Z.card = 1 := by omega
  have htwo (k : Fin 4) : (kernelAt k c).card = 2 := by
    rw [← sum_erase_add (s := univ) (f := fun j => (kernelAt j c).card) (mem_univ k)] at hmass
    have hrest : (∑ j ∈ (univ : Finset (Fin 4)).erase k, (kernelAt j c).card) ≤
        ∑ _j ∈ (univ : Finset (Fin 4)).erase k, 2 := sum_le_sum fun j _ => hbound j
    simp at hrest
    have hb := hbound k
    omega
  let U := univ \ Z
  let X := univ \ kernelAt 0 c
  let Y := univ \ kernelAt 1 c
  have hU : U.card = 4 := by simp [U, card_sdiff_of_subset, hZ]
  have hX : X.card = 3 := by simp [X, card_sdiff_of_subset, htwo]
  have hY : Y.card = 3 := by simp [Y, card_sdiff_of_subset, htwo]
  have hzKer (k : Fin 4) : Z ⊆ kernelAt k c := by
    intro i hi
    have he : c i = 0 := (mem_filter.mp hi).2
    simp only [kernelAt, mem_filter, mem_univ, true_and, he]
    revert k
    decide +kernel
  have hXY : X ∪ Y ⊆ U := by
    apply union_subset
    · exact sdiff_subset_sdiff Subset.rfl (hzKer 0)
    · exact sdiff_subset_sdiff Subset.rfl (hzKer 1)
  have hcard := card_union_add_card_inter X Y
  have hle : (X ∪ Y).card ≤ 4 := (card_le_card hXY).trans_eq hU
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < (X ∩ Y).card by omega)
  obtain ⟨x, _, hx⟩ := (admissible_zeroes _ (h 0)).2.1 (htwo 0)
  obtain ⟨y, _, hy⟩ := (admissible_zeroes _ (h 1)).2.1 (htwo 1)
  have hx' (i : Fin 5) (hi : i ∈ X) : (c i).1 = x :=
    hx i (fun he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, he⟩))
  have hy' (i : Fin 5) (hi : i ∈ Y) : (c i).2 = y :=
    hy i (fun he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, he⟩))
  have hsame : c i = c j := Prod.ext
    ((hx' i (mem_inter.mp hi).1).trans (hx' j (mem_inter.mp hj).1).symm)
    ((hy' i (mem_inter.mp hi).2).trans (hy' j (mem_inter.mp hj).2).symm)
  have hne (a : Fin 5) (ha : a ∈ X) : c a ≠ 0 := fun he =>
    (mem_sdiff.mp ha).2 (hzKer 0 (mem_filter.mpr ⟨mem_univ _, he⟩))
  obtain ⟨k, hk, _⟩ := unique_kernel (c i) (hne i (mem_inter.mp hi).1)
  have hijz : i ≠ z ∧ j ≠ z := ⟨fun he => hne i (mem_inter.mp hi).1 (he ▸ hz),
    fun he => hne j (mem_inter.mp hj).1 (he ▸ hz)⟩
  have hsub : ({i, j, z} : Finset (Fin 5)) ⊆ kernelAt k c := by
    simp only [insert_subset_iff, singleton_subset_iff, kernelAt, mem_filter, mem_univ, true_and]
    exact ⟨hk, hsame ▸ hk, (mem_filter.mp (hzKer k hzZ)).2⟩
  have ht := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hij, hijz.1]), card_pair hijz.2, htwo] at ht
  omega

open Classical in
/-- If every projective projection of the five coefficients is admissible
and nonzero, the coefficients comprise two opposite points on one kernel
and a full affine line parallel to it. -/
theorem affine_five {c : Fin 5 → 𝔽₃ × 𝔽₃}
    (h : ∀ k, AdmissibleProjection fun i => project k (c i)) :
    ∃ v w : 𝔽₃ × 𝔽₃, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧
      univ.image c = {v, -v, w, w + v, w - v} := by
  have hn := zero_free h
  have hcard (k : Fin 4) : (kernelAt k c).card = 1 ∨ (kernelAt k c).card = 2 :=
    (admissible_zeroes _ (h k)).1
  let T := univ.filter fun k : Fin 4 => (kernelAt k c).card = 2
  have hT : T.card = 1 := by
    have hmass : (∑ k, (kernelAt k c).card) = 5 := by simpa [hn] using kernel_mass c
    have he (k : Fin 4) : (kernelAt k c).card =
        1 + (if (kernelAt k c).card = 2 then 1 else 0) := by
      rcases hcard k with ht | ht <;> simp [ht]
    have hreindex : (∑ k, (kernelAt k c).card) =
        ∑ k, (1 + (if (kernelAt k c).card = 2 then 1 else 0)) :=
      sum_congr rfl fun k _ => he k
    rw [hreindex] at hmass
    rw [sum_add_distrib, ← card_filter] at hmass
    have hc : (∑ _k : Fin 4, (1 : ℕ)) = 4 := by decide
    change (∑ _k : Fin 4, (1 : ℕ)) + T.card = 5 at hmass
    omega
  obtain ⟨k, hk⟩ := card_eq_one.mp hT
  have hk2 : (kernelAt k c).card = 2 := by
    have hkm : k ∈ T := hk.symm ▸ mem_singleton_self k
    exact (mem_filter.mp hkm).2
  have hothers (j : Fin 4) (hj : j ≠ k) : (kernelAt j c).card = 1 := by
    rcases hcard j with h1 | h2
    · exact h1
    · exact (hj (mem_singleton.mp (hk ▸ mem_filter.mpr ⟨mem_univ _, h2⟩))).elim
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hk2
  let U := univ \ kernelAt k c
  have hU : U.card = 3 := by simp [U, card_sdiff_of_subset, hk2]
  obtain ⟨o, ho⟩ := card_pos.mp (show 0 < U.card by omega)
  let w := c o
  let v := c a
  have hv : project k v = 0 := by
    have ha : a ∈ kernelAt k c := hpair.symm ▸ mem_insert_self a {b}
    exact (mem_filter.mp ha).2
  have hw (i : Fin 5) (hi : i ∈ U) : project k (c i) ≠ 0 := fun he =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, he⟩)
  obtain ⟨t, _, ht⟩ := (admissible_zeroes _ (h k)).2.1 hk2
  obtain ⟨hcL, hsumL, hdet, hfibre⟩ := fibre_geometry k v w (hn a) hv (hw o ho)
  let L : Finset (𝔽₃ × 𝔽₃) := {w, w + v, w - v}
  have hUinj : Set.InjOn c (↑U : Set (Fin 5)) := by
    intro i hi j hj heq
    by_contra hne
    obtain ⟨r, hr, _⟩ := unique_kernel (c i) (hn i)
    have hrk : r ≠ k := fun he => hw i hi (he ▸ hr)
    have hsub : ({i, j} : Finset (Fin 5)) ⊆ kernelAt r c := by
      simp only [insert_subset_iff, singleton_subset_iff, kernelAt, mem_filter, mem_univ, true_and]
      exact ⟨hr, heq ▸ hr⟩
    have hle := card_le_card hsub
    rw [card_pair hne, hothers r hrk] at hle
    omega
  have hL : U.image c = L := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have he : project k (c i) = project k w := (ht i (hw i hi)).trans (ht o (hw o ho)).symm
      exact hfibre _ he
    · rw [card_image_of_injOn hUinj, hU]
      exact hcL.le
  have hsumU : (∑ i ∈ U, c i) = 0 := by
    have he : (∑ z ∈ U.image c, z) = ∑ i ∈ U, c i := sum_image hUinj
    rw [← he, hL]
    exact hsumL
  have hsum : (∑ i, c i) = 0 := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact (admissible_zeroes _ (h 0)).2.2
    · rw [Prod.snd_sum]
      exact (admissible_zeroes _ (h 1)).2.2
  have hsumK : (∑ i ∈ kernelAt k c, c i) = 0 := by
    have he := sum_sdiff (f := c) (subset_univ (kernelAt k c))
    rw [show univ \ kernelAt k c = U from rfl, hsumU, zero_add, hsum] at he
    exact he
  have hneg : c b = -v := by
    rw [hpair, sum_insert (by simpa using hab), sum_singleton] at hsumK
    exact eq_neg_of_add_eq_zero_right hsumK
  refine ⟨v, w, hdet, ?_⟩
  have hunion : kernelAt k c ∪ U = univ := by simp [U]
  rw [← hunion, image_union, hL, hpair]
  ext x
  simp [hneg, v, L, or_assoc, or_left_comm, or_comm]

private theorem affine_card : ∀ v w : 𝔽₃ × 𝔽₃, v.1 * w.2 - v.2 * w.1 ≠ 0 →
    ({v, -v, w, w + v, w - v} : Finset (𝔽₃ × 𝔽₃)).card = 5 := by
  decide +kernel

private theorem nonzero_projection_count : ∀ v : 𝔽₃ × 𝔽₃, v ≠ 0 →
    (∑ k : Fin 4, if project k v ≠ 0 then 1 else (0 : Nat)) = 3 := by
  decide +kernel

private def pairs : Finset (Fin 5 × Fin 5) := univ.filter fun t => t.1 < t.2

open Classical in
/-- In the projective matching, the five weight-four words and the ten
weight-three words each meet three banks. The total chosen count is 45. -/
theorem projective_shell_count {c : Fin 5 → 𝔽₃ × 𝔽₃}
    (h : ∀ k, AdmissibleProjection fun i => project k (c i)) :
    (∑ k : Fin 4, (
      (univ.filter fun i => project k (c i) ≠ 0).card +
        (pairs.filter fun t => project k (c t.2 - c t.1) ≠ 0).card)) = 45 := by
  obtain ⟨v, w, hdet, hshape⟩ := affine_five h
  have hinj : Function.Injective c := by
    have hb : (univ.image c).card = (univ : Finset (Fin 5)).card :=
      (congrArg card hshape).trans ((affine_card v w hdet).trans (by decide))
    exact fun _ _ he => (card_image_iff.mp hb) (mem_univ _) (mem_univ _) he
  have hne (t : Fin 5 × Fin 5) (ht : t ∈ pairs) : c t.2 - c t.1 ≠ 0 := by
    intro hz
    have he := hinj (sub_eq_zero.mp hz)
    exact (ne_of_lt (mem_filter.mp ht).2) he.symm
  have hone : (∑ k : Fin 4, (univ.filter fun i => project k (c i) ≠ 0).card) = 15 := by
    simp only [card_filter]
    rw [sum_comm, sum_const_nat (fun i _ => nonzero_projection_count (c i) (zero_free h i))]
    decide
  have hpairs : (∑ k : Fin 4, (pairs.filter fun t => project k (c t.2 - c t.1) ≠ 0).card) =
      30 := by
    simp only [card_filter]
    rw [sum_comm, sum_const_nat (fun t ht => nonzero_projection_count _ (hne t ht))]
    decide
  rw [sum_add_distrib, hone, hpairs]

#print axioms dimer_projection_counts
#print axioms affine_five
#print axioms projective_shell_count

end Q9AffineFiveShell
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
