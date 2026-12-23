/- GID: D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The multiset of chromatic quasisymmetric functions of all orientations determines a finite tree. -/

/-
admission_basis: open-problem-resolution
Direct frozen dependencies: none.

paperMultiset_eq_iff
proof_shape: content
escape_witness: The bounded color assignments and full monomial fibers are equivalent, and every finite support fits in a palette.

result
proof_shape: content
escape_witness: A matching outward orientation obtained from the full multiset yields compatible ancestor-order covers.
-/

import D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial

namespace D5.S3.Combinatorics.Graph.Coloring.AvalOrientationMultiset

open OrientationCoefficients SimpleGraph

universe u v

section
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

open scoped Classical

/-- Paper colors indexed from zero. -/
noncomputable def fullProfile (c : V → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun a => c a = i).card

noncomputable def extendProfile {k : ℕ} (m : Fin k → ℕ) (i : ℕ) : ℕ :=
  if hi : i < k then m ⟨i, hi⟩ else 0

private theorem fullProfile_coe {k : ℕ} (c : V → Fin k) :
    fullProfile (fun a => (c a).val) = extendProfile (profile c) := by
  funext i
  unfold fullProfile extendProfile
  by_cases hi : i < k
  · rw [dite_eq_left hi]
    unfold profile
    rfl
  · rw [dite_eq_right hi, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro a _ he
    exact hi (he ▸ (c a).isLt)

private theorem bounded_of_fullProfile {k : ℕ} {m : Fin k → ℕ} {c : V → ℕ}
    (hc : fullProfile c = extendProfile m) (a : V) : c a < k := by
  by_contra hk
  have hz : fullProfile c (c a) = 0 := by rw [hc, extendProfile, dite_eq_right hk]
  have hp : 0 < fullProfile c (c a) := Finset.card_pos.mpr
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  omega

/-- The bounded assignments and the assignments to all colors give the same monomial fiber. -/
noncomputable def monomialFiberEquiv {k : ℕ} (m : Fin k → ℕ) (P : (V → ℕ) → Prop) :
    {c : V → Fin k // P (fun a => (c a).val) ∧ profile c = m} ≃
      {c : V → ℕ // P c ∧ fullProfile c = extendProfile m} where
  toFun c := ⟨fun a => (c.val a).val, c.property.1, by
    rw [fullProfile_coe, c.property.2]⟩
  invFun c := ⟨fun a => ⟨c.val a, bounded_of_fullProfile c.property.2 a⟩, c.property.1, by
    let d : V → Fin k := fun a => ⟨c.val a, bounded_of_fullProfile c.property.2 a⟩
    change profile d = m
    have he : extendProfile (profile d) = extendProfile m :=
      (fullProfile_coe d).symm.trans c.property.2
    funext i
    simpa [extendProfile, i.isLt] using congrFun he i.val⟩
  left_inv c := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv c := Subtype.ext rfl

noncomputable def fullAscents (D : Orientation G) (c : V → ℕ) : ℕ :=
  (Finset.univ.filter fun p : {p : V × V // D.arc p.1 p.2} => c p.val.1 < c p.val.2).card

private theorem chromatic_count_all_colors (D : Orientation G) {k : ℕ} (t : ℕ) (m : Fin k → ℕ) :
    D.chromaticCoefficients t k m =
      Nat.card {c : V → ℕ // ((∀ ⦃a b⦄, G.Adj a b → c a ≠ c b) ∧
        fullAscents G D c = t) ∧ fullProfile c = extendProfile m} := by
  let P : (V → ℕ) → Prop := fun c =>
    (∀ ⦃a b⦄, G.Adj a b → c a ≠ c b) ∧ fullAscents G D c = t
  rw [← Nat.card_congr (monomialFiberEquiv m P), Nat.card_eq_fintype_card]
  unfold Orientation.chromaticCoefficients
  symm
  apply Fintype.card_of_subtype
  intro c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [P, fullAscents, Orientation.Proper, Orientation.ascents, and_assoc,
    Fin.val_ne_iff, Fin.val_fin_lt]
end

open scoped Classical

/-- Exponents of paper colors indexed by one less than their positive integer labels. -/
noncomputable def pad {k : ℕ} (m : Fin k → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range k) (extendProfile m) (by
    intro i hi
    exact Finset.mem_range.mpr (by
      by_contra h
      exact hi (dite_eq_right h)))

private theorem pad_apply {k : ℕ} (m : Fin k → ℕ) (i : ℕ) :
    pad m i = extendProfile m i := Finsupp.onFinset_apply

/-- Definition 2.1 as the cardinal of each full-color monomial fiber. -/
noncomputable def paperCoefficients {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : Orientation G) (t : ℕ) (m : ℕ →₀ ℕ) : ℕ :=
  Nat.card {c : V → ℕ // ((∀ ⦃a b⦄, G.Adj a b → c a ≠ c b) ∧
    fullAscents G D c = t) ∧ fullProfile c = ⇑m}

private theorem paperCoefficients_pad {V : Type u} [Fintype V] {G : SimpleGraph V}
    (D : Orientation G) (t k : ℕ) (m : Fin k → ℕ) :
    paperCoefficients D t (pad m) = D.chromaticCoefficients t k m := by
  unfold paperCoefficients
  rw [show ⇑(pad m) = extendProfile m from funext (pad_apply m)]
  exact (chromatic_count_all_colors G D t m).symm

private theorem exists_pad (m : ℕ →₀ ℕ) : ∃ (k : ℕ) (p : Fin k → ℕ), pad p = m := by
  let k := m.support.sup id + 1
  refine ⟨k, fun i => m i, Finsupp.ext fun i => ?_⟩
  rw [pad_apply, extendProfile]
  split
  · rfl
  · rename_i hi
    symm
    apply Finsupp.notMem_support_iff.mp
    intro hm
    have hle : i ≤ m.support.sup id := Finset.le_sup (f := id) hm
    exact hi (Nat.lt_succ_of_le hle)

private theorem paperCoefficients_eq_iff {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (D : Orientation G) (E : Orientation H) :
    paperCoefficients D = paperCoefficients E ↔
      D.chromaticCoefficients = E.chromaticCoefficients := by
  constructor
  · intro h
    funext t k m
    simpa only [paperCoefficients_pad] using congrFun (congrFun h t) (pad m)
  · intro h
    funext t m
    obtain ⟨k, p, rfl⟩ := exists_pad m
    simpa only [paperCoefficients_pad] using congrFun (congrFun (congrFun h t) k) p

/-- One entry for each actual orientation, even when its function equals another entry. -/
noncomputable def paperMultiset {V : Type u} [Fintype V] (G : SimpleGraph V) :
    Multiset (ℕ → (ℕ →₀ ℕ) → ℕ) :=
  (Finset.univ : Finset (Orientation G)).val.map paperCoefficients

noncomputable def restrictTable (f : ℕ → (ℕ →₀ ℕ) → ℕ) : ChromaticTable :=
  fun t _ m => f t (pad m)

private theorem restrict_paperMultiset {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (paperMultiset G).map restrictTable = orientationMultiset G := by
  rw [paperMultiset, orientationMultiset, Multiset.map_map]
  congr 1
  funext D t k m
  exact paperCoefficients_pad D t k m

theorem paperMultiset_eq_iff {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    paperMultiset G = paperMultiset H ↔ orientationMultiset G = orientationMultiset H := by
  constructor
  · intro h
    simpa only [restrict_paperMultiset] using congrArg (Multiset.map restrictTable) h
  · unfold orientationMultiset paperMultiset
    rw [← Multiset.rel_eq, ← Multiset.rel_eq, Multiset.rel_map, Multiset.rel_map]
    intro h
    exact h.mono fun D _ E _ hDE => (paperCoefficients_eq_iff D E).mpr hDE

theorem result {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (h : paperMultiset G = paperMultiset H) : Nonempty (G ≃g H) := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨E, hmatch⟩ := exists_matching_of_multiset_eq ((paperMultiset_eq_iff G H).mp h)
    (Orientation.away hG r)
  obtain ⟨s, _, rfl, hstrict⟩ := Orientation.matching_orientation hG hH r E hmatch
  rw [strictCoefficients_away hG, strictCoefficients_away hH] at hstrict
  obtain ⟨e⟩ := RootedColoringPolynomial.rootedCompleteness hG hH r s hstrict
  exact graphIso_of_ancestorIso hG hH e

end D5.S3.Combinatorics.Graph.Coloring.AvalOrientationMultiset
