/- GID: D5/S1/Words/DoubleOccurrence/SizeEquivalence
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/SizeEquivalence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Typed templates and length allocations classify the words at fixed size. -/

import D5.S1.Words.DoubleOccurrence.Weights

open scoped BigOperators

namespace DoubleOccurrence.FiniteCount

abbrev SizeCode (n : ℕ) :=
  {c : ExpansionCode // c.2.2.Accepts ∧ c.2.1.firsts.sum c.2.2.length = n}

abbrev PairIndex := Fin 3

def pairs (b : PairIndex) : ℕ := b.val + 2

abbrev Accepted (b : PairIndex) :=
  {t : TypedMate (2 * pairs b) // t.accepted = true}

abbrev SizedTemplates (n : ℕ) :=
  Σ b : PairIndex, Σ t : Accepted b, Allocation t.val n

theorem TypedMate.firsts_card (t : TypedMate (2 * b)) : t.toMate.firsts.card = b := by
  have h := t.toMate.card_eq_two_mul_firsts
  omega

theorem TypedMate.longCount_le (t : TypedMate (2 * b)) : t.longCount ≤ b := by
  rw [t.longCount_eq]
  exact (Finset.card_filter_le _ _).trans_eq t.firsts_card

theorem TypedMate.inflate_injective (t : TypedMate k) : Function.Injective t.inflate := by
  intro f g h
  funext i
  have hi := Finset.mem_filter.mp (show i.val ∈ t.longs from i.property)
  have eq : t.longFirst i.val hi.2 = i :=
    Subtype.ext (min_eq_left ((t.toMate.mem_firsts_iff _).mp hi.1).le)
  have hl := congrArg (fun d : t.toMate.Expansion => d.length i.val) h
  change (if h : t.kind i.val ≠ Kind.singleton then 2 + f (t.longFirst i.val h) else 1) =
    (if h : t.kind i.val ≠ Kind.singleton then 2 + g (t.longFirst i.val h) else 1) at hl
  simpa [hi.2, eq] using hl

noncomputable def inflateCode (u : SizedTemplates n) : SizeCode n :=
  ⟨⟨2 * pairs u.1, u.2.1.val.toMate, u.2.1.val.inflate u.2.2.val⟩,
    (u.2.1.val.inflate_accepts _).mpr ((u.2.1.val.accepted_iff (by unfold pairs; omega)).mp
      u.2.1.property),
    (u.2.1.val.inflate_sum _).trans u.2.2.property⟩

theorem inflateCode_injective (n : ℕ) : Function.Injective (inflateCode (n := n)) := by
  rintro ⟨b, ⟨t, ht⟩, f⟩ ⟨c, ⟨u, hu⟩, g⟩ h
  have h0 := congrArg Subtype.val h
  have h1 := (Sigma.mk.inj_iff.mp h0).1
  have hb : b = c := by
    apply Fin.ext
    change 2 * (b.val + 2) = 2 * (c.val + 2) at h1
    omega
  subst c
  have h2 : (⟨t.toMate, t.inflate f.val⟩ : (q : Mate (2 * pairs b)) × q.Expansion) =
      ⟨u.toMate, u.inflate g.val⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h0).2
  have ht' := congrArg (fun x : (q : Mate (2 * pairs b)) × q.Expansion => typedOf x.2) h2
  simp only [typedOf_inflate] at ht'
  subst u
  have h3 : t.inflate f.val = t.inflate g.val := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  have hf : f = g := Subtype.ext (t.inflate_injective h3)
  subst g
  rfl

theorem inflateCode_surjective (n : ℕ) : Function.Surjective (inflateCode (n := n)) := by
  rintro ⟨⟨k, q, d⟩, ha, hs⟩
  have hb := d.cardinal_bounds ha
  let b : PairIndex := ⟨q.firsts.card - 2, by omega⟩
  have hslots : k = 2 * pairs b := by
    have h := q.card_eq_two_mul_firsts
    change k = 2 * (q.firsts.card - 2 + 2)
    omega
  generalize hb' : b = v at hslots
  subst k
  let t := typedOf d
  have hacc : t.accepted = true := by
    apply (t.accepted_iff (by unfold pairs; omega)).mpr
    change (typedOf d).expansion.Accepts
    rw [expansion_typedOf]
    exact d.normalizeLengths_accepts.mpr ha
  have hsize : t.toMate.firsts.card + t.longCount + ∑ i, deflate d i = n := by
    rw [← t.inflate_sum, show t.inflate (deflate d) = d from inflate_deflate d]
    exact hs
  refine ⟨⟨v, ⟨t, hacc⟩, ⟨deflate d, hsize⟩⟩, ?_⟩
  apply Subtype.ext
  change (⟨2 * pairs v, q, t.inflate (deflate d)⟩ : ExpansionCode) = ⟨2 * pairs v, q, d⟩
  rw [show t.inflate (deflate d) = d from inflate_deflate d]

/-- The size-restricted live code is a disjoint union of accepted templates
with one natural-valued weight per long pair. -/
noncomputable def sizeCodeEquiv (n : ℕ) : SizedTemplates n ≃ SizeCode n :=
  Equiv.ofBijective inflateCode ⟨inflateCode_injective n, inflateCode_surjective n⟩

noncomputable def sizeWordEquiv (n : ℕ) :=
  (sizeCodeEquiv n).trans (ExpansionCode.acceptedSizeEquiv n)

end DoubleOccurrence.FiniteCount
