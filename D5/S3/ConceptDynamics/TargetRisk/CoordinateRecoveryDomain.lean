/- GID: D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   utility: none
   anchors: []
   digest: Sharp finite Cartesian domain size for labels recovered from every coordinate. -/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Omega original. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain

variable {I Y : Type*} {X : I → Type*}

/-- Each coordinate admits a decoder to the same surjective label. -/
def Recoverable (S : Finset (∀ i, X i)) (label : S → Y) : Prop :=
  Function.Surjective label ∧
    ∀ i, ∃ decode : X i → Y, ∀ p : S, decode (p.1 i) = label p

/-- The sharp capacity after reserving one symbol for each label on each coordinate. -/
def capacity [Fintype I] (X : I → Type*) [∀ i, Fintype (X i)] (r : ℕ) : ℕ :=
  r - 1 + ∏ i, (Fintype.card (X i) - r + 1)

private abbrev Extra (anchors : ∀ i, Y ↪ X i) (i : I) :=
  {x : X i // x ∉ Set.range (anchors i)}

private theorem card_extra [Fintype Y] [∀ i, Fintype (X i)]
    (anchors : ∀ i, Y ↪ X i) (i : I) :
    by
      classical
      exact Fintype.card (Extra anchors i) = Fintype.card (X i) - Fintype.card Y := by
  classical
  change Fintype.card {x : X i // x ∉ Set.range (anchors i)} = _
  rw [Fintype.card_subtype_compl]
  congr 1
  exact Fintype.card_range (anchors i)

private theorem card_codes [Fintype I] [Fintype Y] [∀ i, Fintype (X i)]
    (anchors : ∀ i, Y ↪ X i) :
    by
      classical
      exact Fintype.card (∀ i, Option (Extra anchors i)) =
        ∏ i, (Fintype.card (X i) - Fintype.card Y + 1) := by
  classical
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_option, card_extra]

private noncomputable def compress (anchors : ∀ i, Y ↪ X i) (p : ∀ i, X i) (i : I) :
    Option (Extra anchors i) := by
  classical
  exact if h : p i ∈ Set.range (anchors i) then none else some ⟨p i, h⟩

private theorem compress_none (anchors : ∀ i, Y ↪ X i) (p : ∀ i, X i) (i : I) :
    compress anchors p i = none ↔ p i ∈ Set.range (anchors i) := by
  classical
  unfold compress
  split_ifs <;> simp_all

private theorem recover_of_eq_compressed {S : Finset (∀ i, X i)} {label : S → Y}
    (decode : ∀ i, X i → Y) (hdecode : ∀ i (p : S), decode i (p.1 i) = label p)
    (anchors : ∀ i, Y ↪ X i) (hanchor : ∀ i y, decode i (anchors i y) = y)
    (p q : S) (hc : compress anchors p.1 = compress anchors q.1)
    (hlabel : label p = label q) : p = q := by
  classical
  apply Subtype.ext
  funext i
  have h := congrFun hc i
  by_cases hp : p.1 i ∈ Set.range (anchors i)
  · have hq := (compress_none anchors q.1 i).mp (h.symm.trans ((compress_none anchors p.1 i).mpr hp))
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    have hu' := (hanchor i u).symm.trans ((congrArg (decode i) hu).trans (hdecode i p))
    have hv' := (hanchor i v).symm.trans ((congrArg (decode i) hv).trans (hdecode i q))
    rw [← hu, ← hv, hu', hv', hlabel]
  · have hq : q.1 i ∉ Set.range (anchors i) := by
      intro hq
      exact hp ((compress_none anchors p.1 i).mp (h.trans ((compress_none anchors q.1 i).mpr hq)))
    unfold compress at h
    simpa only [dite_eq_right hp, dite_eq_right hq, Option.some.injEq, Subtype.mk.injEq] using h

private theorem label_of_eq_compressed {S : Finset (∀ i, X i)} {label : S → Y}
    (decode : ∀ i, X i → Y) (hdecode : ∀ i (p : S), decode i (p.1 i) = label p)
    (anchors : ∀ i, Y ↪ X i) (p q : S)
    (hc : compress anchors p.1 = compress anchors q.1)
    (hn : compress anchors p.1 ≠ fun _ => none) : label p = label q := by
  classical
  have h : ∃ i, compress anchors p.1 i ≠ none := by
    by_contra! hz
    exact hn (funext hz)
  obtain ⟨i, hi⟩ := h
  have hp : p.1 i ∉ Set.range (anchors i) := mt (compress_none anchors p.1 i).mpr hi
  have hqi := congrFun hc i
  have hq : q.1 i ∉ Set.range (anchors i) :=
    mt (compress_none anchors q.1 i).mpr (fun hz => hi (hqi.trans hz))
  unfold compress at hqi
  have he : p.1 i = q.1 i := by simpa only [dite_eq_right hp, dite_eq_right hq, Option.some.injEq, Subtype.mk.injEq] using hqi
  exact (hdecode i p).symm.trans ((congrArg (decode i) he).trans (hdecode i q))

/-- A surjective label recoverable from each coordinate has at most the Cartesian capacity. -/
theorem card_le [Fintype I] [Fintype Y] [Nonempty Y] [∀ i, Fintype (X i)]
    (S : Finset (∀ i, X i)) (label : S → Y) (h : Recoverable S label) :
    S.card ≤ capacity X (Fintype.card Y) := by
  classical
  obtain ⟨hs, hd⟩ := h
  choose decode hdecode using hd
  choose representative hrep using hs
  have ha (i : I) (y : Y) : decode i ((representative y).1 i) = y :=
    (hdecode i (representative y)).trans (hrep y)
  let anchors : ∀ i, Y ↪ X i := fun i =>
    ⟨fun y => (representative y).1 i, fun {u v} huv =>
      (ha i u).symm.trans ((congrArg (decode i) huv).trans (ha i v))⟩
  let zeroCode : ∀ i, Option (Extra anchors i) := fun _ => none
  let encode : S → Y ⊕ {c : ∀ i, Option (Extra anchors i) // c ≠ zeroCode} := fun p =>
    if hz : compress anchors p.1 = zeroCode then Sum.inl (label p)
    else Sum.inr ⟨compress anchors p.1, hz⟩
  have hi : Function.Injective encode := by
    intro p q hpq
    have recover := recover_of_eq_compressed decode hdecode anchors ha p q
    by_cases hp : compress anchors p.1 = zeroCode <;>
      by_cases hq : compress anchors q.1 = zeroCode
    · exact recover (hp.trans hq.symm) (by simpa [encode, dite_eq_left hp, dite_eq_left hq] using hpq)
    · simp [encode, dite_eq_left hp, dite_eq_right hq] at hpq
    · simp [encode, dite_eq_right hp, dite_eq_left hq] at hpq
    · have hc : compress anchors p.1 = compress anchors q.1 := by
        simpa [encode, dite_eq_right hp, dite_eq_right hq] using hpq
      exact recover hc (label_of_eq_compressed decode hdecode anchors p q hc hp)
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, card_codes] at hc
  have hpos : 0 < ∏ i, (Fintype.card (X i) - Fintype.card Y + 1) :=
    Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have hy : 0 < Fintype.card Y := Fintype.card_pos
  unfold capacity
  omega


private theorem attain [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y] [∀ i, Fintype (X i)]
    (hfit : ∀ i, Fintype.card Y ≤ Fintype.card (X i)) :
    ∃ (S : Finset (∀ i, X i)) (label : S → Y),
      Recoverable S label ∧ S.card = capacity X (Fintype.card Y) := by
  classical
  let anchors : ∀ i, Y ↪ X i := fun i => Classical.choice (Function.Embedding.nonempty_of_card_le (hfit i))
  let largeLabel : Y := Classical.choice inferInstance
  let Data := (∀ i, Option (Extra anchors i)) ⊕ {y : Y // y ≠ largeLabel}
  let point : Data → (∀ i, X i) := fun d i =>
    d.elim (fun p => (p i).elim (anchors i largeLabel) Subtype.val) (fun y => anchors i y.1)
  let mark : Data → Y := Sum.elim (fun _ => largeLabel) Subtype.val
  let decode : ∀ i, X i → Y := fun i x =>
    if x ∈ Set.range (anchors i) then Function.invFun (anchors i) x else largeLabel
  have decode_anchor (i : I) (y : Y) : decode i (anchors i y) = y := by
    simpa only [decode, ite_eq_left (Set.mem_range_self y)] using
      (Function.leftInverse_invFun (anchors i).injective y)
  have decode_point (d : Data) (i : I) : decode i (point d i) = mark d := by
    cases d with
    | inl p =>
      cases hp : p i with
      | none => simpa only [point, Sum.elim_inl, hp, Option.elim, mark] using decode_anchor i largeLabel
      | some v => simp only [point, Sum.elim_inl, hp, Option.elim, decode, ite_eq_right v.property, mark]
    | inr y => exact decode_anchor i y.1
  have point_inj : Function.Injective point := by
    intro l r h
    let i₀ : I := Classical.choice inferInstance
    have hm : mark l = mark r := (decode_point l i₀).symm.trans <|
      (congrArg (decode i₀) (congrFun h i₀)).trans (decode_point r i₀)
    cases l with
    | inl p =>
      cases r with
      | inl q =>
        apply congrArg Sum.inl
        funext i
        have hi := congrFun h i
        cases hp : p i with
        | none =>
          cases hq : q i with
          | none => rfl
          | some v =>
            have hz : anchors i largeLabel = v.1 := by simpa [point, hp, hq] using hi
            exact (v.property ⟨largeLabel, hz⟩).elim
        | some u =>
          cases hq : q i with
          | none =>
            have hz : u.1 = anchors i largeLabel := by simpa [point, hp, hq] using hi
            exact (u.property ⟨largeLabel, hz.symm⟩).elim
          | some v =>
            exact congrArg some (Subtype.ext (by simpa [point, hp, hq] using hi))
      | inr y => exact (y.property hm.symm).elim
    | inr y =>
      cases r with
      | inl q => exact (y.property hm).elim
      | inr z => exact congrArg Sum.inr (Subtype.ext hm)
  have mark_surj : Function.Surjective mark := by
    intro y
    by_cases hy : y = largeLabel
    · exact ⟨Sum.inl (fun _ => none), hy.symm⟩
    · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
  let emb : Data ↪ (∀ i, X i) := ⟨point, point_inj⟩
  let S : Finset (∀ i, X i) := Finset.univ.map emb
  let equiv : (Finset.univ : Finset Data) ≃ S := Finset.equivMap emb _
  let label : S → Y := fun p => mark (equiv.symm p).1
  refine ⟨S, label, ⟨?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨d, hd⟩ := mark_surj y
    refine ⟨equiv ⟨d, Finset.mem_univ d⟩, ?_⟩
    simpa only [label, Equiv.symm_apply_apply] using hd
  · intro i
    refine ⟨decode i, fun p => ?_⟩
    have hp : point (equiv.symm p).1 = p.1 := congrArg Subtype.val (equiv.apply_symm_apply p)
    rw [← hp]
    exact decode_point _ _
  · simp only [S, Finset.card_map, Finset.card_univ, Data, Fintype.card_sum,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_codes, capacity]
    omega

/-- An attaining domain exists exactly when every coordinate alphabet can encode every label. -/
theorem attainment_iff
    [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y] [∀ i, Fintype (X i)] :
    (∃ (S : Finset (∀ i, X i)) (label : S → Y),
      Recoverable S label ∧ S.card = capacity X (Fintype.card Y)) ↔
    ∀ i, Fintype.card Y ≤ Fintype.card (X i) := by
  constructor
  · rintro ⟨S, label, ⟨hlabel, hdecode⟩, _⟩ i
    obtain ⟨decode, h⟩ := hdecode i
    refine Fintype.card_le_of_surjective decode fun y => ?_
    obtain ⟨p, hp⟩ := hlabel y
    exact ⟨p.1 i, (h p).trans hp⟩
  · exact attain

end D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain
