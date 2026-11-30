/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureIncidenceRows
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exterior cubicity contributes exact rows to the bank incidence profile. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourRows

/-! Exterior cubicity contributes exact rows to the bank incidence profile. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureIncidenceRows

open Finset
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9OneEmptyColourProfile (ColourProfile Admissible)
open Q9OneEmptyColourRows (Variable value)
open Q9IntegerProfileReplay (Row lhs Refutation)
open private linearRow lhs_linear calcValue from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourRows

/-- A colour occurs on its pure banks and on every mixed bank. -/
def support (P : Bool → Finset Mask) (E : Finset Mask) (c : Bool) : Finset Mask :=
  P c ∪ Q9EmptyBankFlow.mixed (P false ∪ P true) E

def incoming (S : Finset Mask) (p : Mask) : Finset Mask :=
  S.filter fun q => ∃ i : Fin 4, maskFlip p i = q

/-- Exterior fibres with two sources synchronize those sources. Up to two
sources cannot supply a cubic vertex in an exterior fibre. -/
structure Exterior (K : ColourProfile) (P : Bool → Finset Mask) (E : Finset Mask) : Prop where
  positive : ∀ c p, p ∈ support P E c → 1 ≤ (K.side c).chosen p
  opposite_zero : ∀ c p, p ∉ support P E c → (incoming (support P E c) p).card ≤ 2 →
    (K.side c).opposite p = 0
  transport : ∀ c p q, (∃ r : Mask, r ∉ support P E c ∧
    incoming (support P E c) r = {p, q} ∧ p ≠ q) →
    (K.side c).chosen p = (K.side c).chosen q

inductive Rule where
  | base (r : Q9OneEmptyColourRows.Rule)
  | chosenPositive (c : Bool) (p : Mask)
  | outside (c : Bool) (p : Mask)
  | transport (c : Bool) (p q : Mask) (upper : Bool)

private abbrev side := Variable.side

def Rule.row : Rule → Row 225
  | .base r => r.row
  | .chosenPositive c p => linearRow [(side c (.chosen p), -1)] (-1)
  | .outside c p => linearRow [(side c (.opposite p), 1)] 0
  | .transport c p q b =>
    if b then linearRow [(side c (.chosen p), 1), (side c (.chosen q), -1)] 0
    else linearRow [(side c (.chosen p), -1), (side c (.chosen q), 1)] 0

def Rule.allowed (P : Bool → Finset Mask) (E : Finset Mask) : Rule → Bool
  | .base r => r.allowed P E
  | .chosenPositive c p => decide (p ∈ support P E c)
  | .outside c p => decide (p ∉ support P E c ∧ (incoming (support P E c) p).card ≤ 2)
  | .transport c p q _ =>
    decide (∃ r : Mask, r ∉ support P E c ∧ incoming (support P E c) r = {p, q} ∧ p ≠ q)

theorem Rule.valid {K : ColourProfile} {P : Bool → Finset Mask} {E : Finset Mask}
    (h : Admissible K P E) (hex : Exterior K P E)
    (r : Rule) (ok : r.allowed P E = true) : lhs (value K) r.row ≤ r.row.rhs := by
  cases r with
  | base r => exact r.valid h ok
  | chosenPositive c p =>
    have hp := hex.positive c p (of_decide_eq_true ok)
    rw [Rule.row, lhs_linear]
    simp [calcValue, Variable.mass, Q9OneEmptyUnionRows.Atom.mass, linearRow]
    omega
  | outside c p =>
    have hp : p ∉ support P E c ∧ (incoming (support P E c) p).card ≤ 2 :=
      of_decide_eq_true ok
    have hz := hex.opposite_zero c p hp.1 hp.2
    rw [Rule.row, lhs_linear]
    simp [calcValue, Variable.mass, Q9OneEmptyUnionRows.Atom.mass, linearRow, hz]
  | transport c p q b =>
    have he := hex.transport c p q (of_decide_eq_true ok)
    cases b <;> simp only [Rule.row, Bool.false_eq_true, if_false, if_true, lhs_linear] <;>
      simp [calcValue, Variable.mass, Q9OneEmptyUnionRows.Atom.mass, linearRow, he]

private def rows (cert : List (Rule × ℕ)) : List (Row 225) :=
  cert.map fun entry => entry.1.row

private def combination (cert : List (Rule × ℕ)) : Refutation 225 :=
  .combination (cert.zipIdx.map fun (entry, i) => (i, entry.2))

def checked (P : Bool → Finset Mask) (E : Finset Mask) (cert : List (Rule × ℕ)) : Bool :=
  cert.all (fun entry => entry.1.allowed P E) &&
    Q9IntegerProfileReplay.check (rows cert) (combination cert)

theorem false_of_checked {K : ColourProfile} {P : Bool → Finset Mask} {E : Finset Mask}
    (h : Admissible K P E) (hex : Exterior K P E) (cert : List (Rule × ℕ))
    (ok : checked P E cert = true) : False := by
  obtain ⟨hvalid, hcheck⟩ := Bool.and_eq_true_iff.mp ok
  apply Q9IntegerProfileReplay.false_of_checked (value K) (rows cert) (combination cert) hcheck
  intro row hr
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hr
  exact entry.1.valid h hex (List.all_eq_true.mp hvalid entry hm)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureIncidenceRows
