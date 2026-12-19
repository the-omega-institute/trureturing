/- GID: D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.claim; result=D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.result; claim=D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.claim
   digest: Every admissible complement choice on one six-element lattice violates the symmetric-difference Jaccard triangle inequality. -/

/-
admission_basis: open-problem-resolution (#43787; Refuted)
proof_shape: result: content
escape_witness: The finite certificate `integer_certificate` finds a strict reverse triangle
for every fixed-point-free table of atom complements. The classification of all admissible
choices and the reduction of the real distances to the certified numerators make this a live
step in the refutation.
Direct frozen dependency:
D5/S3/Combinatorics/Lattices/BadicaJaccardArbitraryLattices.IsSubmodular
(owner statement_id sha256:be52058358d4cc7b920ff254cfa3f7d8ec3143c3047c0a24605057060c415587).
proof_shape: ComplementChoice: bind-only; consumers: Admissible, differenceAt, claim
proof_shape: Admissible: bind-only; consumers: claim, Six.admissible_iff
proof_shape: SectionallyComplemented: bind-only; consumers: claim, Six.sectionally_complemented
proof_shape: differenceAt: bind-only; consumers: symmDiffAt, UpperBoundIndependent
proof_shape: symmDiffAt: bind-only; consumers: distanceAt, Six.numerator
proof_shape: distanceAt: bind-only; consumers: claim, Six.distance
proof_shape: UpperBoundIndependent: bind-only; consumers: claim, Six.difference_independent
proof_shape: claim: bind-only; consumer: result
-/

import D5.S3.Combinatorics.Lattices.BadicaJaccardArbitraryLattices
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Bădică–Bădică, Section 8 item 3

A sectionally complemented lattice with four atoms refutes the triangle inequality
for the real-valued symmetric-difference Jaccard formula, for every valid choice.
-/

namespace D5.S3.Combinatorics.Lattices.BadicaSymmetricDifferenceRefutation

open D5.S3.Combinatorics.Lattices.BadicaJaccardArbitraryLattices (IsSubmodular)

section PublishedFormula

variable {L : Type*} [Lattice L] [OrderBot L]

/-- A choice for each element of each principal interval from bottom. -/
abbrev ComplementChoice (L : Type*) [LE L] :=
  (a u : L) → a ≤ u → L

/-- The complement belongs to the interval and has its bottom meet and upper join. -/
def Admissible (choose : ComplementChoice L) : Prop :=
  ∀ (a u : L) (h : a ≤ u),
    choose a u h ≤ u ∧ a ⊓ choose a u h = ⊥ ∧ a ⊔ choose a u h = u

/-- Every principal interval from bottom is complemented. -/
def SectionallyComplemented (L : Type*) [Lattice L] [OrderBot L] : Prop :=
  ∀ a u : L, a ≤ u → ∃ b : L, b ≤ u ∧ a ⊓ b = ⊥ ∧ a ⊔ b = u

/-- The first half of Eq. (41). -/
def differenceAt (choose : ComplementChoice L) (a b u : L) (h : a ⊔ b ≤ u) : L :=
  a ⊓ choose b u (le_sup_right.trans h)

/-- The second half of Eq. (41). -/
def symmDiffAt (choose : ComplementChoice L) (a b u : L) (h : a ⊔ b ≤ u) : L :=
  differenceAt choose a b u h ⊔ differenceAt choose b a u (sup_comm a b ▸ h)

/-- Eq. (42), including its bottom case. -/
noncomputable def distanceAt [DecidableEq L] (choose : ComplementChoice L)
    (f : L → ℝ) (a b u : L) (h : a ⊔ b ≤ u) : ℝ :=
  if a = ⊥ ∧ b = ⊥ then 0 else f (symmDiffAt choose a b u h) / f (a ⊔ b)

/-- Eq. (38) for a chosen family of complements. -/
def UpperBoundIndependent (choose : ComplementChoice L) : Prop :=
  ∀ (a b u v : L) (hu : a ⊔ b ≤ u) (hv : a ⊔ b ≤ v),
    differenceAt choose a b u hu = differenceAt choose a b v hv

end PublishedFormula

/-- Existential-choice extension of Theorem 3 on bounded lattices.
Whenever a valid bound-independent assignment exists, some such assignment satisfies every triangle. -/
def claim : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [DecidableEq L] (f : L → ℝ),
    SectionallyComplemented L →
    (∀ x, 0 ≤ f x) →
    (∀ x, x ≠ ⊥ → 0 < f x) →
    Monotone f → IsSubmodular f → f ⊥ = 0 →
    (∃ choose : ComplementChoice L, Admissible choose ∧ UpperBoundIndependent choose) →
    ∃ choose : ComplementChoice L, Admissible choose ∧ UpperBoundIndependent choose ∧
      ∀ (a b c u v w : L) (hab : a ⊔ b ≤ u) (hbc : b ⊔ c ≤ v) (hac : a ⊔ c ≤ w),
        distanceAt choose f a c w hac ≤
          distanceAt choose f a b u hab + distanceAt choose f b c v hbc

private inductive Atom where
  | a4 | a5 | a6 | a7
  deriving DecidableEq

private instance : Fintype Atom :=
  ⟨{.a4, .a5, .a6, .a7}, by intro a; cases a <;> decide⟩

private inductive Six where
  | bot
  | atom (a : Atom)
  | top
  deriving DecidableEq

private instance : Fintype Six :=
  ⟨{.bot, .atom .a4, .atom .a5, .atom .a6, .atom .a7, .top},
    by rintro (_ | (_ | _ | _ | _) | _) <;> decide⟩

namespace Six

private def le : Six → Six → Prop
  | .bot, _ | _, .top => True
  | .atom a, .atom b => a = b
  | _, _ => False

private instance (a b : Six) : Decidable (le a b) := by
  cases a <;> cases b <;> unfold le <;> infer_instance

private def join : Six → Six → Six
  | .top, _ | _, .top => .top
  | .bot, b => b
  | a, .bot => a
  | .atom a, .atom b => if a = b then .atom a else .top

private def meet : Six → Six → Six
  | .bot, _ | _, .bot => .bot
  | .top, b => b
  | a, .top => a
  | .atom a, .atom b => if a = b then .atom a else .bot

private instance : Lattice Six where
  le := le
  le_refl := show ∀ a, le a a from by decide
  le_trans := show ∀ a b c, le a b → le b c → le a c from by decide
  le_antisymm := show ∀ a b, le a b → le b a → a = b from by decide
  sup := join
  inf := meet
  le_sup_left := show ∀ a b, le a (join a b) from by decide
  le_sup_right := show ∀ a b, le b (join a b) from by decide
  sup_le := show ∀ a b c, le a c → le b c → le (join a b) c from by decide
  inf_le_left := show ∀ a b, le (meet a b) a from by decide
  inf_le_right := show ∀ a b, le (meet a b) b from by decide
  le_inf := show ∀ a b c, le a b → le a c → le a (meet b c) from by decide

private instance : BoundedOrder Six where
  top := .top
  bot := .bot
  le_top := show ∀ a, le a .top from by decide
  bot_le := show ∀ a, le .bot a from by decide

private instance (a b : Six) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (le a b))

private theorem join_atoms {a b : Atom} (h : a ≠ b) :
    atom a ⊔ atom b = ⊤ := by
  change (if a = b then atom a else top) = top
  exact ite_eq_right h

private def weight : Six → ℕ
  | .bot => 0
  | .atom .a4 => 4
  | .atom .a5 => 5
  | .atom .a6 => 6
  | .atom .a7 => 7
  | .top => 8

private noncomputable def valuation (a : Six) : ℝ := weight a

private theorem valuation_zero : valuation ⊥ = 0 := by
  change ((0 : ℕ) : ℝ) = 0
  norm_num

private theorem valuation_positive {a : Six} (h : a ≠ ⊥) : 0 < valuation a := by
  have hn := (show ∀ a : Six, a ≠ ⊥ → 0 < weight a from by decide) a h
  change 0 < (weight a : ℝ)
  exact_mod_cast hn

private theorem valuation_nonnegative (a : Six) : 0 ≤ valuation a := by
  exact Nat.cast_nonneg _

private theorem valuation_strictMono : StrictMono valuation := by
  intro a b h
  have hn := (show ∀ a b : Six, a ≤ b → a ≠ b → weight a < weight b from by decide)
    a b h.le h.ne
  change (weight a : ℝ) < (weight b : ℝ)
  exact_mod_cast hn

private theorem valuation_submodular : IsSubmodular valuation := by
  intro a b
  have hn := (show ∀ a b : Six,
    weight (a ⊔ b) + weight (a ⊓ b) ≤ weight a + weight b from by decide) a b
  change (weight (a ⊔ b) : ℝ) + (weight (a ⊓ b) : ℝ) ≤ (weight a : ℝ) + (weight b : ℝ)
  exact_mod_cast hn

/-- Each fixed-point-free atom map determines every complement in a principal interval. -/
private def chooseFrom (g : Atom → Atom) : ComplementChoice Six
  | .bot, u, _ => u
  | .atom a, .top, _ => .atom (g a)
  | _, _, _ => .bot

private theorem chooseFrom_admissible {g : Atom → Atom} (hg : ∀ a, g a ≠ a) :
    Admissible (chooseFrom g) := by
  intro a u h
  cases a with
  | bot =>
    change u ≤ u ∧ (⊥ : Six) ⊓ u = ⊥ ∧ (⊥ : Six) ⊔ u = u
    simp
  | top =>
    have hu : u = ⊤ := le_antisymm le_top h
    subst u
    change (⊥ : Six) ≤ ⊤ ∧ (⊤ : Six) ⊓ ⊥ = ⊥ ∧ (⊤ : Six) ⊔ ⊥ = ⊤
    simp
  | atom a =>
    cases u with
    | bot => cases h
    | atom b =>
      change a = b at h
      subst b
      change (⊥ : Six) ≤ atom a ∧ atom a ⊓ ⊥ = ⊥ ∧ atom a ⊔ ⊥ = atom a
      simp
    | top =>
      change atom (g a) ≤ ⊤ ∧ atom a ⊓ atom (g a) = ⊥ ∧ atom a ⊔ atom (g a) = ⊤
      refine ⟨le_top, ?_, join_atoms (Ne.symm (hg a))⟩
      change (if a = g a then atom a else bot) = bot
      exact ite_eq_right (Ne.symm (hg a))

private def atomMapOf (choose : ComplementChoice Six) (a : Atom) : Atom :=
  match choose (atom a) ⊤ le_top with
  | atom b => b
  | _ => a

private theorem atom_complement_at_top :
    ∀ (a : Atom) (b : Six), atom a ⊓ b = ⊥ → atom a ⊔ b = ⊤ →
      ∃ c : Atom, b = atom c ∧ c ≠ a := by
  decide

/-- The choices in all other sections are forced by the meet and join laws. -/
private theorem admissible_iff (choose : ComplementChoice Six) :
    Admissible choose ↔ ∃ g : Atom → Atom, (∀ a, g a ≠ a) ∧ choose = chooseFrom g := by
  constructor
  · intro hc
    have ha (a : Atom) : choose (atom a) ⊤ le_top = atom (atomMapOf choose a) ∧
        atomMapOf choose a ≠ a := by
      have laws := hc (atom a) ⊤ le_top
      obtain ⟨b, heq, hne⟩ := atom_complement_at_top a _ laws.2.1 laws.2.2
      simp [atomMapOf, heq, hne]
    refine ⟨atomMapOf choose, fun a => (ha a).2, ?_⟩
    funext a u h
    have hcomp := hc a u h
    cases a with
    | bot =>
      change choose ⊥ u h = u
      exact (bot_sup_eq _).symm.trans hcomp.2.2
    | top =>
      have hu : u = ⊤ := le_antisymm le_top h
      subst u
      change choose ⊤ ⊤ h = ⊥
      exact (top_inf_eq _).symm.trans hcomp.2.1
    | atom a =>
      cases u with
      | bot => cases h
      | atom b =>
        change a = b at h
        subst b
        change choose (atom a) (atom a) le_rfl = ⊥
        exact (inf_of_le_right hcomp.1).symm.trans hcomp.2.1
      | top =>
        exact (ha a).1
  · rintro ⟨g, hg, rfl⟩
    exact chooseFrom_admissible hg

/-- Eq. (38) on the six-element lattice, for every admissible choice. -/
private theorem difference_independent {choose : ComplementChoice Six} (hc : Admissible choose) :
    UpperBoundIndependent choose := by
  intro a b u v hu hv
  by_cases ha : a = ⊥
  · subst a
    simp [differenceAt]
  by_cases hb : b = ⊥
  · subst b
    have cu : choose ⊥ u (le_sup_right.trans hu) = u := by
      simpa only [bot_sup_eq] using (hc ⊥ u (le_sup_right.trans hu)).2.2
    have cv : choose ⊥ v (le_sup_right.trans hv) = v := by
      simpa only [bot_sup_eq] using (hc ⊥ v (le_sup_right.trans hv)).2.2
    unfold differenceAt
    rw [cu, cv, inf_of_le_left (le_sup_left.trans hu), inf_of_le_left (le_sup_left.trans hv)]
  by_cases hab : a = b
  · subst b
    exact (hc a u _).2.1.trans (hc a v _).2.1.symm
  have ht : a ⊔ b = ⊤ :=
    (show ∀ a b : Six, a ≠ ⊥ → b ≠ ⊥ → a ≠ b → a ⊔ b = ⊤ from by decide)
      a b ha hb hab
  have eu : u = ⊤ := le_antisymm le_top (ht ▸ hu)
  have ev : v = ⊤ := le_antisymm le_top (ht ▸ hv)
  subst u
  subst v
  rfl

private theorem symmDiff_independent {choose : ComplementChoice Six} (hc : Admissible choose)
    (a b u v : Six) (hu : a ⊔ b ≤ u) (hv : a ⊔ b ≤ v) :
    symmDiffAt choose a b u hu = symmDiffAt choose a b v hv := by
  unfold symmDiffAt
  rw [difference_independent hc a b u v, difference_independent hc b a u v]

private def involution : Atom → Atom
  | .a4 => .a5
  | .a5 => .a4
  | .a6 => .a7
  | .a7 => .a6

private theorem involution_fixed_point_free : ∀ a, involution a ≠ a := by decide

private theorem involution_admissible : Admissible (chooseFrom involution) :=
  chooseFrom_admissible involution_fixed_point_free

private theorem sectionally_complemented : SectionallyComplemented Six := by
  intro a u h
  exact ⟨chooseFrom involution a u h, involution_admissible a u h⟩

/-- Eq. (42) in this bounded lattice, using top as ambient bound. -/
private noncomputable def distance (choose : ComplementChoice Six) (a b : Six) : ℝ :=
  distanceAt choose valuation a b ⊤ le_top

private theorem distance_independent {choose : ComplementChoice Six} (hc : Admissible choose)
    (a b u v : Six) (hu : a ⊔ b ≤ u) (hv : a ⊔ b ≤ v) :
    distanceAt choose valuation a b u hu = distanceAt choose valuation a b v hv := by
  unfold distanceAt
  rw [symmDiff_independent hc a b u v]

/-- The natural-number numerator of Eq. (42) with top as ambient bound. -/
private def numerator (g : Atom → Atom) (a b : Atom) : ℕ :=
  weight (symmDiffAt (chooseFrom g) (atom a) (atom b) ⊤ le_top)

private theorem distance_atoms (g : Atom → Atom) {a b : Atom} (h : a ≠ b) :
    distance (chooseFrom g) (atom a) (atom b) = (numerator g a b : ℝ) / (8 : ℕ) := by
  unfold distance distanceAt
  rw [ite_eq_right (fun hbot => Six.noConfusion hbot.1), join_atoms h]
  rfl

/-- The table of values of an atom map, in increasing order of atom weight. -/
private def fromTable (table : Atom × Atom × Atom × Atom) : Atom → Atom
  | .a4 => table.1
  | .a5 => table.2.1
  | .a6 => table.2.2.1
  | .a7 => table.2.2.2

private def toTable (g : Atom → Atom) : Atom × Atom × Atom × Atom :=
  (g .a4, g .a5, g .a6, g .a7)

private theorem fromTable_toTable (g : Atom → Atom) : fromTable (toTable g) = g := by
  funext a
  cases a <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem integer_certificate :
    ∀ table : Atom × Atom × Atom × Atom,
      (∀ a, fromTable table a ≠ a) →
      ∃ a b c : Atom, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        numerator (fromTable table) a b + numerator (fromTable table) b c <
          numerator (fromTable table) a c := by
  decide

/-- For every admissible choice there is a strict reverse triangle on three distinct atoms. -/
private theorem no_admissible_choice_restores_triangles {choose : ComplementChoice Six}
    (hc : Admissible choose) :
    ∃ a b c : Atom, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      distance choose (atom a) (atom b) + distance choose (atom b) (atom c) <
        distance choose (atom a) (atom c) := by
  obtain ⟨g, hg, rfl⟩ := (admissible_iff choose).mp hc
  obtain ⟨a, b, c, hab, hbc, hac, hlt⟩ :=
    integer_certificate (toTable g) (fromTable_toTable g ▸ hg)
  rw [fromTable_toTable] at hlt
  refine ⟨a, b, c, hab, hbc, hac, ?_⟩
  rw [distance_atoms g hab, distance_atoms g hbc, distance_atoms g hac, ← add_div]
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < (8 : ℕ))).2
  exact_mod_cast hlt

/-- The same three atoms witness failure for every allowed ambient bound on each edge. -/
private theorem reverse_triangle_at_any_bounds {choose : ComplementChoice Six}
    (hc : Admissible choose) :
    ∃ a b c : Atom, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∀ (u v w : Six) (hab : atom a ⊔ atom b ≤ u) (hbc : atom b ⊔ atom c ≤ v)
        (hac : atom a ⊔ atom c ≤ w),
        distanceAt choose valuation (atom a) (atom b) u hab +
          distanceAt choose valuation (atom b) (atom c) v hbc <
          distanceAt choose valuation (atom a) (atom c) w hac := by
  obtain ⟨a, b, c, hab, hbc, hac, hreverse⟩ := no_admissible_choice_restores_triangles hc
  refine ⟨a, b, c, hab, hbc, hac, ?_⟩
  intro u v w hu hv hw
  rw [distance_independent hc (atom a) (atom b) u ⊤ hu le_top,
    distance_independent hc (atom b) (atom c) v ⊤ hv le_top,
    distance_independent hc (atom a) (atom c) w ⊤ hw le_top]
  exact hreverse

end Six

/-- The six-element lattice admits valid choices, and every one fails a triangle. -/
theorem result : ¬ claim := by
  intro extension
  have admissible := Six.involution_admissible
  obtain ⟨choose, hc, _, triangle⟩ := extension Six Six.valuation
    Six.sectionally_complemented Six.valuation_nonnegative
    (fun _ => Six.valuation_positive) Six.valuation_strictMono.monotone
    Six.valuation_submodular Six.valuation_zero
    ⟨Six.chooseFrom Six.involution, admissible, Six.difference_independent admissible⟩
  obtain ⟨a, b, c, _, _, _, reverse⟩ := Six.reverse_triangle_at_any_bounds hc
  exact (not_le_of_gt (reverse ⊤ ⊤ ⊤ le_top le_top le_top))
    (triangle (Six.atom a) (Six.atom b) (Six.atom c) ⊤ ⊤ ⊤ le_top le_top le_top)

end D5.S3.Combinatorics.Lattices.BadicaSymmetricDifferenceRefutation
