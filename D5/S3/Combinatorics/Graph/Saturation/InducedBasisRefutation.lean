/- GID: D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.claim; result=D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.result; claim=D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.claim
   digest: An induced maximal triangle-free pair refutes the finite induced basis conjecture. -/
import D5.S3.Combinatorics.Graph.Saturation.ClebschSequenceSeparation
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! Conjecture 5.2 of Łuczak, Polcyn and Reiher, arXiv:2406.10745v1,
page 37. The vertex labels 5,...,12 mean a,u,b,v,c,w,x,y. The positive
graph is the Vega graph Υ₂⁰⁰ of Section 4; the proof of its sequence
property uses integer neighborhood weights directly. -/

namespace D5.S3.Combinatorics.Graph.Saturation.InducedBasisRefutation

open Finset SimpleGraph
open ClebschSequenceSeparation

universe u

/-- The original event, with an arbitrary finite family of arbitrary finite
vertex carriers chosen before every finite ambient graph. -/
def claim : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (V : ι → Type u)
    (_ : ∀ i, Finite (V i)) (F : ∀ i, SimpleGraph (V i)),
    ∀ (W : Type u) (_ : Finite W) (G : SimpleGraph W),
      2 ≤ Nat.card W → Maximal (fun H : SimpleGraph W => H.CliqueFree 3) G →
        (HasD G 4 ↔ ∀ i, ¬ Nonempty (F i ↪g G))

private abbrev Vertex (n : ℕ) := ULift.{u} (Fin n)

private def edges : Finset (ℕ × ℕ) :=
  {(0, 2), (0, 3), (1, 3), (1, 4), (2, 4),
   (5, 8), (8, 9), (9, 6), (6, 7), (7, 10), (10, 5),
   (0, 5), (0, 6), (1, 5), (1, 6), (2, 7), (2, 8),
   (3, 7), (3, 8), (4, 9), (4, 10),
   (11, 12), (11, 5), (11, 7), (11, 9), (12, 6), (12, 8), (12, 10)}

private def K : SimpleGraph (Vertex.{u} 13) where
  Adj a b := a.down ≠ b.down ∧
    ((a.down.val, b.down.val) ∈ edges ∨ (b.down.val, a.down.val) ∈ edges)
  symm := ⟨by intro a b h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

private instance : DecidableRel K.{u}.Adj := fun a b =>
  inferInstanceAs (Decidable (a.down ≠ b.down ∧
    ((a.down.val, b.down.val) ∈ edges ∨ (b.down.val, a.down.val) ∈ edges)))

private def inclusion : Vertex.{u} 11 ↪ Vertex.{u} 13 where
  toFun a := ⟨⟨a.down.val, by omega⟩⟩
  inj' := by
    intro a b h
    apply ULift.ext
    apply Fin.ext
    exact congrArg (fun z : Vertex.{u} 13 => z.down.val) h

private def G : SimpleGraph (Vertex.{u} 11) := K.{u}.comap inclusion.{u}

private instance : DecidableRel G.{u}.Adj := fun a b =>
  inferInstanceAs (Decidable (K.{u}.Adj (inclusion.{u} a) (inclusion.{u} b)))

private def inducedInclusion : G.{u} ↪g K.{u} where
  toEmbedding := inclusion.{u}
  map_rel_iff' := Iff.rfl

private theorem maximal_of_data {V : Type*} (A : SimpleGraph V)
    (htri : ∀ a b c, A.Adj a b → A.Adj b c → ¬ A.Adj a c)
    (hcommon : ∀ a b, a ≠ b → ¬ A.Adj a b → ∃ c, A.Adj a c ∧ A.Adj b c) :
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) A := by
  classical
  constructor
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact htri a b c hab hbc hac
  · intro H hH hle a b hab
    by_contra hmissing
    obtain ⟨c, hac, hbc⟩ := hcommon a b hab.ne hmissing
    exact hH {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hle hac, hle hbc⟩)

private theorem maximalG : Maximal (fun H : SimpleGraph (Vertex.{u} 11) => H.CliqueFree 3) G :=
  maximal_of_data G (by decide) (by decide)

private theorem maximalK : Maximal (fun H : SimpleGraph (Vertex.{u} 13) => H.CliqueFree 3) K :=
  maximal_of_data K (by decide) (by decide)

private def badSequence (i : Fin (3 * 2)) : Vertex.{u} 11 :=
  ⟨![5, 8, 9, 6, 7, 10] i⟩

private theorem not_hasD_G : ¬ HasD G.{u} 4 := by
  intro h
  unfold HasD at h
  rw [Subsingleton.elim (Classical.decRel G.Adj) (inferInstance : DecidableRel G.Adj)] at h
  obtain ⟨y, hy⟩ := h 2 (by decide) (by decide) badSequence
  have hc : ∀ y : Vertex.{u} 11,
      (univ.filter fun i => G.{u}.Adj y (badSequence.{u} i)).card = 2 := by decide
  rw [hc] at hy
  omega

private def weight (v : Vertex.{u} 13) : ℕ :=
  ![1, 3, 3, 1, 3, 4, 4, 4, 4, 3, 3, 1, 1] v.down

private theorem weight_total : ∑ v : Vertex.{u} 13, weight v = 35 := by decide

private theorem neighborhood_weight : ∀ z : Vertex.{u} 13,
    (∑ v ∈ univ.filter (fun v => K.Adj v z), weight v) = 12 := by decide

private theorem weighted_positions {V : Type*} [Fintype V]
    (A : SimpleGraph V) [DecidableRel A.Adj] (w : V → ℕ) (W d : ℕ)
    (htotal : ∑ v, w v = W)
    (hlocal : ∀ z, (∑ v ∈ univ.filter (fun v => A.Adj v z), w v) = d)
    (hgap : W < 3 * d) (j : ℕ) (hj : 1 ≤ j) (s : Fin (3 * j) → V) :
    ∃ y, j + 1 ≤ (univ.filter fun i => A.Adj y (s i)).card := by
  classical
  by_contra! hbad
  have hbound : ∀ y, (univ.filter fun i => A.Adj y (s i)).card ≤ j := by
    intro y
    have := hbad y
    omega
  have hid : (∑ y, w y * (univ.filter fun i => A.Adj y (s i)).card) = (3 * j) * d := by
    calc
      _ = ∑ y, ∑ i : Fin (3 * j), if A.Adj y (s i) then w y else 0 := by
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        simp [Nat.mul_comm]
      _ = ∑ i : Fin (3 * j), ∑ y, if A.Adj y (s i) then w y else 0 := sum_comm
      _ = ∑ i : Fin (3 * j), d := by
        apply sum_congr rfl
        intro i _
        simpa only [sum_filter] using hlocal (s i)
      _ = (3 * j) * d := by simp
  have hupper : (∑ y, w y * (univ.filter fun i => A.Adj y (s i)).card) ≤ W * j := by
    calc
      _ ≤ ∑ y, w y * j := sum_le_sum fun y _ => Nat.mul_le_mul_left _ (hbound y)
      _ = W * j := by rw [← sum_mul, htotal]
  have hstrict := Nat.mul_lt_mul_of_pos_right hgap (by omega : 0 < j)
  nlinarith

private theorem hasD_K : HasD K.{u} 4 := by
  unfold HasD
  rw [Subsingleton.elim (Classical.decRel K.Adj) (inferInstance : DecidableRel K.Adj)]
  intro j hj _ s
  exact weighted_positions K weight 35 12 weight_total neighborhood_weight (by decide) j hj s

/-- The literal negation of the entire finite induced-basis conjecture. -/
theorem result : ¬ claim.{u} := by
  rintro ⟨ι, hι, V, hV, F, hfamily⟩
  have hk := hfamily (Vertex.{u} 13) inferInstance K
    (by simp [Nat.card_eq_fintype_card]) maximalK
  have hg := hfamily (Vertex.{u} 11) inferInstance G
    (by simp [Nat.card_eq_fintype_card]) maximalG
  apply not_hasD_G
  apply hg.mpr
  intro i hi
  obtain ⟨e⟩ := hi
  exact hk.mp hasD_K i ⟨inducedInclusion.comp e⟩

end D5.S3.Combinatorics.Graph.Saturation.InducedBasisRefutation
