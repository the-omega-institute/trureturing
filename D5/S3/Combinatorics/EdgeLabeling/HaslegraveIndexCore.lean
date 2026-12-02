/- GID: D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore
   generality: G
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed root-walk coefficient vectors bound graph order in terms of the difference index. -/

/-
admission_basis: escape-witness (exists_walk_coefficients)
escape_witness: exists_walk_coefficients
proof_shape: content. Integer walk increments give a bounded signed count for each distinct length.
Direct frozen dependencies: none.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
Finite graph labeling for Haslegrave, arXiv:2104.06959v3, §1 and Question 5.1.
The sum and difference indices minimize over separate integer injections.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore

open Finset
open scoped BigOperators

public noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Distinct edge sums. Both orientations of an edge give the same value. -/
def edgeSums (G : SimpleGraph V) (f : V → ℤ) : Finset ℤ := by
  classical
  exact (univ.filter (fun p : V × V => G.Adj p.1 p.2)).image
    (fun p => f p.1 + f p.2)

/-- Distinct absolute edge differences as natural numbers. -/
def edgeDiffs (G : SimpleGraph V) (f : V → ℤ) : Finset ℕ := by
  classical
  exact (univ.filter (fun p : V × V => G.Adj p.1 p.2)).image
    (fun p => (f p.2 - f p.1).natAbs)

theorem mem_edgeSums (G : SimpleGraph V) (f : V → ℤ) (t : ℤ) :
    t ∈ edgeSums G f ↔ ∃ u v, G.Adj u v ∧ f u + f v = t := by
  classical
  simp [edgeSums, mem_image, mem_filter, Prod.exists]

theorem mem_edgeDiffs (G : SimpleGraph V) (f : V → ℤ) (d : ℕ) :
    d ∈ edgeDiffs G f ↔ ∃ u v, G.Adj u v ∧ (f v - f u).natAbs = d := by
  classical
  simp [edgeDiffs, mem_image, mem_filter, Prod.exists]

private theorem exists_label_count (count : (V → ℤ) → ℕ) :
    ∃ k : ℕ, ∃ f : V → ℤ, Function.Injective f ∧ count f = k := by
  let e := Fintype.equivFin V
  let f : V → ℤ := fun v => (e v).val
  refine ⟨count f, f, ?_, rfl⟩
  intro u v huv
  change ((e u).val : ℤ) = ((e v).val : ℤ) at huv
  exact e.injective (Fin.ext (Int.ofNat_inj.mp huv))

/-- The least number of distinct edge sums over all integer injections. -/
def sumIndex (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_label_count (fun f => (edgeSums G f).card))

/-- The least number of distinct absolute edge differences over all integer injections. -/
def diffIndex (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_label_count (fun f => (edgeDiffs G f).card))

theorem sumIndex_attained (G : SimpleGraph V) :
    ∃ f : V → ℤ, Function.Injective f ∧ (edgeSums G f).card = sumIndex G := by
  classical
  exact Nat.find_spec (exists_label_count (fun f => (edgeSums G f).card))

theorem diffIndex_attained (G : SimpleGraph V) :
    ∃ f : V → ℤ, Function.Injective f ∧ (edgeDiffs G f).card = diffIndex G := by
  classical
  exact Nat.find_spec (exists_label_count (fun f => (edgeDiffs G f).card))

theorem sumIndex_le_card (G : SimpleGraph V) {f : V → ℤ} (hf : Function.Injective f) :
    sumIndex G ≤ (edgeSums G f).card := by
  classical
  exact Nat.find_min' (exists_label_count (fun f => (edgeSums G f).card)) ⟨f, hf, rfl⟩

theorem diffIndex_le_card (G : SimpleGraph V) {f : V → ℤ} (hf : Function.Injective f) :
    diffIndex G ≤ (edgeDiffs G f).card := by
  classical
  exact Nat.find_min' (exists_label_count (fun f => (edgeDiffs G f).card)) ⟨f, hf, rfl⟩

section Restriction

variable {G : SimpleGraph V} {H : SimpleGraph W} (e : G →g H)

theorem edgeSums_subset_of_hom (f : W → ℤ) :
    edgeSums G (f ∘ e) ⊆ edgeSums H f := by
  intro t ht
  obtain ⟨u, v, huv, hsum⟩ := (mem_edgeSums G (f ∘ e) t).mp ht
  exact (mem_edgeSums H f t).mpr ⟨e u, e v, e.map_rel huv, hsum⟩

theorem edgeDiffs_subset_of_hom (f : W → ℤ) :
    edgeDiffs G (f ∘ e) ⊆ edgeDiffs H f := by
  intro d hd
  obtain ⟨u, v, huv, hdiff⟩ := (mem_edgeDiffs G (f ∘ e) d).mp hd
  exact (mem_edgeDiffs H f d).mpr ⟨e u, e v, e.map_rel huv, hdiff⟩

theorem sumIndex_le_of_injective_hom (he : Function.Injective e) :
    sumIndex G ≤ sumIndex H := by
  obtain ⟨f, hf, hmin⟩ := sumIndex_attained H
  rw [← hmin]
  exact (sumIndex_le_card G (hf.comp he)).trans (card_le_card (edgeSums_subset_of_hom e f))

theorem diffIndex_le_of_injective_hom (he : Function.Injective e) :
    diffIndex G ≤ diffIndex H := by
  obtain ⟨f, hf, hmin⟩ := diffIndex_attained H
  rw [← hmin]
  exact (diffIndex_le_card G (hf.comp he)).trans (card_le_card (edgeDiffs_subset_of_hom e f))

end Restriction

/-- The neighbors of a fixed vertex contribute distinct sums to an injective labeling. -/
theorem degree_le_card_edgeSums (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)]
    {f : V → ℤ} (hf : Function.Injective f) : G.degree v ≤ (edgeSums G f).card := by
  classical
  let incidentSums := (G.neighborFinset v).image (fun w => f v + f w)
  have hcard : incidentSums.card = G.degree v :=
    card_image_of_injOn (fun _ _ _ _ h => hf (add_left_cancel h))
  rw [← hcard]
  apply card_le_card
  intro t ht
  obtain ⟨w, hw, hsum⟩ := mem_image.mp ht
  exact (mem_edgeSums G f t).mpr ⟨v, w, (G.mem_neighborFinset v w).mp hw, hsum⟩

theorem degree_le_sumIndex (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v ≤ sumIndex G := by
  obtain ⟨f, hf, hmin⟩ := sumIndex_attained G
  rw [← hmin]
  exact degree_le_card_edgeSums G v hf

/-- Each walk displacement is a signed sum of its difference lengths, with every
coefficient bounded in absolute value by the walk length. -/
theorem exists_walk_coefficients (G : SimpleGraph V) (f : V → ℤ)
    {u v : V} (p : G.Walk u v) :
    ∃ c : ↥(edgeDiffs G f) → ℤ,
      (∀ d, -(p.length : ℤ) ≤ c d ∧ c d ≤ p.length) ∧
      (∑ d, c d * (d.val : ℤ)) = f v - f u := by
  classical
  induction p with
  | nil =>
    exact ⟨fun _ => 0, by simp, by simp⟩
  | @cons u w v huw p ih =>
    obtain ⟨c, hc, hsum⟩ := ih
    let z := f w - f u
    let d : ↥(edgeDiffs G f) :=
      ⟨z.natAbs, (mem_edgeDiffs G f _).mpr ⟨u, w, huw, rfl⟩⟩
    let sign : ℤ := if 0 ≤ z then 1 else -1
    have hsignLo : -1 ≤ sign := by dsimp [sign]; split <;> decide
    have hsignHi : sign ≤ 1 := by dsimp [sign]; split <;> decide
    have hstep : sign * (d.val : ℤ) = z := by
      change sign * (z.natAbs : ℤ) = z
      rw [Int.natCast_natAbs]
      by_cases hz : 0 ≤ z
      · simp [sign, hz, abs_of_nonneg hz]
      · simp [sign, hz, abs_of_nonpos (le_of_not_ge hz)]
    let step : ↥(edgeDiffs G f) → ℤ := fun e => if e = d then sign else 0
    refine ⟨fun e => c e + step e, ?_, ?_⟩
    · intro e
      obtain ⟨hlo, hhi⟩ := hc e
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      by_cases he : e = d
      · simp only [step, ite_eq_left he]
        omega
      · simp only [step, ite_eq_right he]
        omega
    · calc
        (∑ e, (c e + step e) * (e.val : ℤ)) =
            (∑ e, c e * (e.val : ℤ)) + (∑ e, step e * (e.val : ℤ)) := by
          simp only [add_mul, sum_add_distrib]
        _ = (f v - f w) + (f w - f u) := by
          rw [hsum]
          congr 1
          simpa [step, ite_mul, z] using hstep
        _ = f v - f u := by omega

/-- A rooted graph with walks of length at most `R` has at most `(2 * R + 1)^q`
vertices under any injection using `q` distinct absolute edge differences. -/
theorem card_le_pow_of_root_walks (G : SimpleGraph V) {f : V → ℤ} (hf : Function.Injective f)
    (root : V) (R : ℕ) (hwalk : ∀ v, ∃ p : G.Walk root v, p.length ≤ R) :
    Fintype.card V ≤ (2 * R + 1) ^ (edgeDiffs G f).card := by
  classical
  choose p hp using hwalk
  choose c hc hsum using fun v => exists_walk_coefficients G f (p v)
  let encode (v : V) (d : ↥(edgeDiffs G f)) : Fin (2 * R + 1) := by
    obtain ⟨hlo, hhi⟩ := hc v d
    have hlen : ((p v).length : ℤ) ≤ R := Int.ofNat_le.mpr (hp v)
    exact ⟨(c v d + (R : ℤ)).toNat, by omega⟩
  have hencode (v : V) (d : ↥(edgeDiffs G f)) :
      ((encode v d).val : ℤ) = c v d + (R : ℤ) := by
    obtain ⟨hlo, _⟩ := hc v d
    have hlen : ((p v).length : ℤ) ≤ R := Int.ofNat_le.mpr (hp v)
    change ((c v d + (R : ℤ)).toNat : ℤ) = c v d + (R : ℤ)
    omega
  have hinj : Function.Injective encode := by
    intro u v huv
    have hcoeff : c u = c v := by
      funext d
      have hval : ((encode u d).val : ℤ) = ((encode v d).val : ℤ) := by rw [huv]
      rw [hencode, hencode] at hval
      exact add_right_cancel hval
    apply hf
    have hu := hsum u
    rw [hcoeff, hsum v] at hu
    exact (sub_left_inj.mp hu).symm
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective encode hinj

/-- The rooted walk bound also holds at the exact difference index. -/
theorem card_le_pow_diffIndex_of_root_walks (G : SimpleGraph V) (root : V) (R : ℕ)
    (hwalk : ∀ v, ∃ p : G.Walk root v, p.length ≤ R) :
    Fintype.card V ≤ (2 * R + 1) ^ diffIndex G := by
  obtain ⟨f, hf, hmin⟩ := diffIndex_attained G
  rw [← hmin]
  exact card_le_pow_of_root_walks G hf root R hwalk

end
end D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore
