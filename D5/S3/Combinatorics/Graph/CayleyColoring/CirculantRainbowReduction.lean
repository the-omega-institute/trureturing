/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Cayley]
   utility: none
   digest: The degree and shift-coloring formulation of generator-based rainbow connectivity. -/

import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowPairs
import D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation

/-! Translation between shift colorings and the original graph predicate. -/

set_option autoImplicit false

namespace CirculantRainbow

open SimpleGraph
open D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation

variable {n : ℕ} [NeZero n]

/-- The canonical coordinate of an inverse class is the lesser residue of its two elements. -/
def signIndex (x : ZMod n) : Fin n :=
  ⟨min x.val (-x).val, (min_le_left _ _).trans_lt (ZMod.val_lt x)⟩

@[simp] theorem signIndex_neg (x : ZMod n) : signIndex (-x) = signIndex x := by
  apply Fin.ext
  simp [signIndex, min_comm]

theorem signIndex_eq_iff (x y : ZMod n) :
    signIndex x = signIndex y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change min x.val (-x).val = min y.val (-y).val at hv
    rcases min_cases x.val (-x).val with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
      rcases min_cases y.val (-y).val with ⟨hy, _⟩ | ⟨hy, _⟩
    · rw [hx, hy] at hv
      exact Or.inl (ZMod.val_injective n hv)
    · rw [hx, hy] at hv
      exact Or.inr (ZMod.val_injective n hv)
    · rw [hx, hy] at hv
      have hxy := ZMod.val_injective n hv
      exact Or.inr (by simpa using congrArg Neg.neg hxy)
    · rw [hx, hy] at hv
      have hxy := ZMod.val_injective n hv
      exact Or.inl (by simpa using congrArg Neg.neg hxy)
  · rintro (rfl | h)
    · rfl
    · rw [h, signIndex_neg]

omit [NeZero n] in
/-- Every vertex has degree equal to the number of generators. -/
theorem exact_degree (S : Finset (ZMod n)) (hz : 0 ∉ S)
    (hs : ∀ x ∈ S, -x ∈ S) (v : ZMod n) :
    ((addCayley (S : Set (ZMod n))).neighborSet v).ncard = S.card := by
  classical
  have adj (u w : ZMod n) : (addCayley (S : Set (ZMod n))).Adj u w ↔ w - u ∈ S :=
    CayleySquare.cayley_adj_iff (S : Set (ZMod n)) hz hs u w
  let e : (addCayley (S : Set (ZMod n))).neighborSet v ≃ {g // g ∈ S} :=
    { toFun := fun w => ⟨w.val - v, (adj v w.val).mp w.property⟩
      invFun := fun g => ⟨g.val + v, (adj v (g.val + v)).mpr (by simp [g.property])⟩
      left_inv := by intro w; apply Subtype.ext; simp
      right_inv := by intro g; apply Subtype.ext; simp }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A coloring of the inverse classes succeeds precisely when it separates a
two-step representation at every missing nonzero shift. -/
theorem generatorBasedRC2_iff_shift_coloring (S : Finset (ZMod n)) (hz : 0 ∉ S)
    (hs : ∀ x ∈ S, -x ∈ S) :
    GeneratorBasedRC2 (S : Set (ZMod n)) ↔
      ∃ k : Fin n → Fin 2, ∀ t : ZMod n, t ≠ 0 → t ∉ S →
        ∃ x ∈ representations S t, k (signIndex x) ≠ k (signIndex (t - x)) := by
  classical
  have adj (u w : ZMod n) : (addCayley (S : Set (ZMod n))).Adj u w ↔ w - u ∈ S :=
    CayleySquare.cayley_adj_iff (S : Set (ZMod n)) hz hs u w
  constructor
  · rintro ⟨c, hsym, hgen, hrainbow⟩
    have hc (x : ZMod n) (hx : x ∈ S) : c 0 x = c 0 (-x) := by
      have h1 := hsym 0 x ((adj 0 x).mpr (by simpa using hx))
      have h2 := hgen (-x) (hs x hx) x 0
      simpa using h1.trans (by simpa using h2)
    let k (i : Fin n) : Fin 2 := c 0 (i.val : ZMod n)
    have hk (x : ZMod n) (hx : x ∈ S) : k (signIndex x) = c 0 x := by
      unfold k signIndex
      rcases min_cases x.val (-x).val with ⟨h, _⟩ | ⟨h, _⟩
      · simp [h]
      · simp [h, ← hc x hx]
    refine ⟨k, ?_⟩
    intro t ht htS
    obtain ⟨x, h0x, hxt, hcolor⟩ := hrainbow 0 t (Ne.symm ht) (by simpa [adj] using htS)
    have hx : x ∈ S := by simpa using (adj 0 x).mp h0x
    have hy : t - x ∈ S := (adj x t).mp hxt
    refine ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, ?_⟩
    rw [hk x hx, hk (t - x) hy]
    have htrans : c x t = c 0 (t - x) := by
      simpa [add_comm] using hgen (t - x) hy x 0
    exact htrans ▸ hcolor
  · rintro ⟨k, hk⟩
    refine ⟨fun u v => k (signIndex (v - u)), ?_, ?_, ?_⟩
    · intro u v _
      change k (signIndex (v - u)) = k (signIndex (u - v))
      rw [show u - v = -(v - u) by abel, signIndex_neg]
    · intro g _ u v
      simp
    · intro u v huv hn
      have ht : v - u ≠ 0 := by simpa [sub_eq_zero] using huv.symm
      obtain ⟨x, hx, hcolor⟩ := hk (v - u) ht (fun h => hn ((adj u v).mpr h))
      obtain ⟨hxS, hyS⟩ := Finset.mem_filter.mp hx
      refine ⟨u + x, (adj u (u + x)).mpr (by simpa using hxS),
        (adj (u + x) v).mpr ?_, ?_⟩
      · rw [show v - (u + x) = v - u - x by abel]
        exact hyS
      · simpa [show v - (u + x) = v - u - x by abel] using hcolor

#print axioms generatorBasedRC2_iff_shift_coloring
#print axioms exact_degree

end CirculantRainbow
