/- GID: D5/S3/Geometry/AngularReadouts/BicliqueSupportWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueSupportWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Typed support tables compute the normalized witness polynomial and decide feasibility for complete bipartite gap windows. Three heterogeneous edges separate two assignments with identical residue support. -/
import D5.S3.Geometry.AngularReadouts.BicliqueSupportSum
import D5.S3.Geometry.AngularReadouts.GapStarEdges
import D5.S3.Geometry.AngularReadouts.UnitBicliqueWindows

namespace D5.S3.Geometry.AngularReadouts.BicliqueSupportWindows
open MixedStarGaps StarQuotientWeights UnitBicliqueWindows GapStarEdges
open EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {m n k : ℕ} {R : Type} [CommSemiring R]

abbrev Labels (m n : ℕ) := Fin m → Fin n → Names

def nameAt (g : Labels m n) : Vertex m n × Vertex m n → Names
  | (.inl i,.inr j) => g i j
  | _ => (none,none)

def windows (g : Labels m n) := GapStarEdges.rows (edges m n) (nameAt g)

theorem valid (g : Labels m n) (c : Vertex m n → Fin 9) :
    (∀ q ∈ windows g, passes c q) ↔ ∀ i j, permits (g i j) (c (.inl i)) (c (.inr j)) := by
  unfold windows
  rw [rows_exact]
  simp [edges,nameAt]

def Factors (g : Labels m n) (tag : Fin m → Fin 9 → Fin k) (ok : Fin k → Fin n → Fin 9 → Bool) :=
  ∀ i x j y, ok (tag i x) j y = true ↔ permits (g i j) x y

open scoped Classical in
theorem native (g : Labels m n) (tag : Fin m → Fin 9 → Fin k) (ok : Fin k → Fin n → Fin 9 → Bool)
    (fact : Factors g tag ok) (w : Fin m → Fin 9 → R) (v : Fin n → Fin 9 → R) :
    BicliqueSupportSum.compute tag ok w v =
      ∑ c : Original (windows g), (∏ i, w i (c.val (.inl i))) * ∏ j, v j (c.val (.inr j)) := by
  let W (c : Vertex m n → Fin 9) := (∏ i, w i (c (.inl i))) * ∏ j, v j (c (.inr j))
  let f (a : Fin m → Fin 9) (b : Fin n → Fin 9) :=
    if ∀ i j, ok (tag i (a i)) j (b j) = true then (∏ i, w i (a i)) * ∏ j, v j (b j) else 0
  calc
    _ = ∑ a, ∑ b, f a b := by
      rw [BicliqueSupportSum.weighted]
    _ = _ := split_sides f
    _ = ∑ c, if ∀ q ∈ windows g, passes c q then W c else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      unfold Factors at fact
      simp only [f,W,Function.comp_apply,valid,fact]
    _ = _ := select_witnesses (windows g) W

theorem native_count (g : Labels m n) (tag : Fin m → Fin 9 → Fin k) (ok : Fin k → Fin n → Fin 9 → Bool)
    (fact : Factors g tag ok) :
    0 < BicliqueSupportSum.compute tag ok (fun _ _ => (1:ℕ)) (fun _ _ => 1) ↔
      feasible (n:=3*((GapStarEdges.spokes (edges m n)).map ends).length)
        (fun i => GapStarEdges.mask (edges m n) (nameAt g) i.val)
        (compile threeSlot ((GapStarEdges.spokes (edges m n)).map ends)) := by
  classical
  rw [MixedStarGaps.native,native g tag ok fact]
  simp only [Finset.prod_const_one,mul_one,← Fintype.card_eq_sum_ones,Fintype.card_pos_iff]
  exact ⟨fun ⟨c⟩ => ⟨c.val,c.property⟩,fun ⟨c,h⟩ => ⟨⟨c,h⟩⟩⟩

theorem column_factors (p : Fin n → Names) :
    Factors (m:=m) (fun _ j => p j) (fun _ x => x) (fun t j y => decide (permits (p j) t y)) := by
  intro i x j y
  simp

def collisionEdges : Labels 3 1 := fun i _ =>
  (if i=0 then some StarCutWords.zero else some StarCutWords.unit, some StarCutWords.zero)

/-- Forgetting which leaf supplied each residue loses feasibility on these three physical edges. -/
theorem raw_support_collision :
    let first : Fin 3 → Fin 9 := ![1,0,2]
    let second : Fin 3 → Fin 9 := ![0,1,2]
    BicliqueSupportSum.support (fun _ x => x) first 0 = BicliqueSupportSum.support (fun _ x => x) second 0 ∧
    (∃ b : Fin 1 → Fin 9, ∀ q ∈ windows collisionEdges, passes (Sum.elim first b) q) ∧
    ¬ (∃ b : Fin 1 → Fin 9, ∀ q ∈ windows collisionEdges, passes (Sum.elim second b) q) := by
  dsimp only
  simp only [valid,Sum.elim_inl,Sum.elim_inr]
  refine ⟨by decide,⟨fun _ => 1,by decide⟩,?_⟩
  intro ⟨b,h⟩
  have impossible : ∀ y : Fin 9, ¬ ∀ i, permits (collisionEdges i 0) ((![0,1,2] : Fin 3 → Fin 9) i) y := by decide
  exact impossible (b 0) (fun i => h i 0)

end D5.S3.Geometry.AngularReadouts.BicliqueSupportWindows
