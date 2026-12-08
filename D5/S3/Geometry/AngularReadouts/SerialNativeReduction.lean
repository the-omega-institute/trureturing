/- GID: D5/S3/Geometry/AngularReadouts/SerialNativeReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialNativeReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native serial instance of a three-literal formula has exactly the stated multiple of its model count. Sign-orbit weights on the original vertices admit ordinary per-slot substitutions. -/
import D5.S3.Geometry.AngularReadouts.SerialExpandedGraph
import D5.S3.Geometry.AngularReadouts.UniformBoardProjection

namespace D5.S3.Geometry.AngularReadouts.SerialNativeReduction
open UnitBicliqueWindows BicliqueSupportWindows BicliqueUnlistedSAT ThreeLiteralWireContraction
open SerialExpandedGraph SerialSlotReadout SerialEdgeWindows SerialEdgeFibers CanonicalGatePaths UniformEdgePathFibers
open GapStarEdges IntervalSlotReader FreeSlotPolynomial StarQuotientWeights MvPolynomial
set_option autoImplicit false
variable {m n : ℕ} {R : Type} [CommSemiring R]

def row (g : Labels m n) (e : Fin (m*n)) := let ij := finProdFinEquiv.symm e; g ij.1 ij.2
def lhs (e : Fin (m*n)) : Vertex m n := .inl (finProdFinEquiv.symm e).1
def rhs (e : Fin (m*n)) : Vertex m n := .inr (finProdFinEquiv.symm e).2

abbrev L (m n : ℕ) := side (@lhs m n) rhs false
abbrev U (m n : ℕ) := side (@lhs m n) rhs true

theorem coverage (hm : 0<m) (hn : 0<n) : Covered (L m n) (U m n) := by
  apply covered
  rintro (i|j)
  · exact ⟨finProdFinEquiv (i,⟨0,hn⟩),Or.inl (by simp [lhs])⟩
  · exact ⟨finProdFinEquiv (⟨0,hm⟩,j),Or.inr (by simp [rhs])⟩

def wide (w : Vertex m n → Fin 5 → R) : Big (Vertex m n) (m*n) → Fin 5 → R
  | .inl v,o => w v o
  | .inr _,_ => 1

def maskFor (g : Labels m n) := mask (labels (row g))
def checks (m n : ℕ) := SerialEdgeWindows.windows (L m n) (U m n)
def slots (g : Labels m n) (hm : 0<m) (hn : 0<n) (w : Vertex m n → Fin 5 → R)
    (i : Fin (6*(m*n*5))) (s : Name) :=
  slotWeight (maskFor g i) (readout (L m n) (U m n) (coverage hm hn) (wide w) i) s

open scoped Classical in
private theorem table (g : Labels m n) (c : Vertex m n → Z) :
    (∏ i : Fin (m*n), Nat.card (SerialPaddedCell.Cell (row g i) (c (rhs i)-c (lhs i)))) =
      if ∀ q ∈ BicliqueSupportWindows.windows g, MixedStarGaps.passes c q then 2^doubled (row g) else 0 := by
  classical
  have ok : passesBoard (row g) lhs rhs c ↔ ∀ q ∈ BicliqueSupportWindows.windows g, MixedStarGaps.passes c q := by
    rw [valid]
    constructor
    · intro ok i j
      simpa [lhs,rhs,row] using ok (finProdFinEquiv (i,j))
    · intro ok e
      exact ok _ _
  have count := board (row g) lhs rhs 1 c
  rw [Nat.card_pi,if_congr ok rfl rfl] at count
  rw [← count]
  exact Finset.prod_congr rfl (fun i _ => (SerialPaddedCell.count ..).trans (local_count _ 1 _ _).symm)

open scoped Classical in
private theorem aggregate (g : Labels m n) (W : (Vertex m n → Z) → R) :
    (∑ x : Data (labels (row g)) (L m n) (U m n), W (x.1 ∘ Sum.inl)) =
      (2:R)^doubled (row g) * ∑ c : Original (BicliqueSupportWindows.windows g), W c.val := by
  classical
  have expansion := contracted (row g) lhs rhs W
  refine (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)).trans (expansion.trans ?_)
  rw [Finset.mul_sum]
  trans ∑ c ∈ Finset.univ.filter (fun c => ∀ q ∈ BicliqueSupportWindows.windows g, MixedStarGaps.passes c q),
    (2:R)^doubled (row g) * W c
  · rw [Finset.sum_filter]
    apply Finset.sum_congr (by ext c; simp)
    intro c _
    rw [← Nat.cast_prod,table]
    split <;> simp
  · exact Finset.sum_subtype _ (fun _ => by simp) _

open scoped Classical in
theorem weight_sum (g : Labels m n) (hm : 0<m) (hn : 0<n) (w : Vertex m n → Fin 5 → R) :
    (∑ a : Fin (6*(m*n*5)) → Gate, if SlotCompletion.tests (List.ofFn a) (checks m n) then
      ∏ i, slots g hm hn w i (name (slot (a i))) else 0) =
    (2:R)^doubled (row g) * ∑ c : Original (BicliqueSupportWindows.windows g), ∏ v, w v (orbit (c.val v)) := by
  classical
  refine Eq.trans ?_ (aggregate g (fun c => ∏ v, w v (orbit (c v))))
  have h := weights (labels (row g)) (L m n) (U m n) (coverage hm hn) (wide w)
  refine h.trans (Finset.sum_congr (by ext; simp) (fun x _ => ?_))
  simp [Fintype.prod_sum_type,wide]

open scoped Classical in
theorem native_count (g : Labels m n) (hm : 0<m) (hn : 0<n) :
    Fintype.card (Gates (maskFor g) (checks m n)) =
    2^doubled (row g) * Fintype.card (Original (BicliqueSupportWindows.windows g)) := by
  classical
  have h := aggregate g (fun _ => (1:ℕ))
  have e := words (labels (row g)) (L m n) (U m n) (coverage hm hn)
  exact (Fintype.card_congr e.symm).trans (by simpa using h)

open scoped Classical in
theorem sat_count (F : Formula n m) :
    Fintype.card (Gates (maskFor (instanceLabels F)) (checks (n+m+9) (m*6+9))) =
    2^doubled (row (instanceLabels F)) * (18 * Fintype.card {a : Assignment n // (toCNF F).eval a=true}) := by
  rw [native_count _ (by omega) (by omega), BicliqueUnlistedSAT.count]

end D5.S3.Geometry.AngularReadouts.SerialNativeReduction
