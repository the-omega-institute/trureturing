/- GID: D5/S3/Geometry/AngularReadouts/UnitBicliqueWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitBicliqueWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The complete bipartite unit-difference star windows compute a linear-size weighted formula with exactly nine times two to each side size, less eighteen, normalized assignments when both sides are nonempty. -/
import D5.S3.Geometry.AngularReadouts.UnitBicliqueWeights

namespace D5.S3.Geometry.AngularReadouts.UnitBicliqueWindows
open UnitStarEdges MixedStarGaps StarQuotientWeights
set_option autoImplicit false
variable {R : Type}

abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n

def edges (m n : ℕ) : List (Vertex m n × Vertex m n) :=
  (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (Sum.inl i,Sum.inr j)))

def rows (m n : ℕ) := checks mask (spokes (edges m n)) 0 none

private theorem valid {m n : ℕ} (c : Vertex m n → Fin 9) :
    (∀ q ∈ rows m n, passes c q) ↔ ∀ l r, Adj (c (.inl l)) (c (.inr r)) := by
  unfold rows
  rw [UnitStarEdges.exact]
  simp [edges]

open scoped Classical in
theorem select_witnesses [AddCommMonoid R] {V : Type} [Fintype V] [DecidableEq V] (qs : List (Check V)) (W : (V → Fin 9) → R) :
    (∑ c, if ∀ q ∈ qs, passes c q then W c else 0) = ∑ c : Original qs, W c.val := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  simp

open scoped Classical in
theorem split_sides [AddCommMonoid R] {m n : ℕ} (f : (Fin m → Fin 9) → (Fin n → Fin 9) → R) :
    (∑ a, ∑ b, f a b) = ∑ c : Vertex m n → Fin 9, f (c ∘ Sum.inl) (c ∘ Sum.inr) := by
  rw [← Fintype.sum_prod_type (fun p => f p.1 p.2)]
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Fin 9)).symm _ _ (fun _ => rfl)

open scoped Classical in
theorem native [CommRing R] {m n : ℕ} (i : Fin m) (j : Fin n) (w : Fin m → Fin 9 → R) (v : Fin n → Fin 9 → R) :
    UnitBicliqueWeights.formula w v =
      ∑ c : Original (rows m n), (∏ l, w l (c.val (.inl l))) * ∏ r, v r (c.val (.inr r)) := by
  let W (c : Vertex m n → Fin 9) := (∏ l, w l (c (.inl l))) * ∏ r, v r (c (.inr r))
  let f (a : Fin m → Fin 9) (b : Fin n → Fin 9) :=
    if ∀ l r, Adj (a l) (b r) then (∏ l, w l (a l)) * ∏ r, v r (b r) else 0
  calc
    _ = ∑ a, ∑ b, f a b := by
      rw [UnitBicliqueWeights.weighted i j w v]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      unfold f
      split <;> rfl
    _ = _ := split_sides f
    _ = ∑ c, if ∀ q ∈ rows m n, passes c q then W c else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [valid,f,W,Function.comp_apply]
    _ = _ := select_witnesses (rows m n) W

open scoped Classical in
theorem count {m n : ℕ} (i : Fin m) (j : Fin n) :
    (Fintype.card (Original (rows m n)) : ℤ) = 9 * (2^m+2^n-2) := by
  have h := native i j (fun _ _ => (1:ℤ)) (fun _ _ => 1)
  simp only [Finset.prod_const_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  rw [← h]
  exact UnitBicliqueWeights.ones m n

end D5.S3.Geometry.AngularReadouts.UnitBicliqueWindows
