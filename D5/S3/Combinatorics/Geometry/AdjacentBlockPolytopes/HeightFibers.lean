/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer dilates of adjacent block polytopes decompose into bounded height fibers. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.IntegerTranslation
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! Bounded compositions of the block heights at a fixed integer dilation. -/

set_option autoImplicit false

open scoped BigOperators Pointwise

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {m a H : ℕ}

/-- A nonnegative integral block with total at most the common bound. -/
def BoundedBlock (a H : ℕ) :=
  {x : Fin a → Fin (H + 1) // (∑ j, (x j).val) ≤ H}
deriving Fintype

def height (x : BoundedBlock a H) : Fin (H + 1) :=
  ⟨∑ j, (x.val j).val, Nat.lt_succ_of_le x.property⟩

def heightWeight (a s : ℕ) : ℕ := (s + a - 1).choose (a - 1)

/-- The integer threshold of an edge at dilation q. -/
noncomputable def edgeThreshold (q : ℕ) (b : ℝ) : ℕ := ⌊(q : ℝ) * b⌋₊

/-- Actual integer points of the real dilation. -/
def DilateLattice (g : Shape m) (b : Fin m → ℝ) (a q : ℕ) :=
  {x : Fin (m * a) → ℤ // latticeCast x ∈ (q : ℝ) • polytope g b a}

private instance (g : Shape m) (e : Fin m) : Decidable (g.Active e) := by
  unfold Shape.Active
  infer_instance

def AdmissibleHeights (g : Shape m) (c : Fin m → ℕ) (H : ℕ) :=
  {s : Fin m → Fin (H + 1) // ∀ e, g.Active e → (s e).val + (s (next e)).val ≤ c e}
deriving Fintype

private def BoundedConfigurations (g : Shape m) (c : Fin m → ℕ) (a H : ℕ) :=
  {x : Fin m → BoundedBlock a H //
    ∀ e, g.Active e → (height (x e)).val + (height (x (next e))).val ≤ c e}
deriving Fintype

private theorem scaled_all_edges (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (q : ℕ) (x : Fin (m * a) → ℝ) :
    x ∈ (q : ℝ) • polytope g b a ↔
      (∀ i, 0 ≤ x i) ∧ ∀ e, g.Active e → edgeSum x e ≤ (q : ℝ) * b e := by
  constructor
  · rintro ⟨y, ⟨hy, he⟩, rfl⟩
    refine ⟨fun i => mul_nonneg (Nat.cast_nonneg q) (hy i), fun e h => ?_⟩
    change edgeSum (fun i => (q : ℝ) * y i) e ≤ _
    rw [edgeSum_mul]
    exact mul_le_mul_of_nonneg_left (he e h) (Nat.cast_nonneg q)
  · rintro ⟨hx, he⟩
    exact (mem_scaled_iff g hb (Nat.cast_nonneg q) x).mpr ⟨hx, fun e h => he e h.1⟩

private theorem height_bound (g : Shape m) {c : Fin m → ℕ}
    (hH : ∀ e, g.Active e → c e ≤ H) (s : Fin m → ℕ)
    (hs : ∀ e, g.Active e → s e + s (next e) ≤ c e) (v : Fin m) : s v ≤ H := by
  rcases incident g v with hv | hv
  · exact (Nat.le_add_right _ _).trans ((hs v hv).trans (hH v hv))
  · have hh := hs (prev v) hv
    rw [next_prev] at hh
    exact (Nat.le_add_left _ _).trans (hh.trans (hH (prev v) hv))

private theorem nat_coordinates (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (q : ℕ) (x : Fin (m * a) → ℕ) :
    latticeCast (fun i => (x i : ℤ)) ∈ (q : ℝ) • polytope g b a ↔
      ∀ e, g.Active e → edgeSum x e ≤ edgeThreshold q (b e) := by
  rw [scaled_all_edges g hb]
  simp only [latticeCast, Int.cast_natCast, Nat.cast_nonneg, implies_true, true_and]
  constructor <;> intro hx e he
  · exact Nat.le_floor (by simpa [edgeSum, latticeCast] using hx e he)
  · have h := (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg q) (hb e he).le)).mp (hx e he)
    simpa [edgeSum, latticeCast] using h

private noncomputable def natCoordinatesEquiv (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (q : ℕ) :
    DilateLattice g b a q ≃
      {x : Fin (m * a) → ℕ // ∀ e, g.Active e → edgeSum x e ≤ edgeThreshold q (b e)} where
  toFun x := ⟨fun i => (x.val i).toNat, by
    apply (nat_coordinates g hb q _).mp
    have hx := ((scaled_all_edges g hb q _).mp x.property).1
    have h : (fun i => (((x.val i).toNat : ℕ) : ℤ)) = x.val := by
      funext i
      have hi : (0 : ℝ) ≤ (x.val i : ℝ) := hx i
      exact Int.toNat_of_nonneg (by exact_mod_cast hi)
    rw [h]
    exact x.property⟩
  invFun x := ⟨fun i => (x.val i : ℤ), (nat_coordinates g hb q _).mpr x.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hx := ((scaled_all_edges g hb q _).mp x.property).1 i
    change (0 : ℝ) ≤ (x.val i : ℝ) at hx
    exact Int.toNat_of_nonneg (by exact_mod_cast hx)
  right_inv x := by
    apply Subtype.ext
    funext i
    simp

private def boundedEquiv (g : Shape m) {c : Fin m → ℕ}
    (hH : ∀ e, g.Active e → c e ≤ H) :
    {x : Fin (m * a) → ℕ // ∀ e, g.Active e → edgeSum x e ≤ c e} ≃
      BoundedConfigurations g c a H where
  toFun x := by
    let s (v : Fin m) := ∑ j : Fin a, x.val (finProdFinEquiv (v, j))
    have hs : ∀ e, g.Active e → s e + s (next e) ≤ c e := by
      intro e he
      simpa only [s, ← edgeSum_blocks g] using x.property e he
    have hv := height_bound g hH s hs
    refine ⟨fun v => ⟨fun j => ⟨x.val (finProdFinEquiv (v, j)), ?_⟩, hv v⟩, hs⟩
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun k => x.val (finProdFinEquiv (v, k)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hv v))
  invFun x := ⟨fun i => ((x.val (finProdFinEquiv.symm i).1).val (finProdFinEquiv.symm i).2).val, by
    intro e he
    rw [edgeSum_blocks g]
    simpa only [Equiv.symm_apply_apply, height] using x.property e he⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change x.val (finProdFinEquiv (finProdFinEquiv.symm i)) = x.val i
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext j
    apply Fin.ext
    change ((x.val (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1).val
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).val = ((x.val i).val j).val
    rw [Equiv.symm_apply_apply]

private def configFibers (g : Shape m) (c : Fin m → ℕ) :
    BoundedConfigurations g c a H ≃
      Σ s : AdmissibleHeights g c H, ∀ v, {x : BoundedBlock a H // height x = s.val v} where
  toFun x := ⟨⟨fun v => height (x.val v), x.property⟩, fun v => ⟨x.val v, rfl⟩⟩
  invFun p := ⟨fun v => (p.2 v).val, by
    intro e he
    simp only [(p.2 _).property]
    exact p.1.property e he⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s, x⟩
    apply Sigma.ext
    · exact Subtype.ext (funext fun v => (x v).property)
    · have fiber_congr (t u : Fin m → Fin (H + 1)) (h : t = u)
          (f : ∀ v, {z : BoundedBlock a H // height z = t v})
          (g : ∀ v, {z : BoundedBlock a H // height z = u v})
          (hfg : ∀ v, (f v).val = (g v).val) : HEq f g := by
        subst u
        exact heq_of_eq (funext fun v => Subtype.ext (hfg v))
      exact fiber_congr _ _ (funext fun v => (x v).property) _ _ (fun _ => rfl)

/-- The height map decomposes the actual lattice points into products of block fibers. -/
noncomputable def latticeHeightEquiv (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (q : ℕ)
    (hH : ∀ e, g.Active e → edgeThreshold q (b e) ≤ H) :
    DilateLattice g b a q ≃
      Σ s : AdmissibleHeights g (fun e => edgeThreshold q (b e)) H,
        ∀ v, {x : BoundedBlock a H // height x = s.val v} :=
  (natCoordinatesEquiv g hb q).trans ((boundedEquiv g hH).trans (configFibers g _))

private noncomputable def heightFiberEquiv (s : Fin (H + 1)) :
    {x : BoundedBlock a H // height x = s} ≃ Sym (Fin a) s.val :=
  (show {x : BoundedBlock a H // height x = s} ≃
      {x : Fin a → ℕ // ∑ j, x j = s.val} from
    { toFun := fun x => ⟨fun j => (x.val.val j).val, congrArg Fin.val x.property⟩
      invFun := fun x => ⟨⟨fun j => ⟨x.val j, by
        have h := Finset.single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [x.property] at h
        exact h.trans_lt s.isLt⟩, x.property.le.trans (Nat.le_of_lt_succ s.isLt)⟩,
        Fin.ext x.property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (funext fun _ => Fin.ext rfl))
      right_inv := fun _ => rfl }).trans (Sym.equivNatSumOfFintype (Fin a) s.val).symm

/-- Stars and bars gives the multiplicity of every bounded block height. -/
theorem card_heightFiber (ha : 0 < a) (s : Fin (H + 1)) :
    Fintype.card {x : BoundedBlock a H // height x = s} = heightWeight a s.val := by
  rw [Fintype.card_congr (heightFiberEquiv s), Sym.card_sym_eq_choose, Fintype.card_fin]
  unfold heightWeight
  rw [Nat.add_comm a s.val]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- The cardinality of the actual lattice set is the sum of the products of fiber weights. -/
theorem card_dilate_eq_heightSum (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (q : ℕ)
    (hH : ∀ e, g.Active e → edgeThreshold q (b e) ≤ H) :
    Nat.card (DilateLattice g b a q) =
      ∑ s : AdmissibleHeights g (fun e => edgeThreshold q (b e)) H,
        ∏ v, heightWeight a (s.val v).val := by
  rw [Nat.card_congr (latticeHeightEquiv g hb q hH), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Fintype.card_pi, card_heightFiber ha]

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
