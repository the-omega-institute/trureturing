/- GID: D5/S3/Geometry/FiniteGeometry/FourPhaseGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/FourPhaseGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Degree and ordered-edge transitivity of the product of four-cycles. -/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Fintype.Card

/-! Cyclic four-phase adjacency in a coordinate product. -/

public section

namespace FourPhaseGraph

variable {ι : Type*} [DecidableEq ι]

private def unit (positive : Bool) : ZMod 4 :=
  if positive then 1 else -1

/-- The signed unit change in a single coordinate. -/
def step (i : ι) (positive : Bool) : ι → ZMod 4 :=
  Pi.single i (unit positive)

private theorem unit_ne_zero (positive : Bool) : unit positive ≠ 0 := by
  cases positive <;> decide

private theorem unit_injective : Function.Injective unit := by
  decide

private theorem step_injective : Function.Injective fun s : ι × Bool => step s.1 s.2 := by
  rintro ⟨i, a⟩ ⟨j, b⟩ equality
  have hi : i = j := by
    by_contra h
    have atI := congrFun equality i
    simp [step, Pi.single_eq_of_ne h, unit_ne_zero] at atI
  subst j
  have atI := congrFun equality i
  exact Prod.ext rfl (unit_injective (by simpa [step] using atI))

/-- One signed step along one axis gives an edge of the four-cycle product. -/
@[expose] def graph (ι : Type*) [DecidableEq ι] : SimpleGraph (ι → ZMod 4) where
  Adj x y := ∃ s : ι × Bool, y = x + step s.1 s.2
  symm := by
    constructor
    rintro x y ⟨⟨i, a⟩, rfl⟩
    refine ⟨(i, !a), ?_⟩
    rw [add_assoc]
    suffices step i a + step i (!a) = 0 by rw [this, add_zero]
    ext j
    by_cases h : j = i
    · subst j
      cases a <;> simp [step, unit]
    · simp [step, h]
  loopless := by
    constructor
    rintro x ⟨⟨i, a⟩, equality⟩
    have atI := congrFun equality i
    apply unit_ne_zero a
    simpa [step, eq_comm, Pi.add_apply] using atI

private noncomputable def neighborEquiv (x : ι → ZMod 4) :
    ι × Bool ≃ (graph ι).neighborSet x :=
  Equiv.ofBijective (fun s => ⟨x + step s.1 s.2, ⟨s, rfl⟩⟩) (by
    constructor
    · intro s t h
      exact step_injective (add_left_cancel (congrArg Subtype.val h))
    · rintro ⟨y, ⟨s, rfl⟩⟩
      exact ⟨s, rfl⟩)

/-- Each axis contributes two distinct neighbors. -/
theorem neighbor_count [Finite ι] (x : ι → ZMod 4) :
    Nat.card ((graph ι).neighborSet x) = 2 * Nat.card ι := by
  rw [← Nat.card_congr (neighborEquiv x), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool)]
  simp [Nat.mul_comm]

private def reflection (flip : Bool) (x : ZMod 4) : ZMod 4 :=
  if flip then -x else x

private theorem reflection_add (flip : Bool) (x y : ZMod 4) :
    reflection flip (x + y) = reflection flip x + reflection flip y := by
  cases flip <;> simp [reflection, add_comm]

private theorem reflection_unit (flip positive : Bool) :
    reflection flip (unit positive) = unit (positive != flip) := by
  cases flip <;> cases positive <;> simp [reflection, unit]

private theorem reflection_involutive (flip : Bool) :
    Function.Involutive (reflection flip) := by
  intro x
  cases flip <;> simp [reflection]

private def signedPerm (σ : Equiv.Perm ι) (flip : ι → Bool) :
    (ι → ZMod 4) ≃+ (ι → ZMod 4) where
  toFun x j := reflection (flip j) (x (σ.symm j))
  invFun x i := reflection (flip (σ i)) (x (σ i))
  left_inv x := by
    ext i
    change reflection (flip (σ i)) (reflection (flip (σ i)) (x (σ.symm (σ i)))) = x i
    rw [σ.symm_apply_apply, reflection_involutive]
  right_inv x := by
    ext i
    change reflection (flip i) (reflection (flip (σ (σ.symm i))) (x (σ (σ.symm i)))) = x i
    rw [σ.apply_symm_apply, reflection_involutive]
  map_add' x y := by ext j; exact reflection_add _ _ _

private theorem signedPerm_step (σ : Equiv.Perm ι) (flip : ι → Bool) (i : ι) (a : Bool) :
    signedPerm σ flip (step i a) = step (σ i) (a != flip (σ i)) := by
  ext j
  change reflection (flip j) (step i a (σ.symm j)) = step (σ i) (a != flip (σ i)) j
  by_cases h : j = σ i
  · subst j
    simp [step, reflection_unit]
  · have h' : σ.symm j ≠ i := fun e => h (by simpa using congrArg σ e)
    simp [step, h, h', reflection]

private theorem preserves_edges (σ : Equiv.Perm ι) (flip : ι → Bool) (t : ι → ZMod 4)
    {x y : ι → ZMod 4} :
    (graph ι).Adj (t + signedPerm σ flip x) (t + signedPerm σ flip y) ↔ (graph ι).Adj x y := by
  constructor
  · rintro ⟨⟨j, b⟩, h⟩
    let i := σ.symm j
    let a := b != flip j
    have change_step : signedPerm σ flip (step i a) = step j b := by
      simp [signedPerm_step, i, a]
    refine ⟨(i, a), (signedPerm σ flip).injective ?_⟩
    simpa only [add_assoc, map_add, change_step, add_left_cancel_iff] using h
  · rintro ⟨⟨i, a⟩, rfl⟩
    exact ⟨(σ i, a != flip (σ i)), by simp [map_add, signedPerm_step, add_assoc]⟩

/-- Apply a coordinate permutation, independent reflections and a translation. -/
def coordinateSymmetry (p : Equiv.Perm ι × (ι → Bool) × (ι → ZMod 4)) :
    (ι → ZMod 4) ≃ (ι → ZMod 4) :=
  (signedPerm p.1 p.2.1).toEquiv.trans (Equiv.addLeft p.2.2)

omit [DecidableEq ι] in
private theorem coordinateSymmetry_injective :
    Function.Injective (coordinateSymmetry (ι := ι)) := by
  classical
  rintro ⟨σ, f, t⟩ ⟨τ, g, u⟩ equality
  have ht : t = u := by
    simpa [coordinateSymmetry] using congrArg (fun e => e (0 : ι → ZMod 4)) equality
  subst u
  have hj (i : ι) : (σ i, true != f (σ i)) = (τ i, true != g (τ i)) := by
    apply step_injective
    have h := congrArg (fun e => e (step i true)) equality
    change t + signedPerm σ f (step i true) = t + signedPerm τ g (step i true) at h
    simp only [signedPerm_step, add_left_cancel_iff] at h
    exact h
  have hs : σ = τ := Equiv.ext fun i => congrArg Prod.fst (hj i)
  subst τ
  have hf : f = g := by
    funext j
    have h := congrArg Prod.snd (hj (σ.symm j))
    simpa using h
  subst g
  rfl

/-- There are exactly 3,072 coordinate symmetries of the three-coordinate phase graph. -/
theorem coordinate_symmetry_count :
    Nat.card (Set.range (coordinateSymmetry (ι := Fin 3))) = 3072 := by
  have indices : Nat.card (Fin 3) = 3 := Nat.card_eq_fintype_card.trans (Fintype.card_fin 3)
  have signs : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have phases : Nat.card (ZMod 4) = 4 := Nat.card_eq_fintype_card.trans (ZMod.card 4)
  rw [Nat.card_range_of_injective coordinateSymmetry_injective, Nat.card_prod, Nat.card_prod,
    Nat.card_perm, Nat.card_fun, Nat.card_fun, indices, signs, phases] <;> decide

/-- Translations, coordinate permutations and independent coordinate reflections act
transitively on ordered edges. -/
theorem ordered_edge_transitive {x y u v : ι → ZMod 4}
    (hxy : (graph ι).Adj x y) (huv : (graph ι).Adj u v) :
    ∃ (σ : Equiv.Perm ι) (flip : ι → Bool) (t : ι → ZMod 4)
      (f : (ι → ZMod 4) ≃ (ι → ZMod 4)),
      (∀ z j, f z j = t j + (if flip j then -z (σ.symm j) else z (σ.symm j))) ∧
      (∀ a b, (graph ι).Adj (f a) (f b) ↔ (graph ι).Adj a b) ∧ f x = u ∧ f y = v := by
  obtain ⟨⟨i, a⟩, rfl⟩ := hxy
  obtain ⟨⟨j, b⟩, rfl⟩ := huv
  let σ := Equiv.swap i j
  let flip := fun _ : ι => a != b
  let e := signedPerm σ flip
  let t := u - e x
  let f := coordinateSymmetry (σ, flip, t)
  refine ⟨σ, flip, t, f, fun _ _ => rfl, fun _ _ => preserves_edges σ flip t, ?_, ?_⟩
  · change u - e x + e x = u
    exact sub_add_cancel _ _
  · have change_step : e (step i a) = step j b := by
      simp [e, σ, flip, signedPerm_step]
    change u - e x + e (x + step i a) = u + step j b
    rw [map_add, change_step, ← add_assoc, sub_add_cancel]

end FourPhaseGraph
