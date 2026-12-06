/- GID: D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation
   mirror-E: none(waiver:symbolic-affine-cycle-separation)
   anchors: [mathlib/module/Mathlib.Algebra.Group.AddChar, mathlib/module/Mathlib.LinearAlgebra.Dual.Lemmas]
   utility: none
   digest: Two normalized affine cycle laws disagree on an even probe exactly in three incidence parity cases. -/

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace D5.S3.Combinatorics.Graph.Incidence.AffineCycleSeparation
noncomputable section
set_option autoImplicit false

private abbrev Bit := ZMod 2

private theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with h | h
  · exact Or.inl ((ZMod.val_eq_zero x).mp h)
  · exact Or.inr (ZMod.val_injective 2 (h.trans (by decide : (1 : Bit).val = 1).symm))

private def paritySign (x : Bit) : ℚ := if x = 0 then 1 else -1

private def signChar : AddChar Bit ℚ where
  toFun := paritySign
  map_zero_eq_one' := by simp [paritySign]
  map_add_eq_mul' := by
    intro x y
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
      simp only [add_zero, zero_add, show (1 : Bit) + 1 = 0 by decide] <;>
      norm_num [paritySign]

private theorem signChar_eq_one_iff (b : Bit) : signChar b = 1 ↔ b = 0 := by
  rcases bit_cases b with rfl | rfl <;> decide

private def cut {E V : Type*} (s t : E → V) (p : V → Bit) (e : E) : Bit :=
  p (s e) + p (t e)

private def dot {E : Type*} [Fintype E] (w : E → Bit) : (E → Bit) →ₗ[Bit] Bit where
  toFun x := ∑ e, w e * x e
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

private def contribution {E V : Type*} [DecidableEq V] (s t : E → V)
    (v : V) (x : E → Bit) (e : E) : Bit :=
  (if s e = v then x e else 0) + (if t e = v then x e else 0)

private def boundary {E V : Type*} [Fintype E] [DecidableEq V]
    (s t : E → V) : (E → Bit) →ₗ[Bit] (V → Bit) where
  toFun x v := ∑ e, contribution s t v x e
  map_add' x y := by
    funext v
    change (∑ e, contribution s t v (x + y) e) =
      (∑ e, contribution s t v x e) + (∑ e, contribution s t v y e)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : s e = v <;> by_cases ht : t e = v <;>
      simp [contribution, hs, ht, add_left_comm, add_comm]
  map_smul' c x := by
    funext v
    change (∑ e, contribution s t v (c • x) e) = c * (∑ e, contribution s t v x e)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : s e = v <;> by_cases ht : t e = v <;> simp [contribution, hs, ht, mul_add]

private theorem cut_pairing {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (s t : E → V) (x : E → Bit) (p : V → Bit) :
    dot (cut s t p) x = dot p (boundary s t x) := by
  classical
  change (∑ e, (p (s e) + p (t e)) * x e) =
    ∑ v, p v * ∑ e, ((if s e = v then x e else 0) + (if t e = v then x e else 0))
  simp only [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v e => p v * (if s e = v then x e else 0)),
      Finset.sum_comm (f := fun v e => p v * (if t e = v then x e else 0))]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;>
    simp only [mul_ite, mul_zero] <;> rw [Finset.sum_ite_eq] <;> simp

private theorem dot_single {E : Type*} [Fintype E] [DecidableEq E]
    (w : E → Bit) (e : E) : dot w (Pi.single e 1) = w e := by
  change (∑ i, w i * (Pi.single e (1 : Bit) : E → Bit) i) = w e
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']

private theorem every_dual_eq_dot {V : Type*} [Fintype V] [DecidableEq V]
    (p : Module.Dual Bit (V → Bit)) : ∃ w, p = dot w := by
  refine ⟨fun v => p (Pi.single v 1), ?_⟩
  apply LinearMap.ext
  intro x
  have hx : x = ∑ v, x v • Pi.single v (1 : Bit) := by
    funext v
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, Finset.sum_ite_eq]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp [mul_comm, dot]

private abbrev Cycles {E V : Type*} [Fintype E] [DecidableEq V]
    (s t : E → V) := (boundary s t).ker

private theorem cut_iff_annihilator {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] (s t : E → V) (w : E → Bit) :
    (∃ p, w = cut s t p) ↔ ∀ x : Cycles s t, dot w x.val = 0 := by
  constructor
  · rintro ⟨p,rfl⟩ ⟨x, hx⟩
    rw [cut_pairing s t]
    change boundary s t x = 0 at hx
    simp [hx]
  · intro hw
    have ha : dot w ∈ (boundary s t).ker.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr fun x hx => hw ⟨x,hx⟩
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker (boundary s t)] at ha
    rcases ha with ⟨f,hf⟩
    obtain ⟨p,rfl⟩ := every_dual_eq_dot f
    refine ⟨p,funext fun e => ?_⟩
    have h := DFunLike.congr_fun hf (Pi.single e 1)
    rw [LinearMap.dualMap_apply, ← cut_pairing s t, dot_single, dot_single] at h
    exact h.symm

private theorem not_cut_iff_cycle {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] (s t : E → V) (w : E → Bit) :
    (¬ ∃ p, w = cut s t p) ↔ ∃ x : Cycles s t, dot w x.val = 1 := by
  rw [cut_iff_annihilator, not_forall]
  exact exists_congr fun x => by
    rcases bit_cases (dot w x.val) with h | h <;> simp [h]

attribute [local instance] Classical.propDecidable

private def moment {E V : Type*} [Fintype E] [DecidableEq V]
    (s t : E → V) (a w : E → Bit) : ℚ :=
  letI := Fintype.ofFinite (Cycles s t)
  (∑ x : Cycles s t, signChar (dot w (x.val + a))) /
    (Fintype.card (Cycles s t) : ℚ)

private theorem moment_value {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] (s t : E → V) (a w : E → Bit) :
    moment s t a w = if ∃ p, w = cut s t p then signChar (dot w a) else 0 := by
  let _ := Fintype.ofFinite (Cycles s t)
  let χ : AddChar (Cycles s t) ℚ :=
    signChar.compAddMonoidHom (((dot w).comp (boundary s t).ker.subtype).toAddMonoidHom)
  have hv (x : Cycles s t) : signChar (dot w (x.val + a)) = χ x * signChar (dot w a) := by
    rw [map_add, AddChar.map_add_eq_mul]
    rfl
  have ht : χ = 0 ↔ (∃ p, w = cut s t p) := by
    rw [cut_iff_annihilator]
    constructor
    · intro h x
      exact (signChar_eq_one_iff _).mp (by change χ x = 1; rw [h, AddChar.zero_apply])
    · intro h
      ext x
      change signChar (dot w x.val) = _
      rw [h x, AddChar.map_zero_eq_one, AddChar.zero_apply]
  unfold moment
  rw [Finset.sum_congr rfl (fun x _ => hv x), ← Finset.sum_mul, AddChar.sum_eq_ite]
  by_cases h : χ = 0
  · have hc : (Fintype.card (Cycles s t) : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [ite_eq_left h, ite_eq_left (ht.mp h)]
    field_simp
  · rw [ite_eq_right h, ite_eq_right (ht.not.mp h)]
    simp

private theorem exact_disagreement (g h : Prop) [Decidable g] [Decidable h] (u v : Bit) :
    (if g then signChar u else 0) ≠ (if h then signChar v else 0) ↔
      (g ∧ ¬h) ∨ (h ∧ ¬g) ∨ (g ∧ u+v = 1) := by
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    by_cases hg : g <;> by_cases hh : h <;>
    simp only [add_zero, zero_add, show (1 : Bit) + 1 = 0 by decide] <;>
    norm_num [hg, hh, signChar, paritySign]

/-- For two indexed multigraphs on the same edge labels, an even character separates
the normalized affine cycle laws exactly by a two-parity vertex witness. -/
theorem even_affine_cycle_separation {n : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (s t : Fin n → V) (u v : Fin n → W) (a b w : Fin n → ZMod 2) :
    let left := fun x => moment s t a x
    let right := fun x => moment u v b x
    (dot w (fun _ => 1) = 0 ∧ left w ≠ right w) ↔
      (∃ p : V → ZMod 2, w = cut s t p ∧ dot p (boundary s t (fun _ => 1)) = 0 ∧
        ∃ y : Cycles u v, dot p (boundary s t y.val) = 1) ∨
      (∃ p : W → ZMod 2, w = cut u v p ∧ dot p (boundary u v (fun _ => 1)) = 0 ∧
        ∃ y : Cycles s t, dot p (boundary u v y.val) = 1) ∨
      (∃ p : V → ZMod 2, w = cut s t p ∧ dot p (boundary s t (fun _ => 1)) = 0 ∧
        dot p (boundary s t (a + b)) = 1) := by
  dsimp only
  rw [moment_value, moment_value, exact_disagreement, ← (dot w).map_add]
  rw [not_cut_iff_cycle u v, not_cut_iff_cycle s t]
  constructor
  · rintro ⟨he, h⟩
    rcases h with ⟨⟨p,rfl⟩, ⟨y,hy⟩⟩ | ⟨⟨p,rfl⟩, ⟨y,hy⟩⟩ | ⟨⟨p,rfl⟩,hy⟩
    · refine Or.inl ⟨p,rfl,?_,y,?_⟩ <;> rwa [← cut_pairing s t]
    · refine Or.inr (Or.inl ⟨p,rfl,?_,y,?_⟩) <;> rwa [← cut_pairing u v]
    · refine Or.inr (Or.inr ⟨p,rfl,?_,?_⟩) <;> rwa [← cut_pairing s t]
  · rintro (⟨p,rfl,he,y,hy⟩ | ⟨p,rfl,he,y,hy⟩ | ⟨p,rfl,he,hy⟩)
    · refine ⟨?_, Or.inl ⟨⟨p,rfl⟩,y,?_⟩⟩ <;> rwa [cut_pairing s t]
    · refine ⟨?_,Or.inr (Or.inl ⟨⟨p,rfl⟩,y,?_⟩)⟩ <;> rwa [cut_pairing u v]
    · refine ⟨?_,Or.inr (Or.inr ⟨⟨p,rfl⟩,?_⟩)⟩ <;> rwa [cut_pairing s t]

end
end D5.S3.Combinatorics.Graph.Incidence.AffineCycleSeparation
