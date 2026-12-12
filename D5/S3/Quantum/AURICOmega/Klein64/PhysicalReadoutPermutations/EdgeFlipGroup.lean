/- GID: D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/EdgeFlipGroup
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/EdgeFlipGroup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The group of realizable ordered-cell permutations is the split extension by independent edge reversals. -/

import D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic

namespace D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.EdgeFlipGroup
open D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations (Compatible Realizable realizable_iff)
open scoped Sym2

variable {I : Type}

abbrev Edge (I : Type) := {e : Sym2 I // ¬ e.IsDiag}

private def edge (u : I × I) (h : u.1 ≠ u.2) : Edge I :=
  ⟨s(u.1,u.2),fun d => h (Sym2.mk_isDiag_iff.mp d)⟩

private theorem reverse_edge (u : I × I) (h : u.1 ≠ u.2) :
    edge u.swap h.symm = edge u h := by
  apply Subtype.ext
  exact Sym2.mk_eq_mk_iff.mpr (.inr (by simp))

private theorem edge_surj (e : Edge I) : ∃ u : I × I, ∃ h : u.1 ≠ u.2, edge u h = e := by
  obtain ⟨⟨i,j⟩,eq⟩ := Sym2.mk_surjective e.1
  have h : i ≠ j := fun same => e.2 (eq ▸ Sym2.mk_isDiag_iff.mpr same)
  exact ⟨(i,j),h,Subtype.ext eq⟩

private abbrev Bit := Multiplicative (ZMod 2)

private def flip : Bit := Multiplicative.ofAdd (1 : ZMod 2)

private theorem flip_ne_one : flip ≠ 1 := by
  change (1:ZMod 2) ≠ 0
  exact one_ne_zero

private theorem flip_mul_flip : flip * flip = 1 := by
  change (1:ZMod 2) + 1 = 0
  exact ZMod.natCast_self 2

private theorem bit_cases (b : Bit) : b = 1 ∨ b = flip := by
  have h : b.toAdd.val < 2 := b.toAdd.val_lt
  rcases show b.toAdd.val = 0 ∨ b.toAdd.val = 1 by omega with eq | eq
  · exact Or.inl (ZMod.val_injective 2 (by exact eq))
  · exact Or.inr (ZMod.val_injective 2 (by exact eq))

abbrev FlipBits (I : Type) := Edge I → Bit

noncomputable def flipStep (f : FlipBits I) (u : I × I) : I × I :=
  if h : u.1 ≠ u.2 then if f (edge u h) = 1 then u else u.swap else u

private theorem fixed_or_reverse (f : FlipBits I) (u : I × I) :
    flipStep f u = u ∨ flipStep f u = u.swap := by
  unfold flipStep
  split
  · split <;> simp
  · simp

private theorem flipStep_mul (f g : FlipBits I) (u : I × I) :
    flipStep (f*g) u = flipStep f (flipStep g u) := by
  classical
  by_cases h : u.1 ≠ u.2
  · rcases bit_cases (f (edge u h)) with hf | hf <;>
    rcases bit_cases (g (edge u h)) with hg | hg <;>
      simp [flipStep,h,h.symm,reverse_edge,hf,hg,flip_mul_flip,flip_ne_one]
  · simp [flipStep,h]

private theorem flipStep_one (u : I × I) : flipStep (1 : FlipBits I) u = u := by
  simp [flipStep]

private noncomputable def flipPerm (f : FlipBits I) : Equiv.Perm (I × I) where
  toFun := flipStep f
  invFun := flipStep f⁻¹
  left_inv u := by rw [← flipStep_mul,inv_mul_cancel]; exact flipStep_one u
  right_inv u := by rw [← flipStep_mul,mul_inv_cancel]; exact flipStep_one u

private noncomputable def flipHom : FlipBits I →* Equiv.Perm (I × I) where
  toFun := flipPerm
  map_one' := Equiv.ext flipStep_one
  map_mul' f g := Equiv.ext (flipStep_mul f g)

private def labelHom : Equiv.Perm I →* Equiv.Perm (I × I) where
  toFun σ := σ.prodCongr σ
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem flipHom_injective : Function.Injective (flipHom (I:=I)) := by
  intro f g same
  ext e
  obtain ⟨u,h,rfl⟩ := edge_surj e
  have unequal : u ≠ u.swap := fun eq => h (congrArg Prod.fst eq)
  have eval : flipStep f u = flipStep g u := Equiv.congr_fun same u
  classical
  rcases bit_cases (f (edge u h)) with hf | hf <;>
    rcases bit_cases (g (edge u h)) with hg | hg <;>
      simp_all [flipStep,flip_ne_one]

private def edgeMap (σ : Equiv.Perm I) (e : Edge I) : Edge I :=
  ⟨e.1.map σ, by
    obtain ⟨u,h,rfl⟩ := edge_surj e
    exact fun d => h (σ.injective (Sym2.mk_isDiag_iff.mp d))⟩

private theorem edgeMap_edge (σ : Equiv.Perm I) (u : I × I) (h : u.1 ≠ u.2) :
    edgeMap σ (edge u h) = edge (labelHom σ u) (fun eq => h (σ.injective eq)) :=
  Subtype.ext rfl

private theorem edgeMap_one (e : Edge I) : edgeMap (1 : Equiv.Perm I) e = e := by
  apply Subtype.ext
  exact congrFun Sym2.map_id _

private theorem edgeMap_mul (σ τ : Equiv.Perm I) (e : Edge I) :
    edgeMap (σ*τ) e = edgeMap σ (edgeMap τ e) := by
  obtain ⟨u,h,rfl⟩ := edge_surj e
  exact Subtype.ext rfl

/-- Label permutations act on the independent flips by pulling back
the unordered edge along the inverse label permutation. -/
def labelAction : Equiv.Perm I →* MulAut (FlipBits I) where
  toFun σ :=
    { toFun := fun f e => f (edgeMap σ⁻¹ e)
      invFun := fun f e => f (edgeMap σ e)
      left_inv := by
        intro f
        funext e
        dsimp only
        rw [← edgeMap_mul,inv_mul_cancel,edgeMap_one]
      right_inv := by
        intro f
        funext e
        dsimp only
        rw [← edgeMap_mul,mul_inv_cancel,edgeMap_one]
      map_mul' := fun _ _ => rfl }
  map_one' := by
    ext f e
    change f (edgeMap (1:Equiv.Perm I)⁻¹ e) = f e
    simp only [inv_one,edgeMap_one]
  map_mul' σ τ := by
    ext f e
    change f (edgeMap (σ*τ)⁻¹ e) = f (edgeMap τ⁻¹ (edgeMap σ⁻¹ e))
    rw [mul_inv_rev,edgeMap_mul]

private theorem flip_relabel (σ : Equiv.Perm I) (f : FlipBits I) (u : I × I) :
    flipStep (labelAction σ f) (labelHom σ u) = labelHom σ (flipStep f u) := by
  classical
  by_cases h : u.1 ≠ u.2
  · have hσ : (labelHom σ u).1 ≠ (labelHom σ u).2 := fun eq => h (σ.injective eq)
    have key : edgeMap σ⁻¹ (edge (labelHom σ u) hσ) = edge u h := by
      rw [← edgeMap_edge σ u h,← edgeMap_mul,inv_mul_cancel,edgeMap_one]
    simp only [flipStep,dite_eq_left h,dite_eq_left hσ]
    change (if f (edgeMap σ⁻¹ (edge (labelHom σ u) hσ)) = 1 then labelHom σ u
      else (labelHom σ u).swap) =
      labelHom σ (if f (edge u h) = 1 then u else u.swap)
    rw [key]
    split <;> rfl
  · have hσ : ¬ (labelHom σ u).1 ≠ (labelHom σ u).2 := fun no => h (fun eq =>
      no (congrArg σ eq))
    simp [flipStep,h,hσ]

private theorem conjugates (σ : Equiv.Perm I) :
    (flipHom (I:=I)).comp (labelAction σ).toMonoidHom =
      (MulAut.conj (labelHom σ)).toMonoidHom.comp flipHom := by
  apply MonoidHom.ext
  intro f
  apply Equiv.ext
  intro u
  change flipStep (labelAction σ f) u =
    labelHom σ (flipStep f ((labelHom σ)⁻¹ u))
  have eq := flip_relabel σ f ((labelHom σ)⁻¹ u)
  simpa using eq

/-- The label permutation acts first, followed by the specified reversals
on unordered output edges. -/
noncomputable def orderedCellAction :
    FlipBits I ⋊[labelAction] Equiv.Perm I →* Equiv.Perm (I × I) :=
  SemidirectProduct.lift flipHom labelHom conjugates

private theorem reverse_fixed (δ : Equiv.Perm (I × I))
    (preserve : ∀ u, δ u = u ∨ δ u = u.swap) (u : I × I) (h : u.1 ≠ u.2) :
    δ u = u ↔ δ u.swap = u.swap := by
  have unequal : u ≠ u.swap := fun eq => h (congrArg Prod.fst eq)
  constructor
  · intro own
    rcases preserve u.swap with reversed | reversed
    · exact reversed
    · have eq : δ u.swap = δ u := reversed.trans (by simpa using own.symm)
      exact (unequal (δ.injective eq).symm).elim
  · intro own
    rcases preserve u with placed | placed
    · exact placed
    · exact (unequal (δ.injective (placed.trans own.symm))).elim

private theorem flip_surj (δ : Equiv.Perm (I × I))
    (preserve : ∀ u, δ u = u ∨ δ u = u.swap) :
    ∃ f : FlipBits I, flipHom f = δ := by
  classical
  choose rep distinct repr using (edge_surj (I:=I))
  let f : FlipBits I := fun e => if δ (rep e) = rep e then 1 else flip
  refine ⟨f,Equiv.ext ?_⟩
  intro u
  change flipStep f u = δ u
  by_cases h : u.1 ≠ u.2
  · let e := edge u h
    have pairs : rep e = u ∨ rep e = u.swap :=
      Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val (repr e))
    have check : δ (rep e) = rep e ↔ δ u = u := by
      rcases pairs with eq | eq
      · rw [eq]
      · rw [eq]
        exact (reverse_fixed δ preserve u h).symm
    by_cases own : δ u = u
    · simp [flipStep,h,← show e = edge u h from rfl,f,check.mpr own,own]
    · have moved : δ u = u.swap := (preserve u).resolve_left own
      have no : δ (rep e) ≠ rep e := fun eq => own (check.mp eq)
      simp [flipStep,h,← show e = edge u h from rfl,f,no,flip_ne_one,moved]
  · have eq : u.swap = u := Prod.ext (not_ne_iff.mp h).symm (not_ne_iff.mp h)
    have fixed : δ u = u := (preserve u).elim id (fun t => t.trans eq)
    simp [flipStep,h,fixed]

private theorem orderedCellAction_apply (f : FlipBits I) (σ : Equiv.Perm I) (u : I × I) :
    orderedCellAction ⟨f,σ⟩ u = flipStep f (labelHom σ u) := rfl

private theorem orderedCellAction_diag (f : FlipBits I) (σ : Equiv.Perm I) (i : I) :
    orderedCellAction ⟨f,σ⟩ (i,i) = (σ i,σ i) := by
  rw [orderedCellAction_apply]
  change flipStep f (σ i,σ i) = _
  simp [flipStep]

private theorem orderedCellAction_inj : Function.Injective (orderedCellAction (I:=I)) := by
  rintro ⟨f,σ⟩ ⟨g,τ⟩ eq
  have labels : σ = τ := by
    apply Equiv.ext
    intro i
    have h := Equiv.congr_fun eq (i,i)
    rw [orderedCellAction_diag,orderedCellAction_diag] at h
    exact congrArg Prod.fst h
  subst τ
  congr 1
  apply flipHom_injective
  apply Equiv.ext
  intro u
  obtain ⟨v,rfl⟩ := (labelHom σ).surjective u
  exact Equiv.congr_fun eq v

variable [Fintype I] [DecidableEq I]

/-- The semidirect product of independent order-two edge flips and
the label permutation group acts injectively on ordered cells, with
image exactly the physically realizable permutations. Its order is the
product of the label permutation count and the edge orientation count. -/
theorem physically_realizable_semidirect_product :
    Function.Injective (orderedCellAction (I:=I)) ∧
      (∀ π : Equiv.Perm (I × I), π ∈ Set.range (orderedCellAction (I:=I)) ↔ Realizable π) ∧
      Nat.card (Set.range (orderedCellAction (I:=I))) =
        2 ^ (Fintype.card I).choose 2 * (Fintype.card I).factorial := by
  refine ⟨orderedCellAction_inj, ?_, ?_⟩
  · intro π
    constructor
    · rintro ⟨⟨f,σ⟩,rfl⟩
      apply (realizable_iff _).mpr
      exact ⟨σ,fun i j => fixed_or_reverse f (σ i,σ j)⟩
    · intro h
      obtain ⟨σ,compatible⟩ := (realizable_iff π).mp h
      let δ : Equiv.Perm (I × I) := π * (labelHom σ)⁻¹
      have preserve (u : I × I) : δ u = u ∨ δ u = u.swap := by
        obtain ⟨i,j⟩ := u
        have c := compatible (σ.symm i) (σ.symm j)
        change π (σ.symm i,σ.symm j) = (i,j) ∨ π (σ.symm i,σ.symm j) = (j,i)
        simpa using c
      obtain ⟨f,hf⟩ := flip_surj δ preserve
      refine ⟨⟨f,σ⟩,Equiv.ext ?_⟩
      intro u
      rw [orderedCellAction_apply]
      change flipHom f (labelHom σ u) = π u
      rw [hf]
      change π ((labelHom σ)⁻¹ (labelHom σ u)) = _
      simp
  · classical
    rw [← Nat.card_congr (Equiv.ofInjective _ orderedCellAction_inj),
      SemidirectProduct.card, Nat.card_perm, Nat.card_eq_fintype_card]
    congr 1
    · change Fintype.card (Edge I → ZMod 2) = _
      rw [Fintype.card_fun, ZMod.card, Sym2.card_subtype_not_diag]
    · rw [Nat.card_eq_fintype_card]

end D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.EdgeFlipGroup
