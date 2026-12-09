/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantUnrestrictedVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantUnrestrictedVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original unrestricted folded-grid family belongs to rational VNP and lies outside rational VP in the imported exact nonuniform circuit model. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantGridWitness
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP
import Mathlib.Data.Nat.Choose.Bounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedVNP
set_option autoImplicit false

open KleinOctantRookBitProjection KleinOctantGridWitness KleinOctantUnrestrictedPermanent
open KleinOctantSynchronousRows KleinOctantGridFormula KleinOctantResidueFormula

private def Bounded (f : ℕ → ℕ) := ∃ e : ℕ, ∀ q, f q≤(q+2)^e

private theorem constB (c : ℕ) : Bounded (fun _ => c) := by
  exact ⟨c,fun q => (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem idB : Bounded id := ⟨1,fun q => by simp⟩

private theorem multB {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun q => f q*g q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun q => by rw [pow_add]; exact Nat.mul_le_mul (ha q) (hb q)⟩

private theorem addB {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun q => f q+g q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun q => ?_⟩
  have u := (ha q).trans (Nat.pow_le_pow_right (by omega : 0<q+2) (le_max_left a b))
  have v := (hb q).trans (Nat.pow_le_pow_right (by omega : 0<q+2) (le_max_right a b))
  change f q+g q≤_
  rw [pow_succ]
  have step := Nat.mul_le_mul_left ((q+2)^max a b) (by omega : 2≤q+2)
  omega

private theorem stepsB : Bounded steps := by
  obtain ⟨a,ha⟩ := addB idB (multB idB (multB idB idB))
  refine ⟨a,fun q => (Nat.sub_le _ _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left q ?_) q).trans (ha q))⟩
  simpa [pow_two] using Nat.choose_le_pow q 2

private def arity (m q : ℕ) := (m+1)*(107*(Width m q*2))+Width m q*cellsN m

private theorem arity_eq (m q : ℕ) :
    Fintype.card (Var m q ⊕ Fin (Fintype.card (Index m q)))=arity m q := by
  simp [arity,Var,Index,Cell,cellsN]

private theorem budget (M : ℕ) : ∃ K : ℕ, ∀ q,
    arity (steps q) q+gateSize M (steps q) q+degSize M (steps q) q≤q^K+K := by
  have bound : Bounded (fun q => arity (steps q) q+gateSize M (steps q) q+degSize M (steps q) q) := by
    let m := stepsB
    have n := addB m (constB 1)
    have b := addB (multB idB idB) (addB (multB (constB 2) m) (constB 7))
    have rows := addB (addB (multB n (constB 83)) m) (constB 1)
    have cells := addB (multB n (constB 107)) (constB 2)
    have localG := multB (constB (2^107)) (addB (multB (constB 2) (multB (constB 2) b)) (constB 4))
    have sigG := addB (multB (addB (multB (addB localG (constB 1)) n) (constB 2)) (constB M)) (constB 1)
    have sigD := multB (multB (multB (constB 107) b) n) (constB M)
    have rg := multB (addB (multB (constB 2045) (addB b (constB 1))) (constB 1)) rows
    have pg := multB (addB (multB (constB 2) b) (constB 1)) cells
    have g := addB (addB (addB (addB rg pg) (multB (constB 2) b)) sigG) (constB 4)
    have rd := multB (multB (constB 9) (addB b (constB 1))) rows
    have d := addB (addB (addB rd (multB b cells)) b) sigD
    have words := multB b (multB n (constB 107))
    have ar := addB (multB n (multB (constB 107) (multB b (constB 2)))) (multB b cells)
    exact addB (addB ar (addB (multB (constB 4) (addB (addB g (multB (constB 5) words))
      (constB 1))) (constB 1))) (addB d (multB (constB 2) words))
  obtain ⟨e,he⟩ := bound
  refine ⟨max (e*(1+5)) ((1+5)^e),fun q => (he q).trans ?_⟩
  exact SharedSlotBoxVP.power_envelope e 1 q (q+2) (by simp)

theorem member : KleinOctantUnrestrictedPermanent.family ∈ Statement.VNP ℚ := by
  obtain ⟨M,_,sum⟩ := KleinOctantGridWitness.expansion
  obtain ⟨K,hK⟩ := budget M
  refine ⟨fun q => Fintype.card (Index (steps q) q),fun q => summand M (steps q) q,
    ⟨K,fun q => ?_⟩,fun q => sum (steps q) q⟩
  have limit := hK q
  have sz := size M (steps q) q
  change Fintype.card (Var (steps q) q ⊕ Fin (Fintype.card (Index (steps q) q)))≤_ ∧ _ ∧ _
  rw [arity_eq]
  exact ⟨by omega,sz.2.trans (by omega),sz.1.mono (by omega)⟩

theorem classification : KleinOctantUnrestrictedPermanent.family ∈ Statement.VNP ℚ ∧ KleinOctantUnrestrictedPermanent.family ∉ Statement.VP ℚ := ⟨member,KleinOctantUnrestrictedPermanent.not_vp⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedVNP
