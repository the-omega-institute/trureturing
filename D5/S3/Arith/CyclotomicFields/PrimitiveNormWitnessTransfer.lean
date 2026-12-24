/- GID: D5/S3/Arith/CyclotomicFields/PrimitiveNormWitnessTransfer
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/PrimitiveNormWitnessTransfer
   mirror-E: none(waiver:wild-golden-primitive-norm-witness-transfer)
   anchors: []
   utility: none
   digest: Exact norm and extension scaling of a distinguished corrected norm-witness class. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

namespace PrimitiveNormWitnessTransfer

open D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus (delta)

set_option maxHeartbeats 400000

variable {K I N C E L : Type*}
variable [AddCommGroup K] [AddCommGroup I] [AddCommGroup N] [AddCommGroup C]
variable [AddCommGroup E] [AddCommGroup L]

def stronglyAmbiguousLift (div : K →+ I) (s : I →+ I) : AddSubgroup I :=
  div.range ⊔ (delta s).ker

private theorem delta_apply (s : I →+ I) (a : I) : delta s a = s a - a := rfl

private theorem witnessIndependence (div : K →+ I) (norm : K →+ N) (s : I →+ I)
    (h90 : ∀ z : K, norm z = 0 → ∃ w, div z = delta s (div w))
    {x y : K} {a a' b : I} {m : ℕ}
    (hn : norm x = norm y)
    (ha : delta s a = div x - m • b) (ha' : delta s a' = div y - m • b) :
    a - a' ∈ stronglyAmbiguousLift div s := by
  obtain ⟨w, hw⟩ := h90 (x - y) (by rw [map_sub, hn, sub_self])
  apply AddSubgroup.mem_sup.mpr
  refine ⟨div w, ⟨w, rfl⟩, a - a' - div w, ?_, by abel⟩
  rw [AddMonoidHom.mem_ker, map_sub, map_sub, ha, ha', ← hw, map_sub]
  abel

section LayerTransport
variable {K' I' N' : Type*}
variable [AddCommGroup K'] [AddCommGroup I'] [AddCommGroup N']

private theorem transportStronglyAmbiguous (div : K →+ I) (div' : K' →+ I')
    (s : I →+ I) (s' : I' →+ I') (j : I →+ I') (f : K →+ K')
    (hd : ∀ z, j (div z) = div' (f z)) (hs : ∀ a, j (s a) = s' (j a)) :
    stronglyAmbiguousLift div s ≤ (stronglyAmbiguousLift div' s').comap j := by
  intro a ha
  change j a ∈ stronglyAmbiguousLift div' s'
  obtain ⟨y, ⟨z, rfl⟩, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp ha
  apply AddSubgroup.mem_sup.mpr
  refine ⟨div' (f z), ⟨f z, rfl⟩, j w, ?_, by rw [map_add, hd]⟩
  rw [AddMonoidHom.mem_ker, delta_apply, ← hs, ← map_sub, ← delta_apply,
    AddMonoidHom.mem_ker.mp hw, map_zero]

def transportQuotient (div : K →+ I) (div' : K' →+ I')
    (s : I →+ I) (s' : I' →+ I') (j : I →+ I') (f : K →+ K')
    (hd : ∀ z, j (div z) = div' (f z)) (hs : ∀ a, j (s a) = s' (j a)) :
    (I ⧸ stronglyAmbiguousLift div s) →+ (I' ⧸ stronglyAmbiguousLift div' s') :=
  QuotientAddGroup.map _ _ j (transportStronglyAmbiguous div div' s s' j f hd hs)

private theorem primitiveWitnessScaling (div : K →+ I) (div' : K' →+ I')
    (norm : K →+ N) (norm' : K' →+ N')
    (s : I →+ I) (s' : I' →+ I') (j : I →+ I') (f : K →+ K')
    (g : N →+ N')
    (hd : ∀ z, j (div z) = div' (f z)) (hs : ∀ a, j (s a) = s' (j a))
    (h90' : ∀ z : K', norm' z = 0 → ∃ w, div' z = delta s' (div' w))
    {x : K} {x' : K'} {a b : I} {a' b' : I'} {u : N} {u' : N'}
    {m m' k h : ℕ}
    (hx : norm x = m • u) (hx' : norm' x' = m' • u')
    (ha : delta s a = div x - m • b)
    (ha' : delta s' a' = div' x' - m' • b')
    (hb : j b = h • b') (hu : g u = h • u')
    (hn : ∀ z, norm' (f z) = g (norm z))
    (hscale : m * h = k * m') :
    transportQuotient div div' s s' j f hd hs
        (QuotientAddGroup.mk' (stronglyAmbiguousLift div s) a) =
      k • QuotientAddGroup.mk' (stronglyAmbiguousLift div' s') a' := by
  rw [← map_nsmul]
  change QuotientAddGroup.map _ _ j _ _ = _
  rw [QuotientAddGroup.map_mk', QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_iff_sub_mem]
  apply witnessIndependence div' norm' s' h90' (x := f x) (y := k • x')
    (m := k * m') (b := b')
  · rw [hn, hx, map_nsmul, hu, map_nsmul, hx', smul_smul, smul_smul, hscale]
  · rw [delta_apply, ← hs, ← map_sub, ← delta_apply, ha, map_sub, hd, map_nsmul,
      hb, smul_smul, hscale]
  · rw [map_nsmul, ha', nsmul_sub, smul_smul, map_nsmul]

private theorem scaledCyclicKernel (f : E →+ L) (a : E) (a' : L) {k : ℕ} (hk : k ≠ 0)
    (h : f a = k • a') :
    ∀ t : ℕ, f (t • a) = 0 ↔
      addOrderOf a' / (addOrderOf a').gcd k ∣ t := by
  intro t
  rw [map_nsmul, h, ← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_nsmul' _ hk]


theorem primitive_norm_witness_transfer (div : K →+ I) (div' : K' →+ I')
    (norm : K →+ N) (norm' : K' →+ N')
    (s : I →+ I) (s' : I' →+ I') (j : I →+ I') (f : K →+ K')
    (g : N →+ N')
    (hd : ∀ z, j (div z) = div' (f z)) (hs : ∀ a, j (s a) = s' (j a))
    (h90' : ∀ z : K', norm' z = 0 → ∃ w, div' z = delta s' (div' w))
    {x : K} {x' : K'} {a b : I} {a' b' : I'} {u : N} {u' : N'}
    {m m' k h : ℕ}
    (hx : norm x = m • u) (hx' : norm' x' = m' • u')
    (ha : delta s a = div x - m • b)
    (ha' : delta s' a' = div' x' - m' • b')
    (hb : j b = h • b') (hu : g u = h • u')
    (hn : ∀ z, norm' (f z) = g (norm z))
    (hscale : m * h = k * m') (hk : k ≠ 0) :
    (
    transportQuotient div div' s s' j f hd hs
        (QuotientAddGroup.mk' (stronglyAmbiguousLift div s) a) =
      k • QuotientAddGroup.mk' (stronglyAmbiguousLift div' s') a') ∧ (∀ t : ℕ,
      transportQuotient div div' s s' j f hd hs
          (t • QuotientAddGroup.mk' (stronglyAmbiguousLift div s) a) = 0 ↔
        addOrderOf (QuotientAddGroup.mk' (stronglyAmbiguousLift div' s') a') /
          (addOrderOf (QuotientAddGroup.mk' (stronglyAmbiguousLift div' s') a')).gcd k ∣ t) := by
  have h' := primitiveWitnessScaling div div' norm norm' s s' j f g hd hs h90'
    hx hx' ha ha' hb hu hn hscale
  exact ⟨h', scaledCyclicKernel _ _ _ hk h'⟩

end LayerTransport

end PrimitiveNormWitnessTransfer

#print axioms PrimitiveNormWitnessTransfer.primitive_norm_witness_transfer
