/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantOrderSpectrum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantOrderSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single two-parameter family has exactly 8*2^h-1 feasible roots and exponential cut rank in every permutation of whole bit columns. The root count can stay seven or grow exponentially on the same chains. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantDigitCut
import D5.S3.Geometry.AngularReadouts.KleinOctantBlockCut

namespace D5.S3.Geometry.AngularReadouts.KleinOctantOrderSpectrum
set_option autoImplicit false

open KleinOctantFoldedChain KleinOctantChainSpectrum KleinOctantEndpointLifts
open KleinOctantParityChain KleinOctantDigitCut
def scale (m h : ℕ) := 4*4^m*2^h
def denominator (m h : ℕ) := 12*scale m h
def count (h : ℕ) := 8*2^h-1
def sample (m h : ℕ) (j : Fin (count h)) : ℤ := 4*(scale m h:ℤ)+1+j.val

theorem margin (m h : ℕ) : 2*(4:ℤ)^m<scale m h := by
  have p : (0:ℤ)<4^m := by positivity
  have q : (1:ℤ)≤2^h := one_le_pow₀ (by decide)
  have le := mul_le_mul_of_nonneg_left q (show (0:ℤ)≤4*4^m by positivity)
  simp only [scale,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith

theorem spectrum (m h : ℕ) (k : ℤ) : rootAt m (denominator m h) k ↔ ∃ j, sample m h j=k := by
  have pos : 0<denominator m h := by unfold denominator scale; positivity
  rw [root_iff _ _ _ pos]
  have p : (0:ℤ)<4^m := by positivity
  have q : (0:ℕ)<2^h := by positivity
  let g : ℤ := scale m h
  have id : (denominator m h:ℤ)=12*g := by simp [g,denominator]
  have ge : g=4*(4:ℤ)^m*(2:ℤ)^h := by simp [g,scale]
  have countZ : (count h:ℤ)=8*(2:ℤ)^h-1 := by
    unfold count; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have upper : 2*(4:ℤ)^m*(3*k-12*g)<12*g ↔ k-4*g<8*2^h := by
    have rhs : 12*g=(6*4^m)*(8*(2:ℤ)^h) := by rw [ge]; ring
    have lhs : 2*(4:ℤ)^m*(3*k-12*g)=6*4^m*(k-4*g) := by ring
    rw [lhs,rhs,mul_lt_mul_iff_right₀ (by positivity)]
  rw [id,upper]
  constructor
  · rintro ⟨lo,hi⟩
    let j := k-4*g-1
    have nonneg : 0≤j := by dsimp [j]; omega
    have cap : (j.toNat:ℤ)<(count h:ℤ) := by rw [Int.toNat_of_nonneg nonneg,countZ]; dsimp [j]; omega
    refine ⟨⟨j.toNat,by exact_mod_cast cap⟩,?_⟩
    change 4*g+1+(j.toNat:ℤ)=k
    rw [Int.toNat_of_nonneg nonneg]; dsimp [j]; ring
  · rintro ⟨j,rfl⟩
    have cap : (j.val:ℤ)<(count h:ℤ) := by exact_mod_cast j.isLt
    rw [countZ] at cap
    change 0<3*(4*g+1+j.val)-12*g ∧ (4*g+1+j.val)-4*g<_
    omega

open scoped Classical in
theorem block_order {m h w : ℕ} (c : Fin m) (L : Chain m → Fin w → ℚ) (R : Fin w → Chain m → ℚ)
    (fac : ∀ f g : Chain m, fits f → onGrid (denominator m h) f → fits g → onGrid (denominator m h) g →
      (if projects (KleinOctantBlockCut.splice c (KleinOctantBlockCut.read f) (KleinOctantBlockCut.read g))
       then (1:ℚ) else 0)=∑ s, L f s*R s g) : count h≤w := by
  apply KleinOctantBlockCut.factor_width c (sample m h) _ (fun j => (spectrum m h _).2 ⟨j,rfl⟩) L R fac
  intro i j e
  apply Fin.ext; unfold sample at e; omega

open scoped Classical in
theorem column_order {m h w : ℕ} (low : Fin 2 → Bool) (split : low 0≠low 1) (H : Higher m)
    (L : Label m → Fin w → ℚ) (R : Fin w → Label m → ℚ)
    (fac : ∀ x y, (if projects (scaled (scale m h) (mix (scale m h) (fun _ _ => low) H x y))
      then (1:ℚ) else 0)=∑ s, L x s*R s y) : 2^(4*(m+1))≤w := by
  have seen (p : Address m) (_ : p ∈ (Finset.univ : Finset (Address m))) : active (fun _ _ => low) p := by
    cases a : low 0 <;> cases b : low 1 <;> simp_all [active,weight,digit]
  have le := cut_rank (margin m h) (fun _ _ => low) H Finset.univ seen L R fac
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm (m+1) 4] using le


end D5.S3.Geometry.AngularReadouts.KleinOctantOrderSpectrum
