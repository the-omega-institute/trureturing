/- GID: D5/S3/Zeros/FiniteBessel/UnipotentImage
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/UnipotentImage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral unipotent lifts at the actual chosen split places. -/

import OmegaBuild.Commands
import D5.S3.Zeros.GRH.New.Filling.CrudeBoundDefs

compile_only_with_mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open NumberField Matrix Finset Classical

namespace Filling

section Cutoff

variable {R n : Type} [CommRing R] [Fintype n]

private theorem cutGL_mem_unitriangular {e : R} (he : IsIdempotentElem e)
    {lev : n → ℕ} {a : GL n R} (ha : a ∈ unitriangular lev R) :
    cutGL he a ∈ unitriangular lev R := by
  intro i j hij
  change e * a i j + (1 - e) * (1 : Matrix n n R) i j = _
  rw [ha i j hij]
  ring

private theorem cutGL_commute_of_mul_eq_zero {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = 0)
    (a b : GL n R) : Commute (cutGL he a) (cutGL hf b) := by
  apply Units.ext
  change (e • a.val + (1 - e) • (1 : Matrix n n R)) *
      (f • b.val + (1 - f) • (1 : Matrix n n R)) =
    (f • b.val + (1 - f) • (1 : Matrix n n R)) *
      (e • a.val + (1 - e) • (1 : Matrix n n R))
  have hfe : f * e = 0 := by simpa [mul_comm] using hef
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_mul, mul_one]
  simp [hef, hfe, mul_sub, sub_mul]
  module

variable [StarRing R]

private def gramTwist (j a : GL n R) : GL n R := j⁻¹ * star a⁻¹ * j

private theorem gramTwist_mul (j a b : GL n R) :
    gramTwist j (a * b) = gramTwist j a * gramTwist j b := by
  simp [gramTwist, mul_assoc]

private theorem gramTwist_twice {j : GL n R} (hj : star j = j) (a : GL n R) :
    gramTwist j (gramTwist j a) = a := by
  simp [gramTwist, hj, mul_assoc]

private theorem star_idempotent {e : R} (he : IsIdempotentElem e) :
    IsIdempotentElem (star e) := by
  simpa only [star_mul] using congrArg star he.eq

private theorem gramTwist_cutGL (j a : GL n R) {e : R}
    (he : IsIdempotentElem e) :
    gramTwist j (cutGL he a) =
      cutGL (star_idempotent he) (gramTwist j a) := by
  apply Units.ext
  simp [gramTwist, cutGL, ← map_inv, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, mul_assoc, Matrix.star_eq_conjTranspose]

private theorem gramTwist_fixed_mem {j a : GL n R}
    (ha : gramTwist j a = a) : a ∈ U j.val := by
  have h : star a * j * a = j :=
    (congrArg (fun z : GL n R ↦ star a * j * z) ha.symm).trans
      (by simp [gramTwist, mul_assoc])
  simpa only [Units.val_mul, Units.coe_star, Matrix.star_eq_conjTranspose]
    using congrArg Units.val h

end Cutoff

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

private abbrev LiftPlace := Σ i, S.chosenPlaces i

private def liftPlaces : Set (FinPlace E) := Set.range fun p : LiftPlace S ↦ p.2.val

private theorem liftPlaces_conj_disjoint {w : FinPlace E} (hw : w ∈ liftPlaces S) :
    star w ∉ liftPlaces S := by
  rcases hw with ⟨⟨i, p⟩, rfl⟩
  rintro ⟨⟨j, q⟩, hq⟩
  exact (S.star_notMem_chosenPlaces (i := i) (j := j) p.property) (hq ▸ q.property)

private def liftIdempotent : Ô E := ⟨idem (liftPlaces S), idem_mem_Ô _⟩

private theorem liftIdempotent_mul_self : IsIdempotentElem (liftIdempotent S) := by
  exact Subtype.ext (idem_mul_self (liftPlaces S))

private theorem liftIdempotent_mul_star :
    liftIdempotent S * star (liftIdempotent S) = 0 := by
  apply Subtype.ext
  ext w
  by_cases hw : w ∈ liftPlaces S
  · have hs := liftPlaces_conj_disjoint S hw
    simp [liftIdempotent, coe_star_Ô, star_idem, idem_apply, hw, hs]
  · simp [liftIdempotent, coe_star_Ô, idem_apply, hw]

private theorem reduce_liftIdempotent (p : LiftPlace S) :
    S.reduceAboveG (p, false) (liftIdempotent S) = 1 := by
  have hp : p.2.val ∈ liftPlaces S := ⟨p, rfl⟩
  simp [liftIdempotent, reduceAboveG, hp]

private theorem reduce_star_liftIdempotent (p : LiftPlace S) :
    S.reduceAboveG (p, false) (star (liftIdempotent S)) = 0 := by
  have hp : p.2.val ∈ liftPlaces S := ⟨p, rfl⟩
  have hs := liftPlaces_conj_disjoint S hp
  simp [liftIdempotent, reduceAboveG, coe_star_Ô, star_idem, hs]

section Gram

variable (R : Type) [CommRing R]

private def liftGramInverseMiddle : 𝔰.Form R :=
  latMiddleGram 𝔰 0 + diagonal (Pi.single (Sum.inl 𝔰.k₀) (S.N : R))

private def liftGramUnit : GL 𝔰.BesselIndex R := by
  refine ⟨(S.latMiddle R).splitGram, (liftGramInverseMiddle S R).splitGram, ?_, ?_⟩
  all_goals
    apply splitGram_mul
    aesop (add simp [liftGramInverseMiddle, latMiddle, latMiddleGram, mul_apply, diagonal])

private theorem splitGram_level {T : 𝔰.Form R} {i j : 𝔰.BesselIndex}
    (h : T.splitGram i j ≠ 0) : FI.level i + FI.level j = 2 * 𝔰.ϱ := by
  rcases i with i | i | i <;> rcases j with j | j | j
  all_goals simp [splitGram, hyperbolicGram, FI.level, Matrix.one_apply] at h ⊢
  all_goals try omega
  all_goals split_ifs at h <;> simp_all <;> omega

private theorem liftGramUnit_mem_unitriangular [StarRing R]
    {a : GL 𝔰.BesselIndex R} (ha : a ∈ unitriangular FI.level R) :
    gramTwist (liftGramUnit S R) a ∈ unitriangular FI.level R := by
  intro i j hij
  have hai : a⁻¹ ∈ unitriangular FI.level R := inv_mem ha
  have hterm (r t : 𝔰.BesselIndex) :
      (liftGramUnit S R)⁻¹ i r * star (a⁻¹ t r) * liftGramUnit S R t j =
      (liftGramUnit S R)⁻¹ i r * (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) r t *
        liftGramUnit S R t j := by
    by_cases hr : (liftGramUnit S R)⁻¹ i r = 0
    · simp [hr]
    by_cases ht : liftGramUnit S R t j = 0
    · simp [ht]
    have hir : FI.level i + FI.level r = 2 * 𝔰.ϱ :=
      splitGram_level R (T := liftGramInverseMiddle S R) hr
    have htj : FI.level t + FI.level j = 2 * 𝔰.ϱ :=
      splitGram_level R (T := S.latMiddle R) ht
    have hrt : FI.level r ≤ FI.level t := by omega
    have hentry := hai t r hrt
    have hs : star (a⁻¹ t r) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) r t := by
      rw [hentry]
      simp [Matrix.one_apply, eq_comm]
    rw [hs]
  change ((liftGramUnit S R)⁻¹.val * a⁻¹.valᴴ * (liftGramUnit S R).val) i j = _
  calc
    _ = ((liftGramUnit S R)⁻¹.val *
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) * (liftGramUnit S R).val) i j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro r _
      exact hterm r t
    _ = _ := by simp

end Gram

private theorem liftGramUnit_star : star (liftGramUnit S (Ô E)) = liftGramUnit S (Ô E) := by
  apply Units.ext
  change (S.latMiddle (Ô E)).splitGramᴴ = (S.latMiddle (Ô E)).splitGram
  exact IsHermUnit.conjTranspose_eq

/-- Every tuple in the actual finite block unipotent group has an integral Bessel-unipotent
lift for the filling's lattice Gram matrix. -/
theorem exists_integral_unipotent_lift (t : S.GRes)
    (ht : ∀ i w, t i w ∈ unitriangular FI.level (ResField w.val)) :
    ∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = t := by
  classical
  choose l hl using fun a b : 𝔰.BesselIndex ↦ S.exists_reduceAboveG_eq
    (fun p ↦ if p.2 then 0 else t p.1.1 p.1.2 a b)
  let A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) := fun a b ↦
    if FI.level a < FI.level b then l a b else (1 : Matrix _ _ (Ô E)) a b
  have hA : ∀ a b, FI.level b ≤ FI.level a → A a b = (1 : Matrix _ _ (Ô E)) a b := by
    intro a b hab
    simp [A, not_lt_of_ge hab]
  let a : GL 𝔰.BesselIndex (Ô E) := .mk'' A
    (by rw [det_eq_one_of_unitriangular hA]; exact isUnit_one)
  have ha : a ∈ unitriangular FI.level (Ô E) := by
    simpa [a] using hA
  have hared (p : LiftPlace S) :
      a.map (S.reduceAboveG (p, false)) = t p.1 p.2 := by
    ext r c
    by_cases hrc : FI.level r < FI.level c
    · simpa [a, A, hrc] using hl r c (p, false)
    · have htc := ht p.1 p.2 r c (le_of_not_gt hrc)
      simp [a, A, hrc, htc]
  let x := cutGL (liftIdempotent_mul_self S) a
  let j := liftGramUnit S (Ô E)
  let y := gramTwist j x
  have hx : x ∈ unitriangular FI.level (Ô E) := cutGL_mem_unitriangular _ ha
  have hy : y ∈ unitriangular FI.level (Ô E) := liftGramUnit_mem_unitriangular S (Ô E) hx
  have hc : Commute x y := by
    rw [show y = cutGL (star_idempotent (liftIdempotent_mul_self S)) (gramTwist j a) from
      gramTwist_cutGL j a (liftIdempotent_mul_self S)]
    exact cutGL_commute_of_mul_eq_zero _ _ (liftIdempotent_mul_star S) a (gramTwist j a)
  have hu : x * y ∈ U j.val := gramTwist_fixed_mem (by
    rw [gramTwist_mul, show gramTwist j x = y from rfl,
      show gramTwist j y = x from gramTwist_twice (liftGramUnit_star S) x]
    exact hc.eq.symm)
  let u₀ : (S.latMiddle (Ô E)).G := ⟨x * y, hu⟩
  let uFin : S.GFin := U.map (Ô E).subtype (by simp)
    (S.map_splitGram_latMiddle (Ô E).subtype) u₀
  have hK : uFin.val ∈ intGL 𝔰.BesselIndex (Ô E) := ⟨x * y, rfl⟩
  refine ⟨⟨uFin, hK⟩, ?_, ?_⟩
  · have hh : (x * y) ∈ unitriangular FI.level (Ô E) := mul_mem hx hy
    intro r c hrc
    simpa [uFin, u₀, U.map] using congrArg (fun z : Ô E ↦ z.val) (hh r c hrc)
  · have hxred (p : LiftPlace S) :
        x.map (S.reduceAboveG (p, false)) = t p.1 p.2 := by
      rw [show x.map (S.reduceAboveG (p, false)) =
          a.map (S.reduceAboveG (p, false)) from ?_, hared]
      ext r c
      change S.reduceAboveG (p, false)
        (liftIdempotent S * a r c +
          (1 - liftIdempotent S) * (1 : Matrix _ _ (Ô E)) r c) = _
      simp [reduce_liftIdempotent]
    have hyred (p : LiftPlace S) :
        y.map (S.reduceAboveG (p, false)) = 1 := by
      rw [show y = cutGL (star_idempotent (liftIdempotent_mul_self S)) (gramTwist j a) from
        gramTwist_cutGL j a (liftIdempotent_mul_self S)]
      ext r c
      change S.reduceAboveG (p, false)
        (star (liftIdempotent S) * gramTwist j a r c +
          (1 - star (liftIdempotent S)) * (1 : Matrix _ _ (Ô E)) r c) = _
      simp [reduce_star_liftIdempotent, Matrix.one_apply]
    have hured (p : LiftPlace S) :
        (x * y).map (S.reduceAboveG (p, false)) = t p.1 p.2 := by
      rw [map_mul, hxred, hyred, mul_one]
    ext i w r c
    have h := congrArg (fun g : GL 𝔰.BesselIndex (ResField w.val) ↦ g r c) (hured ⟨i, w⟩)
    simpa [Filling.reduction, uFin, u₀, U.map, reduceAboveG, intGL.map_apply] using h

/-- The actual reduction image of the integral Bessel unipotent group is the full product of
block unitriangular groups at the chosen places. -/
theorem reducedImage_besselU_eq :
    S.reducedImage besselU = Subgroup.pi Set.univ (fun i ↦
      Subgroup.pi Set.univ (fun w : S.chosenPlaces i ↦ unitriangular FI.level (ResField w.val))) := by
  ext t
  change (∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = t) ↔ _
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [Subgroup.mem_pi, Set.mem_univ, forall_true_left]
    intro i w r c hrc
    simpa using S.reduction_apply_congr (k := u) (1 : S.latStabilizer) i w (hu r c hrc)
  · intro ht
    apply exists_integral_unipotent_lift S t
    simpa only [Subgroup.mem_pi, Set.mem_univ, forall_true_left] using ht

end Filling
