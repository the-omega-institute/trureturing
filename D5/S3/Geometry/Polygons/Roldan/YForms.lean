/- GID: D5/S3/Geometry/Polygons/Roldan/YForms
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Apply the wedge bound to the geometric Y partition form. -/

import D5.S3.Geometry.Polygons.Roldan.YBound
import D5.S3.Geometry.Polygons.Roldan.Interfaces
import D5.S3.Geometry.Polygons.Roldan.Noncongruence
import Mathlib.Tactic.FinCases

/-! Apply the wedge bound to the geometric Y partition form. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.YBound

open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Defect

private theorem isY_of_YForm {n : ℤ} {p : Pieces} (hy : YForm n p) : IsY n p := by
  obtain ⟨σ,a,b,opposite,hi,h₁,h₂,h₃⟩ := hy
  let c (i : Fin 3) : Finset Cell := ![p.first,p.second,p.third] i
  let q : Pieces := ⟨c (σ 0),c (σ 1),c (σ 2)⟩
  have bounds : -(n:ℝ) < a ∧ (a:ℝ) < n ∧ -(n:ℝ) < b ∧ (b:ℝ) < n ∧
      -(n:ℝ) < (a:ℝ)+b ∧ (a:ℝ)+b < n := by
    simpa only [latticePoint, hex, Bounds.strict, Set.mem_ofPred_eq, Int.cast_neg] using hi
  obtain ⟨ax,ax',bylo,byhi,slo,shi⟩ := bounds
  have interior : InteriorApex n a b :=
    ⟨by exact_mod_cast ax, by exact_mod_cast ax', by exact_mod_cast bylo,
      by exact_mod_cast byhi, by exact_mod_cast slo, by exact_mod_cast shi⟩
  refine ⟨opposite,a,b,q,interior,?_,?_,?_,?_⟩
  · change piece p (σ 0) = _
    rw [h₁]
    cases opposite <;> ext z <;>
      simp [wedgeBounds, firstWedge, hex, Bounds.reflect, Bounds.region, between,
        Axis.lower, Axis.upper, Axis.coord] <;>
      constructor
    all_goals
      first
      | rintro ⟨⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hs,hs'⟩,j₁⟩,j₂⟩
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      | rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hs,hs'⟩
        exact ⟨⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
          by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  · change piece p (σ 1) = _
    rw [h₂]
    cases opposite <;> ext z <;>
      simp [wedgeBounds, secondWedge, hex, Bounds.reflect, Bounds.region, between,
        Axis.lower, Axis.upper, Axis.coord] <;>
      constructor
    all_goals
      first
      | rintro ⟨⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hs,hs'⟩,j₁⟩,j₂⟩
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      | rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hs,hs'⟩
        exact ⟨⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
          by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  · change piece p (σ 2) = _
    rw [h₃]
    cases opposite <;> ext z <;>
      simp [wedgeBounds, thirdWedge, hex, Bounds.reflect, Bounds.region, between,
        Axis.lower, Axis.upper, Axis.coord] <;>
      constructor
    all_goals
      first
      | rintro ⟨⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hs,hs'⟩,j₁⟩,j₂⟩
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      | rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hs,hs'⟩
        exact ⟨⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
          by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  · have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    dsimp only [q]
    generalize eq₀ : σ 0 = i at h01 h02 ⊢
    generalize eq₁ : σ 1 = j at h01 h12 ⊢
    generalize eq₂ : σ 2 = k at h02 h12 ⊢
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [c, cyclePieces, swapPieces]
theorem minimum_at_source_floor_from_chords (n : ℕ) (hn : 2 ≤ n)
    (exhaustive : ExhaustiveClassification)
    (chordBounds : ∀ p : Pieces, p.Partitions n → p.Noncongruent → TwoChordForm n p →
      3*(n:ℤ)^2 ≤ doubledDefect p ∨
      (∃ x : ℤ, (n:ℤ) < x ∧ x < 2*n ∧ tDefect n x ≤ doubledDefect p) ∨
      (∃ x y : ℤ, (n:ℤ) < x ∧ x < y ∧ y < 2*n ∧ doubledDefect p = fullDefect n x y)) :
    let k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    Attainable n (candidate n k) ∧ ∀ d, Attainable n d → candidate n k ≤ d := by
  apply minimum_at_source_floor_with_y n hn ?_
    (fun _ => Noncongruence.tCut_best_noncongruent)
  intro p hp hnc
  have hn' : (0:ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases exhaustive n p hn' hp with hc | hy
  · rcases chordBounds p hp hnc hc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (isY_of_YForm hy))

end D5.S3.Geometry.Polygons.Roldan.YBound
