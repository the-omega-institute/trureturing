/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronSquareObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronSquareObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonsingular tetrahedral metric with square Gram determinant still has no rational realization. Its first spoke would represent seven by three rational squares, ruled out by descent modulo eight. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronRational
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronDecision

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronSquareObstruction
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronGram KleinOctantSATTetrahedronRational
open KleinOctantSATCoordinateClearing

private def reduce₂ : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2∣8) _
private theorem even_residues : ∀ x y z d : ZMod 8, x^2+y^2+z^2=7*d^2 →
    reduce₂ x=0 ∧ reduce₂ y=0 ∧ reduce₂ z=0 ∧ reduce₂ d=0 := by decide +kernel

private theorem even_all (x y z : ℤ) (d : ℕ) (h : x^2+y^2+z^2=7*(d:ℤ)^2) :
    (2:ℤ)∣x ∧ (2:ℤ)∣y ∧ (2:ℤ)∣z ∧ 2∣d := by
  have e := even_residues x y z d (by exact_mod_cast congrArg (Int.castRingHom (ZMod 8)) h)
  simpa only [map_intCast,map_natCast,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using e

private theorem no_integer (d : ℕ) (hd : 0<d) (x y z : ℤ) : x^2+y^2+z^2≠7*(d:ℤ)^2 := by
  induction d using Nat.strong_induction_on generalizing x y z with
  | h d ih =>
    intro eq
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,⟨k,hk⟩⟩ := even_all x y z d eq
    apply ih k (by omega) (by omega) u v w
    rw [hu,hv,hw,hk] at eq
    push_cast at eq
    nlinarith only [eq]

theorem no_rational (x y z : ℚ) : x^2+y^2+z^2≠7 := by
  intro eq
  let d := x.den*y.den*z.den
  let u : ℤ := x.num*y.den*z.den
  let v : ℤ := y.num*x.den*z.den
  let w : ℤ := z.num*x.den*y.den
  have convert (t : ℚ) : (t.num:ℚ)=t*t.den := (div_eq_iff (by exact_mod_cast t.den_ne_zero)).mp t.num_div_den
  have hx : (u:ℚ)=x*d := by dsimp [u,d]; push_cast; rw [convert x]; ring
  have hy : (v:ℚ)=y*d := by dsimp [v,d]; push_cast; rw [convert y]; ring
  have hz : (w:ℚ)=z*d := by dsimp [w,d]; push_cast; rw [convert z]; ring
  apply no_integer d (Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos) u v w
  have h : (u:ℚ)^2+(v:ℚ)^2+(w:ℚ)^2=7*(d:ℚ)^2 := by
    rw [hx,hy,hz]
    nlinarith only [congrArg (fun t : ℚ => t*(d:ℚ)^2) eq]
  exact_mod_cast h

def seven : Lengths ℤ := ![7,7,1,14,8,8]

theorem square_obstruction :
    (∃ D : Spokes ℝ, squared D=fun k => (seven k:ℝ)) ∧
    third (doubled (fun k => (seven k:ℚ)))/8=7^2 ∧
    ¬∃ D : Spokes ℚ, squared D=fun k => (seven k:ℚ) := by
  refine ⟨(KleinOctantSATTetrahedronDecision.check_iff _).mp (by decide +kernel),?_,?_⟩
  · norm_num [seven,third,doubled]
  · rintro ⟨D,h⟩
    have eq := congrFun h 0
    change pair (D 0) (D 0)=(7:ℚ) at eq
    exact no_rational _ _ _ (by simpa [pair,Fin.sum_univ_three,pow_two] using eq)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronSquareObstruction
