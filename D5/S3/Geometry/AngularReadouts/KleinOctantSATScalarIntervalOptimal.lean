/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntervalOptimal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntervalOptimal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify one-query pole-free rational decoding of the signed integer interval. At each separating ordinary node the least possible maximum numerator and denominator degree is exactly the input magnitude bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalLower
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalProducts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalOptimal
open Polynomial
open KleinOctantSATScalarSignedInterval (answer Reads Separated pos_query neg_query)
open KleinOctantSATScalarIntervalProducts (base offset nodes numerator denominator)
set_option autoImplicit false
variable {B : ℕ} {t : ℚ}

private theorem positive_case (sep : Separated B t) (j : Fin B) :
    let y := base t+offset j
    (denominator B t).eval y≠0 ∧ (numerator B t).eval y/(denominator B t).eval y=offset j := by
  dsimp only
  have zero := KleinOctantSATScalarIntervalProducts.on_grid t 1 j
  rw [one_mul] at zero
  have nz := KleinOctantSATScalarIntervalProducts.other_positive sep j
  simp only [denominator,numerator,eval_add,eval_mul,eval_sub,eval_C,eval_X,zero,mul_zero,add_zero,
    sub_zero,add_sub_cancel_left]
  exact ⟨nz,(div_eq_iff nz).mpr rfl⟩

private theorem negative_case (sep : Separated B t) (nonzero : t≠0) (j : Fin B) :
    let y := base t+t*offset j
    (denominator B t).eval y≠0 ∧ (numerator B t).eval y/(denominator B t).eval y= -offset j := by
  dsimp only
  have zero := KleinOctantSATScalarIntervalProducts.on_grid t t j
  have nz := mul_ne_zero nonzero (KleinOctantSATScalarIntervalProducts.other_negative sep j)
  simp only [denominator,numerator,eval_add,eval_mul,eval_sub,eval_C,eval_X,zero,zero_add,zero_sub,add_sub_cancel_left]
  exact ⟨nz,(div_eq_iff nz).mpr (by ring)⟩

theorem reads (sep : Separated B t) (nonzero : t≠0) (ordinary : t≠ -1) :
    Reads B t (numerator B t) (denominator B t) := by
  intro z hz
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have nz := KleinOctantSATScalarIntervalProducts.at_origin B nonzero ordinary
      simpa [numerator,KleinOctantSATScalarSignedInterval.query,base] using nz
    | succ n =>
      let j : Fin B := ⟨n,hz⟩
      change (denominator B t).eval (answer t (n.succ:ℕ))≠0 ∧
        (numerator B t).eval (answer t (n.succ:ℕ))/(denominator B t).eval (answer t (n.succ:ℕ))=(n.succ:ℕ)
      rw [pos_query]
      simpa only [Nat.cast_succ,base,offset,j] using positive_case sep j
  | negSucc n =>
    let j : Fin B := ⟨n,hz⟩
    change (denominator B t).eval (answer t (-((n+1:ℕ):ℚ)))≠0 ∧
      (numerator B t).eval (answer t (-((n+1:ℕ):ℚ)))/(denominator B t).eval (answer t (-((n+1:ℕ):ℚ)))= -((n+1:ℕ):ℚ)
    rw [neg_query]
    simpa only [Nat.cast_succ,base,offset,j] using negative_case sep nonzero j

theorem zero_impossible (hB : 0<B) (p q : ℚ[X]) : ¬Reads B 0 p q := by
  intro valid
  have a := valid 0 (by simp)
  have b := valid (-1) (by norm_num; omega)
  simp [KleinOctantSATScalarSignedInterval.query] at a b
  have eq := a.2.resolve_right a.1
  have bad := b.2
  rw [eq,zero_div] at bad
  norm_num at bad

theorem budget_iff (hB : 0<B) (ordinary : t≠ -1) (D : ℕ) :
    (∃ p q : ℚ[X],p.natDegree≤D ∧ q.natDegree≤D ∧ Reads B t p q) ↔
      t≠0 ∧ Separated B t ∧ B≤D := by
  constructor
  · rintro ⟨p,q,hp,hq,valid⟩
    have low := KleinOctantSATScalarIntervalLower.lower hB ordinary valid
    exact ⟨fun ht => zero_impossible hB p q (ht ▸ valid),
      KleinOctantSATScalarIntervalLower.necessary valid,by omega⟩
  · rintro ⟨nz,sep,lim⟩
    have deg := KleinOctantSATScalarIntervalProducts.degrees hB t
    exact ⟨_,_,deg.1.trans lim,deg.2.trans lim,reads sep nz ordinary⟩

theorem negative_node (ht : t<0) : Separated B t := by
  intro i j
  exact ne_of_gt (lt_trans (mul_neg_of_neg_of_pos ht (by positivity)) (by positivity))

theorem direct (B : ℕ) : Reads B (-1) X 1 := by
  intro z _
  rw [KleinOctantSATScalarSignedInterval.query]
  split <;> simp

theorem empty_magnitude (t : ℚ) : Reads 0 t 0 1 := by
  intro z hz
  have zero : z=0 := by simpa using hz
  simp [zero]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalOptimal
