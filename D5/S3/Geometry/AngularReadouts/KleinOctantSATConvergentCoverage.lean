/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATConvergentCoverage
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATConvergentCoverage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Show that the finite Euclidean scan contains every convergent of its nonnegative rational input, including its finite endpoint. Apply Legendre to cover every sufficiently accurate rational. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentScan
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentCoverage
open KleinOctantSATConvergentScan (Pair candidates first_mem lift_mem)
set_option autoImplicit false

def value (v : Pair) : ℚ := (v.1 : ℚ)/v.2

private theorem covers (a b n : ℕ) (hb : 0<b) : ∃ v∈candidates a b,
    0<v.2 ∧ (b≤a → 0<v.1) ∧ value v=((a : ℝ)/b).convergent n := by
  have fl : ⌊(a : ℝ)/b⌋=((a/b : ℕ) : ℤ) := by rw [Int.floor_div_natCast,Int.floor_natCast]; rfl
  have initial := first_mem (a:=a) hb
  cases n with
  | zero => exact ⟨_,initial,Nat.zero_lt_one,fun h => Nat.div_pos h hb,by simp only [value,Nat.cast_one,div_one,Real.convergent_zero,fl,Int.cast_natCast]⟩
  | succ n =>
    by_cases hz : a%b=0
    · have ir : (a : ℝ)/b=(((a/b : ℕ) : ℤ) : ℝ) := by
        apply (div_eq_iff (by exact_mod_cast hb.ne')).mpr
        have := Nat.mod_add_div a b
        rw [hz,zero_add,mul_comm] at this
        exact_mod_cast this.symm
      exact ⟨_,initial,Nat.zero_lt_one,fun h => Nat.div_pos h hb,by rw [ir,Real.convergent_of_int]; simp only [value,Nat.cast_one,div_one,Int.cast_natCast]⟩
    · have hr := Nat.mod_lt a hb
      obtain ⟨v,hv,hq,hp,hvEq⟩ := covers b (a%b) n (Nat.pos_of_ne_zero hz)
      have hnum := hp hr.le
      refine ⟨_,lift_mem hb hv,hnum,fun h => ?_,?_⟩
      · dsimp
        omega
      · rw [Real.convergent_succ,fl,Int.fract_div_natCast_eq_div_natCast_mod,inv_div,←hvEq]
        simp only [value,Nat.cast_add,Nat.cast_mul,Int.cast_natCast,inv_div]
        rw [add_div, mul_div_cancel_right₀ _ (by exact_mod_cast hnum.ne')]
termination_by n

def fractions (x : ℚ) : List ℚ := (candidates x.num.natAbs x.den).map value

theorem accurate {x q : ℚ} (hx : 0≤x) (h : |x-q|<1/(2*(q.den : ℚ)^2)) :
    q∈fractions x := by
  have npos : 0≤x.num := Rat.num_nonneg.mpr hx
  have hcast : ((x.num.natAbs : ℕ) : ℤ)=x.num := Int.natAbs_of_nonneg npos
  have hval : (x.num.natAbs : ℝ)/x.den=(x : ℝ) := by
    rw [Rat.cast_def]
    have hnum := congrArg (Int.cast : ℤ → ℝ) hcast
    simpa only [Int.cast_natCast] using congrArg (fun t : ℝ => t/x.den) hnum
  obtain ⟨n,hn⟩ := Real.exists_rat_eq_convergent (ξ:=(x : ℝ)) (q:=q) (by simpa using (Rat.cast_lt (K:=ℝ)).mpr h)
  obtain ⟨v,hv,_,_,hvEq⟩ := covers x.num.natAbs x.den n x.den_pos
  exact List.mem_map.mpr ⟨v,hv,by rwa [hval,←hn] at hvEq⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentCoverage
