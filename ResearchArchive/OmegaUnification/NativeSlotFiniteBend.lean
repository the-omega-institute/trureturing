import NativeSlotTailBend
namespace NativeSlotFiniteBend
open Real Set NativeSlotFinitePrime NativeSlotPrimeCorner NativeSlotTailBend NativeSlotCurvature
open D5.S3.Weil.Mertens.IntegratedExplicit
noncomputable section
set_option maxHeartbeats 2000000

def f (a b c d x : ℝ) := exp (x/2)*(a-b*x)+c*exp (-x/2)+d*exp (-5*x/2)

theorem df (a b c d x : ℝ) :
    HasDerivAt (f a b c d) (f (a/2-b) (b/2) (-c/2) (-5*d/2) x) x := by
  have i := hasDerivAt_id' x
  have h := (((i.div_const 2).exp.mul ((i.const_mul b).const_sub a)).add
    (((i.neg.div_const 2).exp).const_mul c)).add (((i.const_mul (-5)).div_const 2).exp.const_mul d)
  convert h using 1
  · rfl
  simp only [f,Pi.neg_apply]
  ring

def A := 1+eulerMascheroniConstant
def C := -log (2*π)
def F := f A 1 C (1/6)
def G := f (A/2-1) (1/2) (-C/2) (-5*(1/6)/2)
def H := f ((A/2-1)/2-1/2) (1/2/2) (-(-C/2)/2) (-5*(-5*(1/6)/2)/2)

theorem down (a b : ℝ) (p : 0 < a) (q : a < b) (u : b < 1/10) : H b < H a := by
  have s : StrictAntiOn H (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · unfold H f
      fun_prop
    intro x hx
    rw [interior_Icc] at hx
    have l : 0 < x := p.trans hx.1
    have r : x < 1/10 := hx.2.trans u
    unfold H
    rw [(df _ _ _ _ x).deriv]
    unfold f A C
    have m := exp_le_one_iff.mpr (by linarith : -x/2 ≤ 0)
    have n := add_one_le_exp (-5*x/2)
    have j : log (2*π) < 7 := by
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 2*π),pi_lt_four]
    have k := mul_lt_mul_of_pos_right j (exp_pos (-x/2))
    have z := mul_neg_of_pos_of_neg (exp_pos (x/2))
      (by linarith [eulerMascheroniConstant_lt_two_thirds] :
        ((1+eulerMascheroniConstant)/2-1)/2/2-1/2/2-1/2/2-1/2/2/2*x < 0)
    linarith
  exact s (left_mem_Icc.mpr q.le) (right_mem_Icc.mpr q.le) q

theorem incDown (g h : ℝ → ℝ) (d : ∀ x, HasDerivAt g (h x) x)
    (a b t : ℝ) (lt : a < b) (neg : ∀ x ∈ Ioo a b, h (x+t) < h x) :
    g (b+t)-g b < g (a+t)-g a := by
  have der (x : ℝ) : HasDerivAt (fun z => g (z+t)-g z) (h (x+t)-h x) x := by
    simpa using! ((d (x+t)).comp x ((hasDerivAt_id' x).add_const t)).sub (d x)
  have s : StrictAntiOn (fun z => g (z+t)-g z) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [(der x).deriv]
    exact sub_neg.mpr (neg x hx)
  exact s (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt

theorem strict (a b t : ℝ) (p : 0 < a-t) (q : a < b) (r : b+t < 1/10)
    (pt : 0 < t) : diff F t b < diff F t a := by
  have dF (x) : HasDerivAt F (G x) x := df _ _ _ _ x
  have dG (x) : HasDerivAt G (H x) x := df _ _ _ _ x
  have d (x) : HasDerivAt (fun z => F (z+t)-F z) (G (x+t)-G x) x := by
    simpa using! ((dF (x+t)).comp x ((hasDerivAt_id' x).add_const t)).sub (dF x)
  have l := incDown _ _ d (a-t) (b-t) t (by linarith) (by
    intro x hx
    exact incDown G H dG x (x+t) t (by linarith) (by
      intro z hz
      exact down z (z+t) (by linarith [hx.1,hz.1]) (by linarith) (by linarith [hx.2,hz.2])))
  simp only [sub_add_cancel] at l
  unfold diff
  linarith

theorem splitValue (x : ℝ) (p : 0 < x) (l : x < log 2) :
    value x = F x + tail x := by
  have ax : 1 < exp x := one_lt_exp_iff.mpr p
  have bx : exp x < 2 := (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mp l
  have fl : ⌊exp x⌋₊ = 1 := (Nat.floor_eq_iff (exp_pos _).le).mpr
    (by rw [Nat.cast_one,one_add_one_eq_two]; exact ⟨ax.le,bx⟩)
  unfold value
  rw [atFloor 1 _ fl,show (1:ℕ) = 0+1 by rfl,NativeSlotPrimeCorner.step]
  simp [branch,log_exp,F,f,A,C,tail,term,rate,trivialCoeff]
  have e : exp (x/2) = exp (-x/2)*exp x := by rw [← exp_add]; congr 1; ring
  rw [e,show (-(2:ℝ)⁻¹ + -2)*x = -(5*x)/2 by ring]
  ring

theorem bending (a b t : ℝ) (p : 0 < a-t) (q : a < b) (r : b+t < 1/10)
    (l : b+t < log 2) (pt : 0 < t) : bend t b < bend t a := by
  have s (x : ℝ) (i : a ≤ x) (j : x ≤ b) :
      bend t x = diff F t x + diff tail t x := by
    unfold bend diff
    rw [splitValue (x+t) (by linarith) (by linarith),
      splitValue x (by linarith) (by linarith),
      splitValue (x-t) (by linarith) (by linarith)]
    ring
  rw [s b q.le le_rfl,s a le_rfl q.le]
  exact add_lt_add_of_lt_of_le (strict a b t p q r pt) (tail_le a b t p q pt)

open NativeSlotInterior NativeSlotIsolatedHit NativeSlotIntegerGain NativeSlotDecoder
open NativeSlotRobustHit

theorem failure (rh : RiemannHypothesis) (B : ℝ) (p : 0 < B) :
    ∃ z : ℝ, Valid B z z ∧ (∀ i, ¬Hit z z i) ∧
      ∀ t : ℝ, 0 < t → t < z/10 → ¬Safe B z z t (level B/144) 1 := by
  let z := min (min B (log 2)) (1/10)/20
  have a := log_pos (by norm_num : (1:ℝ)<2)
  have zp : 0 < z := by unfold z; positivity
  have l : 20*z ≤ min B (log 2) := by
    unfold z
    linarith [min_le_left (min B (log 2)) (1/10)]
  have u : 20*z ≤ 1/10 := by
    unfold z
    linarith [min_le_right (min B (log 2)) (1/10)]
  have m := l.trans (min_le_right _ _)
  have empty : ∀ i, ¬Hit z z i := by
    rintro i ⟨n,e,_⟩
    have j : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have lo : 1 < exp (z+i.val*z) := one_lt_exp_iff.mpr (by positivity)
    have hi : exp (z+i.val*z) < 2 := by
      rw [← lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)]
      nlinarith
    rw [e] at lo hi
    have r : 1 < n := by exact_mod_cast lo
    have s : n < 2 := by exact_mod_cast hi
    omega
  refine ⟨z,⟨zp,zp,by linarith [l.trans (min_le_left _ _)]⟩,empty,?_⟩
  intro t pt st safe
  have f : 0 < floorSignal B := by unfold floorSignal; positivity
  have g : 0 ≤ level B/144 := by linarith [(better B p).1]
  have zero := ((critical B z z t _ pt g 1 (by decide) (by decide) rfl).mp safe).2 (empty 1)
  have pos := NativeSlotCurvature.positive rh z z t (by linarith) (by linarith) pt
    (fun x y i j k => bending x y t (by linarith) j (by linarith) (by linarith) pt)
  exact pos.ne' zero

#print axioms failure
end
end NativeSlotFiniteBend
