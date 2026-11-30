The real module proves the finite planar readout formula over every real phasor pair and its exact nonnegative homogeneity. The strict source below checks the native Hurwitz coordinates and actual attainment over the integer atlas. [Published certificate and independent kernel replay](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7265315270).

## Kernel certificate for the planar Hurwitz separation at every phasor

Use the two signed comparison planes with nominal angles $\arctan(1/3)$ and $\arctan 3$. For phasor $R+iS$, their four coefficients, multiplied by $\sqrt{10}$, are $(3R-S,R+3S,R-3S,3R+S)$. The affine readout $K(w,x)=(1+w\cdot x)/2$ gives $K(w,x)-K(w,-x)=w\cdot x$. For each output take the larger absolute difference over the two planes. The 64 bilateral gates on identity input give 23 distinct signed outputs. They include $+1$ and every Hurwitz unit except $-1$. Adjoining their negatives yields the full 24-unit signed atlas. The two-channel absolute reading is even in $x$, so the minimum of this score over the 23 outputs equals the minimum over the 24-unit atlas. With $A=\max(|R|,|S|)$ and $B=\min(|R|,|S|)$, the resulting distance $d$ satisfies
$$
\sqrt{10}\, d=\min(|A-3B|,2A-B).
$$

The exact coordinate-family and body-diagonal-family minima in this scaling are $|A-3B|$ and $\min(A+2B,2A-B)$, respectively. The coordinate family realizes the full minimum exactly when $4B\le 3A$. The body family realizes it exactly when $B=0$ or $4B\ge 3A$. Thus the two families tie both on the pure coordinate phasors $B=0$ and at the positive-ratio crossover $4B=3A$. The full margin vanishes exactly on $A=3B$. The numerator of a rational phasor with common positive denominator $H$ gives the physical distance after division by $H\sqrt{10}$. [Spectral interpretation and analytic proof](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7265215821) · [Chapter 38.18, including the bilateral rotor table](https://github.com/the-omega-institute/trureturing-books/blob/c67712ef85efb16202bbbe1cb95093a38518623f/books/quantum-geometry/zh/ch38-s18-taiji-clifford-hopf-and-sixty-four-hexagram-fractran-gates.md)

The strict certificate works with actual doubled coordinates of the twelve projective representatives in the pinned atlas. Negating all coordinates leaves the two-channel reading unchanged, which supplies the other twelve signs. The certificate identifies the reading on every representative, proves the common lower-bound criterion and constructs attainment as an existential theorem. For a doubled unit the raw reading is twice the scaled minimum at an extremizer. The signed folded and unfolded phasor identities hold for arbitrary integer numerator coordinates. Lean 4.35.0 compiled and independently replayed the module. The audit below reports the axioms of every public theorem. [Native Hurwitz coordinates](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Matrix/Mat2/Hurwitz.lean) · [Identity output alphabet and signed overlap](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7265120577)

The formulas for the affine readings and their absolute gap hold for every real phasor. All affine readings on the signed atlas are probabilities in $[0,1]$ exactly when $3A+B\le\sqrt{10}$. The largest absolute scaled dot product on the coordinate axes is $3A+B$, and on the body diagonals it is $2A+B$. A normalized convex average of unit phasors satisfies the condition since $3A+B\le\sqrt{10}\sqrt{R^2+S^2}$.

If both opposite states must be produced by individual entries of the 64-gate table, the admissible pairs omit $\{1,-1\}$. For example, at $(R,S)=(1/4,3/4)$ the full signed atlas has scaled gap zero, while the minimum over those physically available pairs is $5/4$. In the cited spectral experiment, the weighted positive ordinates and the calibrated hardware specify that phasor. The all-ordinate calculation assumes classical RH for the location of the nontrivial zeros and uses Riemann–von Mangoldt counting for the short-time asymptotic. The integer certificate covers the finite minimum and the real module covers its continuous extension in the two phasor coordinates.
<details><summary>Strict certificate, replay commands and per-declaration audit</summary>

Save the source as `PlanarHurwitz.lean`. Its SHA-256 is `5d2e7e827c090220fbabfb3944ba95b510ba4b67776e850544af9cf73924e181`. Set `STRICT_LIB` to the pinned release directory containing the compiled OmegaInit and OmegaMath modules.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o PlanarHurwitz.olean PlanarHurwitz.lean
leanchecker PlanarHurwitz
cat > Audit.lean <<'LEAN'
module
prelude
import all PlanarHurwitz
#print axioms Omega.PlanarHurwitz.opposite_reading
#print axioms Omega.PlanarHurwitz.atlas_reading
#print axioms Omega.PlanarHurwitz.lower_iff
#print axioms Omega.PlanarHurwitz.attained
#print axioms Omega.PlanarHurwitz.axis_folded
#print axioms Omega.PlanarHurwitz.body_folded
#print axioms Omega.PlanarHurwitz.gap_folded
#print axioms Omega.PlanarHurwitz.blind_iff
#print axioms Omega.PlanarHurwitz.axis_active_iff
#print axioms Omega.PlanarHurwitz.body_active_iff
#print axioms Omega.PlanarHurwitz.gap_neg_s
#print axioms Omega.PlanarHurwitz.gap_swap
#print axioms Omega.PlanarHurwitz.all_phases
LEAN
lean Audit.lean
```

```text
'Omega.PlanarHurwitz.opposite_reading' depends on axioms: [propext, Quot.sound]
'Omega.PlanarHurwitz.atlas_reading' depends on axioms: [propext, Quot.sound]
'Omega.PlanarHurwitz.lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.PlanarHurwitz.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.PlanarHurwitz.axis_folded' depends on axioms: [propext, Quot.sound]
'Omega.PlanarHurwitz.body_folded' depends on axioms: [propext, Quot.sound]
'Omega.PlanarHurwitz.gap_folded' depends on axioms: [propext, Quot.sound]
'Omega.PlanarHurwitz.blind_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.PlanarHurwitz.axis_active_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.PlanarHurwitz.body_active_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.PlanarHurwitz.gap_neg_s' depends on axioms: [propext, Quot.sound]
'Omega.PlanarHurwitz.gap_swap' depends on axioms: [propext, Quot.sound]
'Omega.PlanarHurwitz.all_phases' depends on axioms: [propext, Quot.sound]
```

```lean
module
prelude
public import OmegaMath.Matrix.Mat2.Hurwitz
public import OmegaInit.Data.Int.Order

noncomputable section
@[expose] public section
namespace Omega.PlanarHurwitz

def mag (t : Int) := max t (-t)

/-- Maximum absolute difference in the two channels, for a doubled native output. -/
def reading (r s : Int) (v : Hurwitz.Coordinates) : Int :=
  max (mag ((3*r-s)*v.w+(r+3*s)*v.x)) (mag ((r-3*s)*v.y+(3*r+s)*v.z))

def negative (v : Hurwitz.Coordinates) : Hurwitz.Coordinates := ⟨-v.w,-v.x,-v.y,-v.z⟩

theorem opposite_reading (r s : Int) (v : Hurwitz.Coordinates) :
    reading r s (negative v) = reading r s v := by
  simp only [reading,negative,Int.mul_neg,← Int.neg_add]
  unfold mag
  omega

def axisGap (r s : Int) : Int :=
  min (min (mag (3*r-s)) (mag (r+3*s))) (min (mag (r-3*s)) (mag (3*r+s)))

def bodyGap (r s : Int) : Int :=
  max (min (mag (2*r+s)) (mag (r-2*s))) (min (mag (2*r-s)) (mag (r+2*s)))

def gap (r s : Int) : Int := min (axisGap r s) (bodyGap r s)

def level (r s : Int) : Hurwitz.Core → Int
  | .scalar => mag (3*r-s) | .i => mag (r+3*s)
  | .j => mag (r-3*s) | .k => mag (3*r+s)
  | .ppp | .pnn => max (mag (2*r+s)) (mag (2*r-s))
  | .ppn | .pnp => max (mag (2*r+s)) (mag (r+2*s))
  | .npp | .nnn => max (mag (r-2*s)) (mag (2*r-s))
  | .npn | .nnp => max (mag (r-2*s)) (mag (r+2*s))

theorem atlas_reading (r s : Int) (u : Hurwitz.Core) : reading r s u.doubled = 2*level r s u := by
  have mulNegOne (v : Int) : v*(Int.neg 1) = -v := by
    change v*(-1) = -v
    rw [Int.mul_neg,Int.mul_one]
  have z : Int.zero = (0:Int) := rfl
  have o : Int.one = (1:Int) := rfl
  have t : Int.two = (2:Int) := rfl
  cases u <;> simp only [reading,level,Hurwitz.Core.doubled,z,o,t,mulNegOne,mag] <;> omega

private theorem four_combinations (p q v w t : Int) :
    (t ≤ max p v ∧ t ≤ max p w ∧ t ≤ max q v ∧ t ≤ max q w) ↔
    t ≤ max (min p q) (min v w) := by omega

theorem lower_iff (r s t : Int) : (∀ u, t ≤ level r s u) ↔ t ≤ gap r s := by
  have hb := four_combinations (mag (2*r+s)) (mag (r-2*s)) (mag (2*r-s)) (mag (r+2*s)) t
  change (∀ u, t ≤ level r s u) ↔ t ≤ min (axisGap r s) (bodyGap r s)
  constructor
  · intro h
    have ha : t ≤ axisGap r s := by
      have h₀ := h .scalar
      have h₁ := h .i
      have h₂ := h .j
      have h₃ := h .k
      simp only [level] at h₀ h₁ h₂ h₃
      unfold axisGap
      omega
    have hd : t ≤ bodyGap r s := hb.mp ⟨h .ppp,h .ppn,h .npp,h .npn⟩
    omega
  · intro h u
    have ha : t ≤ axisGap r s := by omega
    have hd : t ≤ bodyGap r s := by omega
    have hv := hb.mpr hd
    unfold axisGap at ha
    cases u <;> simp only [level] <;> omega

/-- Some physical output actually realizes the finite minimum. -/
theorem attained (r s : Int) : ∃ u : Hurwitz.Core, reading r s u.doubled = 2*gap r s := by
  apply Classical.byContradiction
  intro h
  have hg := (lower_iff r s (gap r s)).mpr (Int.le_refl _)
  have hl : ∀ u, gap r s+1 ≤ level r s u := by
    intro u
    have hn : reading r s u.doubled ≠ 2*gap r s := fun e => h ⟨u,e⟩
    rw [atlas_reading] at hn
    have hu := hg u
    omega
  have := (lower_iff r s _).mp hl
  omega

theorem axis_folded (a b : Int) (h : b ≤ a) (hb : 0 ≤ b) :
    axisGap a b = mag (a-3*b) := by unfold axisGap mag; omega

theorem body_folded (a b : Int) (h : b ≤ a) (hb : 0 ≤ b) :
    bodyGap a b = min (a+2*b) (2*a-b) := by unfold bodyGap mag; omega

theorem gap_folded (a b : Int) (h : b ≤ a) (hb : 0 ≤ b) :
    gap a b = min (mag (a-3*b)) (2*a-b) := by
  rw [gap,axis_folded a b h hb,body_folded a b h hb]
  unfold mag
  omega

theorem blind_iff (a b : Int) (h : b ≤ a) (hb : 0 ≤ b) :
    gap a b = 0 ↔ a = 3*b := by rw [gap_folded a b h hb]; unfold mag; omega

theorem axis_active_iff (a b : Int) (h : b ≤ a) (hb : 0 ≤ b) :
    gap a b = axisGap a b ↔ 4*b ≤ 3*a := by
  rw [gap_folded a b h hb,axis_folded a b h hb]; unfold mag; omega

theorem body_active_iff (a b : Int) (h : b ≤ a) (hb : 0 ≤ b) :
    gap a b = bodyGap a b ↔ b = 0 ∨ 3*a ≤ 4*b := by
  rw [gap_folded a b h hb,body_folded a b h hb]; unfold mag; omega

private theorem axis_neg_s (r s : Int) : axisGap r (-s) = axisGap r s := by
  unfold axisGap mag
  omega

private theorem body_neg_s (r s : Int) : bodyGap r (-s) = bodyGap r s := by
  unfold bodyGap mag
  omega

private theorem axis_swap (r s : Int) : axisGap s r = axisGap r s := by
  unfold axisGap mag
  omega

private theorem body_swap (r s : Int) : bodyGap s r = bodyGap r s := by
  unfold bodyGap
  rw [show mag (2*s+r) = mag (r+2*s) by unfold mag; omega,
      show mag (s-2*r) = mag (2*r-s) by unfold mag; omega,
      show mag (2*s-r) = mag (r-2*s) by unfold mag; omega,
      show mag (s+2*r) = mag (2*r+s) by unfold mag; omega]
  omega

theorem gap_neg_s (r s : Int) : gap r (-s) = gap r s := by
  rw [gap,axis_neg_s,body_neg_s]
  rfl

theorem gap_swap (r s : Int) : gap s r = gap r s := by
  rw [gap,axis_swap,body_swap]
  rfl

private theorem gap_mag_s (r s : Int) : gap r (mag s) = gap r s := by
  by_cases h : 0 ≤ s
  · rw [show mag s = s by unfold mag; omega]
  · rw [show mag s = -s by unfold mag; omega, gap_neg_s]

/-- Closed formula for arbitrary signed integer phasor coordinates. -/
theorem all_phases (r s : Int) :
    let a := max (mag r) (mag s)
    let b := min (mag r) (mag s)
    gap r s = min (mag (a-3*b)) (2*a-b) := by
  have g : gap (mag r) (mag s) = gap r s := by
    rw [gap_mag_s, gap_swap, gap_mag_s, gap_swap]
  rw [← g]
  dsimp only
  by_cases h : mag s ≤ mag r
  · rw [show max (mag r) (mag s) = mag r by omega,show min (mag r) (mag s) = mag s by omega]
    exact gap_folded _ _ h (by unfold mag; omega)
  · rw [show max (mag r) (mag s) = mag s by omega,show min (mag r) (mag s) = mag r by omega,
      gap_swap]
    exact gap_folded _ _ (by omega) (by unfold mag; omega)

end Omega.PlanarHurwitz
```

</details>
