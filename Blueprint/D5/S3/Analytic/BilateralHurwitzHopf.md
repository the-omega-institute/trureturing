The main module uses Mathlib Hamilton quaternions. Its finite calculation on rational coordinates includes two explicit orbits. Coordinatewise scalar extension proves the square and cube identities for arbitrary input in every characteristic-zero field, including the real field. The integer strict certificate uses the published doubled Hurwitz atlas and native Omega quaternions. [Public strict source and independent replay receipt](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264772529).

The eight sign triples and their left/right Hamilton action are the gates of Quantum Geometry §38.18.3. There the Hamming-distance-two stratum already places the first iterate of the identity on a Pauli axis. The results below classify the second iterate, all three inner products in the orbit and the two Hopf readings. These identities follow from quaternion multiplication alone. To prepare the associated clock, choose a zero ½+iγ on the critical line with γ>0 and set its phase to exp(iγt). Hardy’s theorem gives infinitely many such zeros unconditionally. Classical RH is the stronger input that all nontrivial zeros of the Riemann zeta function lie on this line. The selected ordinate fixes the clock frequency. [Source of the bilateral gate family, §38.18.3](https://github.com/the-omega-institute/trureturing-books/blob/c67712ef85efb16202bbbe1cb95093a38518623f/books/quantum-geometry/zh/ch38-s18-taiji-clifford-hopf-and-sixty-four-hexagram-fractran-gates.md#sec-ch38-18-3)

## Orthogonal identity orbits of bilateral Hurwitz gates

Take $h_s=(1+s_1i+s_2j+s_3k)/2$ with $s\in\{-1,1\}^3$ and define $F_{s,t}(q)=h_s q\bar h_t$. Every one of the 64 gates satisfies $F_{s,t}^2=F_{-s,-t}$ and $F_{s,t}^3(q)=q$. Indeed $h_s^2=-h_{-s}$, and the two minus signs cancel in the bilateral action. The three states $1,F_{s,t}(1),F_{s,t}^2(1)$ are pairwise orthogonal in the Euclidean four-coordinate dot product exactly when $s$ and $t$ differ in two coordinates. This gives three choices of $t$ per $s$, hence 24 ordered pairs. [Experimental scope](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264648003)

Fix $H(q)=qi\bar q$. Among the 24 orthogonal triples the first and second iterates have equal Hopf readings exactly for the 8 ordered pairs with $s_1=t_1$. The readings are antipodal for the 16 pairs with $s_1\ne t_1$. For $(s,t)=(+++,+--)$ the iterates are $k,-j$ and their readings are $-i,-i$. For $(s,t)=(+++,-+-)$ the iterates are $i,-k$ and their readings are $i,-i$.

The strict certificate uses the published doubled coordinates of each octant, native Hamilton multiplication and conjugation, and the native four-coordinate dot product. Its first and second stored iterates have denominators $4$ and $16$, respectively. Since $H$ is quadratic, comparing the normalized readings amounts to testing whether the second Hopf numerator is $16$ or $-16$ times the first. [Hurwitz octants](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Matrix/Mat2/Hurwitz.lean) · [Hamilton quaternions](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Algebra/Quaternion.lean)

Lean 4.35.0 compiled this certificate and the independent kernel checker replayed it. The orthogonality and Hopf equivalences, the duplicate-free enumeration, both counts and the explicit examples are axiom-free. The composition and period identities and membership of every octant use only `propext`.

<details><summary>Strict source and individual axiom reports</summary>

Save the final Lean block as `HurwitzHopf.lean`. Its SHA-256 is `4c42e1b13f33cf082b4007218b7ead77013c692713db943bf95a9110354bdf29`. Set `STRICT_LIB` to the absolute library directory containing the compiled OmegaInit and OmegaMath modules from the pinned release. [OmegaMath v0.2.1](https://github.com/the-omega-institute/omegamath/releases/tag/v0.2.1)

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o HurwitzHopf.olean HurwitzHopf.lean
leanchecker HurwitzHopf
cat > Audit.lean <<'LEAN'
module
prelude
import all HurwitzHopf
#print axioms Omega.HurwitzHopf.wrap_comp
#print axioms Omega.HurwitzHopf.step_square
#print axioms Omega.HurwitzHopf.step_cube
#print axioms Omega.HurwitzHopf.orthogonal_iff
#print axioms Omega.HurwitzHopf.hopf_class
#print axioms Omega.HurwitzHopf.all_present
#print axioms Omega.HurwitzHopf.enumeration
#print axioms Omega.HurwitzHopf.class_counts
#print axioms Omega.HurwitzHopf.example_same
#print axioms Omega.HurwitzHopf.example_antipodal
LEAN
lean Audit.lean
```

```text
'Omega.HurwitzHopf.wrap_comp' depends on axioms: [propext]
'Omega.HurwitzHopf.step_square' depends on axioms: [propext]
'Omega.HurwitzHopf.step_cube' depends on axioms: [propext]
'Omega.HurwitzHopf.orthogonal_iff' does not depend on any axioms
'Omega.HurwitzHopf.hopf_class' does not depend on any axioms
'Omega.HurwitzHopf.all_present' depends on axioms: [propext]
'Omega.HurwitzHopf.enumeration' does not depend on any axioms
'Omega.HurwitzHopf.class_counts' does not depend on any axioms
'Omega.HurwitzHopf.example_same' does not depend on any axioms
'Omega.HurwitzHopf.example_antipodal' does not depend on any axioms
```

```lean
module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Matrix.Mat2.Hurwitz

noncomputable section
@[expose] public section
namespace Omega.HurwitzHopf

inductive Octant where
  | ppp | ppn | pnp | pnn | npp | npn | nnp | nnn
  deriving DecidableEq

def core : Octant → Hurwitz.Core
  | .ppp => .ppp | .ppn => .ppn | .pnp => .pnp | .pnn => .pnn
  | .npp => .npp | .npn => .npn | .nnp => .nnp | .nnn => .nnn

def opposite : Octant → Octant
  | .ppp => .nnn | .ppn => .nnp | .pnp => .npn | .pnn => .npp
  | .npp => .pnn | .npn => .pnp | .nnp => .ppn | .nnn => .ppp

def unitNum (a : Octant) : Quaternion :=
  let v := (core a).doubled
  ⟨v.w,v.x,v.y,v.z⟩

def wrap (a b q : Quaternion) := (a.mul q).mul b

/-- The numerator of the bilateral gate whose denominator is four. -/
def step (a b : Octant) (q : Quaternion) := wrap (unitNum a) (unitNum b).conj q

theorem wrap_comp (a b c d q : Quaternion) :
    wrap a b (wrap c d q) = wrap (a.mul c) (d.mul b) q := by
  simp only [wrap, Quaternion.mul_assoc]

private theorem wrap_scale (m n : Int) (a b q : Quaternion) :
    wrap (Quaternion.scale m a) (Quaternion.scale n b) q =
      Quaternion.scale (m.mul n) (wrap a b q) := by
  unfold wrap
  rw [Quaternion.scale_mul_left, Quaternion.scale_mul_left, Quaternion.scale_mul_right,
    Quaternion.scale_mul]

private theorem double_unit (a : Octant) :
    (unitNum a).mul (unitNum a) = Quaternion.scale (-2) (unitNum (opposite a)) := by
  cases a <;> rfl

private theorem opposite_inverse (a : Octant) :
    (unitNum (opposite a)).mul (unitNum a) = Quaternion.scalar 4 := by cases a <;> rfl

private theorem conj_unit (a : Octant) : (unitNum a).conj = unitNum (opposite a) := by
  cases a <;> rfl

private theorem opposite_twice (a : Octant) : opposite (opposite a) = a := by cases a <;> rfl

/-- Two steps at denominator sixteen equal one opposite-sign step at denominator four. -/
theorem step_square (a b : Octant) (q : Quaternion) :
    step a b (step a b q) = Quaternion.scale 4 (step (opposite a) (opposite b) q) := by
  unfold step
  rw [wrap_comp, double_unit, conj_unit, double_unit, ← conj_unit (opposite b), wrap_scale]
  rfl

/-- The third gate restores every input after dividing the numerator by sixty-four. -/
theorem step_cube (a b : Octant) (q : Quaternion) :
    step a b (step a b (step a b q)) = Quaternion.scale 64 q := by
  rw [step_square]
  change Quaternion.scale 4
    (wrap (unitNum (opposite a)) (unitNum (opposite b)).conj
      (wrap (unitNum a) (unitNum b).conj q)) = _
  rw [wrap_comp, conj_unit b, conj_unit (opposite b), opposite_twice,
    opposite_inverse, opposite_inverse, wrap, Quaternion.scalar_mul,
    Quaternion.mul_scalar, Quaternion.scale_mul, Quaternion.scale_mul]
  rfl

def pureI : Quaternion := ⟨0,1,0,0⟩
def hopf (q : Quaternion) := (q.mul pureI).mul q.conj

def differences (a b : Octant) : Nat :=
  (if (unitNum a).x = (unitNum b).x then 0 else 1) +
  (if (unitNum a).y = (unitNum b).y then 0 else 1) +
  (if (unitNum a).z = (unitNum b).z then 0 else 1)

def first (a b : Octant) := step a b Quaternion.one
def second (a b : Octant) := step a b (first a b)

private instance : DecidableEq Quaternion := fun a b =>
  decidable_of_iff (a.w = b.w ∧ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z)
    ⟨fun h => Quaternion.ext h.1 h.2.1 h.2.2.1 h.2.2.2, fun h => h ▸ ⟨rfl,rfl,rfl,rfl⟩⟩

/-- Exactly two sign differences give a three-point orthogonal orbit of the identity. -/
theorem orthogonal_iff (a b : Octant) :
    (Quaternion.one.dot (first a b) = 0 ∧ Quaternion.one.dot (second a b) = 0 ∧
      (first a b).dot (second a b) = 0) ↔ differences a b = 2 := by
  cases a <;> cases b <;> decide

/-- Equal Hopf values in the orthogonal orbits occur exactly when the first signs agree. -/
theorem hopf_class (a b : Octant) :
    differences a b = 2 →
    ((hopf (second a b) = Quaternion.scale 16 (hopf (first a b)) ↔
      (unitNum a).x = (unitNum b).x) ∧
     (hopf (second a b) = Quaternion.scale (-16) (hopf (first a b)) ↔
      (unitNum a).x ≠ (unitNum b).x)) := by
  cases a <;> cases b <;> decide

def allOctants : List Octant := [.ppp,.ppn,.pnp,.pnn,.npp,.npn,.nnp,.nnn]
def countClass (same : Bool) : Nat :=
  (allOctants.flatMap (fun a => allOctants.map (fun b => (a,b)))).countP (fun (a,b) =>
    decide (differences a b = 2) && (decide ((unitNum a).x = (unitNum b).x) == same))

theorem all_present (a : Octant) : a ∈ allOctants := by cases a <;> decide

theorem enumeration : allOctants.length = 8 ∧ allOctants.Nodup := by decide

theorem class_counts : countClass true = 8 ∧ countClass false = 16 := by decide

theorem example_same :
    first .ppp .pnn = ⟨0,0,0,4⟩ ∧ second .ppp .pnn = ⟨0,0,-16,0⟩ ∧
    hopf (first .ppp .pnn) = Quaternion.scale (-16) pureI ∧
    hopf (second .ppp .pnn) = Quaternion.scale (-256) pureI := by decide

theorem example_antipodal :
    first .ppp .npn = ⟨0,4,0,0⟩ ∧ second .ppp .npn = ⟨0,0,0,-16⟩ ∧
    hopf (first .ppp .npn) = Quaternion.scale 16 pureI ∧
    hopf (second .ppp .npn) = Quaternion.scale (-256) pureI := by decide

end Omega.HurwitzHopf
```

</details>
