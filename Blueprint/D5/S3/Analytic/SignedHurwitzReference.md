# Determining the central sign of a bilateral Hurwitz operation

Section 38.18 supplies the bilateral action. For the two-axis reconstruction, prepare the known spinor q=(i+2j+2k)/3 and take Q=Ad(q). Given projective factors P,B in the tetrahedral rotation group T, the output rotation is M=P Q B⁻¹. The two oriented vector readings Mi and Mk determine M by its remaining column. The condition T∩QTQ⁻¹={I}, verified at this q in the cited reconstruction, makes the factor pair (P,B) unique. This prior calibration uses separate preparations before the identity-input sign measurement. To distinguish the remaining central sign, prepare the identity input and read the observable from §39.1 with a unit reference w. The signed comparison law K(d)=(1+d)/2 sends the two remaining outputs x and −x to probabilities differing by their signed overlap d=⟨w,x⟩. This calibration belongs to the bilateral operation decoder. A user of the result can import `D5.S3.Analytic.SignedHurwitzReference` directly. Its assumptions are the recovered projective labels, identity input and this specified signed measurement. Both the optimality bound and its attainment are unconditional in these finite geometric data. The result supplies no downstream conditional theorem about RH. [Two-axis label recovery](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264821569) · [Bilateral action, §38.18](https://github.com/the-omega-institute/trureturing-books/blob/c67712ef85efb16202bbbe1cb95093a38518623f/books/quantum-geometry/zh/ch38-s18-taiji-clifford-hopf-and-sixty-four-hexagram-fractran-gates.md) · [Signed comparison, §39.1](https://github.com/the-omega-institute/trureturing-books/blob/c67712ef85efb16202bbbe1cb95093a38518623f/books/quantum-geometry/zh/ch39-s24-axiom-omega-origin-free-ternary-comparison-closure.md)

The real module lists the 24 doubled identity-input units, eight axial vectors ±2eᵢ and all sixteen sign vectors (±1,±1,±1,±1). The native OmegaMath certificate below obtains this same set from all products of signed Hurwitz units with the right factor conjugated. The real module checks both directions of the correspondence with signed root pairs. For its actual unit x, doubled integer vector u=2x and root r=Gx, the Gram map satisfies 2⟨w,x⟩=⟨Gw,r⟩. The declaration `atlas_margin` proves that the root margin is equivalent to a bound on the 24 signed antipodal probability gaps. The theorem `sharp_atlas_gap` states the upper bound on every unit reference and its attainment at (5,1,1,1)/√28, directly in terms of those probabilities.

The theorem `decode_inside` proves strict nearest-probability decoding for an error smaller than half the margin. At the optimal reference the second coordinate unit gives d=1/√28. Its two probabilities have midpoint 1/2, so an error of exactly 1/(2√28) can produce a tie. This explicit sharpness witness is `optimal_midpoint`. [Written proof and earlier strict replay](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7265120577)

## Kernel replay of the sharp central-sign margin for signed bilateral Hurwitz operations

For the identity input the possible spinors of the 288 operations run through the 24 binary tetrahedral units. Once the projective labels have been recovered, the two remaining outputs are $x$ and $-x$. Under the specified signed measurement $K(w,x)=(1+\langle w,x\rangle)/2$, their signed probability difference is $\langle w,x\rangle$. The optimum worst absolute probability difference over unit references is $1/\sqrt{28}$, attained by the **real unit** reference $(5,1,1,1)/\sqrt{28}$. Its numerator is integral, and its ray has rational projective coordinates. The nearest-probability decoder has open noise radius $1/(2\sqrt{28})$. [Source proof](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7264951679) · [Bilateral rotor table, §38.18](https://github.com/the-omega-institute/trureturing-books/blob/c67712ef85efb16202bbbe1cb95093a38518623f/books/quantum-geometry/zh/ch38-s18-taiji-clifford-hopf-and-sixty-four-hexagram-fractran-gates.md) · [Signed comparison, §39.1](https://github.com/the-omega-institute/trureturing-books/blob/c67712ef85efb16202bbbe1cb95093a38518623f/books/quantum-geometry/zh/ch39-s24-axiom-omega-origin-free-ternary-comparison-closure.md)

The strict Lean module starts with the pinned Hurwitz atlas and multiplies native integer Hamilton quaternions. It checks that every product of two doubled units, with conjugation on the right, gives an element of the doubled output list after clearing the extra factor of two. The identity right factor realizes all 24 outputs. Under $G(w,x,y,z)=(w+x,w-x,y+z,y-z)$ the doubled output list is a permutation of the 24 vectors $2(\pm e_i\pm e_j)$ with $i<j$. The norm relation follows from the stronger identity $\langle Gu,Gv\rangle=2\langle u,v\rangle$. A closed check shows that the reference numerator has squared norm 28 and minimum absolute pairing 2 with the doubled outputs.

For arbitrary nonnegative sorted coordinates $a,b,c,d$ at spacing at least $g\ge0$, Lean proves $14g^2\le a^2+b^2+c^2+d^2$. The application to $G w$ uses $g=2m$ where $m$ is a common lower bound on the absolute signed probabilities' differences. Thus $28m^2\le\lVert w\rVert^2$. This is finite Hamilton and Euclidean geometry. Its proof uses no assumption about zeta zeros or their ordinates. [Pinned Hurwitz atlas](https://github.com/the-omega-institute/omegamath/blob/7c27e57f7671c6739b42c5c0b6639f9dd3108f50/src/OmegaMath/Matrix/Mat2/Hurwitz.lean)

Lean 4.35.0 and the independent kernel checker replayed the strict certificate against OmegaMath v0.2.1. All 33 transitive source files for the three imported Omega modules were verified against their Git blob identifiers at the pinned release and compiled directly from source. To reproduce the strict library, check out the cited OmegaMath commit and run `lake build OmegaMath.Algebra.Quaternion OmegaMath.Matrix.Mat2.Hurwitz OmegaInit.Data.Int.Order`. Set `STRICT_LIB` to that checkout’s absolute `.lake/build/lib/lean` directory. The three witness results, distinctness and cardinalities, and realization by the identity right factor are axiom-free. The complete reports follow.

<details><summary>Strict certificate, replay commands and per-declaration audit</summary>

Save the source as `SignedHurwitz.lean`. Its SHA-256 is `c184e78584870878bd032af3dc406e453888a04f355a2877015ae046b8db1dac`. Set `STRICT_LIB` to the pinned release directory containing the compiled OmegaInit and OmegaMath modules.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH=".:$STRICT_LIB"
lean -o SignedHurwitz.olean SignedHurwitz.lean
leanchecker SignedHurwitz
cat > Audit.lean <<'LEAN'
module
prelude
import all SignedHurwitz
#print axioms Omega.SignedHurwitz.atlas_complete
#print axioms Omega.SignedHurwitz.roots_identity
#print axioms Omega.SignedHurwitz.cardinalities
#print axioms Omega.SignedHurwitz.products_closed
#print axioms Omega.SignedHurwitz.identity_realizes_outputs
#print axioms Omega.SignedHurwitz.gram_scaling
#print axioms Omega.SignedHurwitz.chamber_bound
#print axioms Omega.SignedHurwitz.signed_bound
#print axioms Omega.SignedHurwitz.witness_norm
#print axioms Omega.SignedHurwitz.witness_outputs
#print axioms Omega.SignedHurwitz.witness_chamber
LEAN
lean Audit.lean
```

```text
'Omega.SignedHurwitz.atlas_complete' depends on axioms: [propext]
'Omega.SignedHurwitz.roots_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Omega.SignedHurwitz.cardinalities' does not depend on any axioms
'Omega.SignedHurwitz.products_closed' depends on axioms: [propext]
'Omega.SignedHurwitz.identity_realizes_outputs' does not depend on any axioms
'Omega.SignedHurwitz.gram_scaling' depends on axioms: [propext, Quot.sound]
'Omega.SignedHurwitz.chamber_bound' depends on axioms: [propext, Quot.sound]
'Omega.SignedHurwitz.signed_bound' depends on axioms: [propext, Quot.sound]
'Omega.SignedHurwitz.witness_norm' does not depend on any axioms
'Omega.SignedHurwitz.witness_outputs' does not depend on any axioms
'Omega.SignedHurwitz.witness_chamber' does not depend on any axioms
```

```lean
module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Matrix.Mat2.Hurwitz
public import OmegaInit.Data.Int.Order

noncomputable section
@[expose] public section
namespace Omega.SignedHurwitz

instance : DecidableEq Quaternion := fun a b =>
  decidable_of_iff (a.w = b.w ∧ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z)
    ⟨fun h => Quaternion.ext h.1 h.2.1 h.2.2.1 h.2.2.2,
     fun h => h ▸ ⟨rfl,rfl,rfl,rfl⟩⟩

def atlas : List Hurwitz.Core :=
  [.scalar,.i,.j,.k,.ppp,.ppn,.pnp,.pnn,.npp,.npn,.nnp,.nnn]

def doubled (a : Hurwitz.Core) : Quaternion :=
  let v := a.doubled
  ⟨v.w,v.x,v.y,v.z⟩

def outputs : List Quaternion :=
  atlas.flatMap (fun a => [doubled a, Quaternion.scale (-1) (doubled a)])

def gramMap (u : Quaternion) : Quaternion :=
  ⟨u.w+u.x,u.w-u.x,u.y+u.z,u.y-u.z⟩

/-- Two times the 24 roots with two signed nonzero entries. -/
def roots : List Quaternion :=
  ([(-2:Int),2]).flatMap (fun s => ([(-2:Int),2]).flatMap (fun t =>
    [⟨s,t,0,0⟩,⟨s,0,t,0⟩,⟨s,0,0,t⟩,⟨0,s,t,0⟩,⟨0,s,0,t⟩,⟨0,0,s,t⟩]))

theorem atlas_complete (a : Hurwitz.Core) : a ∈ atlas := by cases a <;> simp [atlas]

theorem roots_identity : (outputs.map gramMap).Perm roots := by decide

theorem cardinalities : outputs.length = 24 ∧ outputs.Nodup ∧ roots.length = 24 ∧ roots.Nodup := by
  decide

/-- A product of two doubled units equals twice a doubled output. -/
theorem products_closed : outputs.all (fun p => outputs.all (fun b =>
    decide (p.mul b.conj ∈ outputs.map (Quaternion.scale 2)))) = true := by decide +kernel

theorem identity_realizes_outputs : outputs.all (fun u =>
    decide (u.mul ((doubled .scalar).conj) = Quaternion.scale 2 u)) = true := by decide

theorem gram_scaling (u v : Quaternion) :
    (gramMap u).dot (gramMap v) = 2 * u.dot v := by
  change ((u.w+u.x)*(v.w+v.x)+(u.w-u.x)*(v.w-v.x))+
    ((u.y+u.z)*(v.y+v.z)+(u.y-u.z)*(v.y-v.z)) =
    2*((u.w*v.w+u.x*v.x)+(u.y*v.y+u.z*v.z))
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

private theorem square_mono (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) :
    a*a ≤ b*b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

/-- In the nonnegative sorted chamber, three consecutive gaps control the squared norm. -/
theorem chamber_bound (a b c d g : Int) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hab : a+g ≤ b) (hbc : b+g ≤ c) (hcd : c+g ≤ d) :
    14*(g*g) ≤ (a*a+b*b)+(c*c+d*d) := by
  have hb := square_mono g b hg (by omega)
  have hc := square_mono (g+g) c (by omega) (by omega)
  have hd := square_mono (g+g+g) d (by omega) (by omega)
  have hx := Int.mul_nonneg ha ha
  simp only [Int.add_mul,Int.mul_add] at hc hd
  omega

/-- For unnormalized transformed coordinates, consecutive gaps are twice the probability margin. -/
theorem signed_bound (w : Quaternion) (a b c d m : Int)
    (hn : (a*a+b*b)+(c*c+d*d) = 2*(w.dot w)) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hab : a+(m+m) ≤ b) (hbc : b+(m+m) ≤ c) (hcd : c+(m+m) ≤ d) :
    28*(m*m) ≤ w.dot w := by
  have h := chamber_bound a b c d (m+m) ha (by omega) hab hbc hcd
  simp only [Int.add_mul,Int.mul_add] at h
  omega

/-- Numerator of the optimal reference ray. -/
def witness : Quaternion := ⟨5,1,1,1⟩

theorem witness_norm : witness.dot witness = 28 := by decide

theorem witness_outputs : outputs.all (fun u => decide (2 ≤ (witness.dot u).natAbs)) = true ∧
    (outputs.map (fun u => (witness.dot u).natAbs)).contains 2 = true := by decide

theorem witness_chamber : gramMap witness = ⟨6,4,2,0⟩ := by decide

end Omega.SignedHurwitz
```

</details>
