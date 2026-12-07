/- GID: D5/S3/Geometry/AngularReadouts/EvenAngularWords
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/EvenAngularWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A certified algorithm returns an even path of at most 76 rational edges and its nonzero scale for every two-by-two rational matrix. -/
import D5.S3.Geometry.AngularReadouts.AffinePortGluing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace D5.S3.Geometry.AngularReadouts.EvenAngularWords
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
set_option autoImplicit false
set_option maxRecDepth 65536

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ
def s : ℚ := ∑ i : Address, angle i
def h : ℚ := ∑ i : Address, angle i ^ 2
def gram : Mat := !![64,s;s,h]
private def D (b : ℚ) : Mat := !![1,0;0,b]
private def L (b : ℚ) : Mat := !![1,0;b,1]
private def U (b : ℚ) : Mat := !![1,b;0,1]

def step (t : ℚ) : Mat := !![(t+2)/3*64,(t+2)/3*s;(t-1)/6*s,(t-1)/6*h]
def word (ts : List ℚ) : Mat := (ts.map step).prod

/-- Materialize four entries after each multiplication when replaying a long path. -/
private def replayRows : List ℚ → Vector (Vector ℚ 2) 2
  | [] => Vector.ofFn fun i => Vector.ofFn ((1 : Mat) i)
  | t :: ts =>
    let rows := replayRows ts
    let product := step t * Matrix.of (fun i j : Fin 2 => rows[i.val][j.val])
    Vector.ofFn fun i => Vector.ofFn (product i)

private def replay (ts : List ℚ) : Mat :=
  let rows := replayRows ts
  fun i j => rows[i.val][j.val]

@[csimp] private theorem word_replay : @word = @replay := by
  funext ts
  induction ts with
  | nil => ext i j; simp [word,replay,replayRows]
  | cons t ts ih =>
    change step t * word ts = _
    rw [ih]
    ext i j
    simp [replay,replayRows,Matrix.mul_apply]
    change (∑ k : Fin 2, step t i k * (replayRows ts)[k.val][j.val]) = _
    rw [Fin.sum_univ_two]
    rfl

def Attains (A : Mat) (bound : ℕ) : Prop :=
  ∃ ts : List ℚ, Even ts.length ∧ ts.length ≤ bound ∧ ∃ k : ℚ, k ≠ 0 ∧ word ts = k • A

/-- Executable edge parameters and normalization, together with their kernel certificates. -/
structure Compiled (A : Mat) (bound : ℕ) where
  edges : List ℚ
  even : Even edges.length
  length_le : edges.length ≤ bound
  multiplier : ℚ
  nonzero : multiplier ≠ 0
  evaluates : word edges = multiplier • A

private def widen {A : Mat} {m n : ℕ} (p : Compiled A m) (le : m ≤ n) : Compiled A n := by
  exact { p with length_le := p.length_le.trans le }

private def unit : Compiled 1 0 := ⟨[],⟨0,rfl⟩,by decide,1,one_ne_zero,by simp [word]⟩

private def compose {A B : Mat} {m n : ℕ} (ha : Compiled A m) (hb : Compiled B n) : Compiled (A*B) (m+n) := by
  obtain ⟨xs,hx,sx,k,hk,ex⟩ := ha
  obtain ⟨ys,hy,sy,l,hl,ey⟩ := hb
  refine ⟨xs++ys,by simpa using hx.add hy,by simpa using Nat.add_le_add sx sy,k*l,mul_ne_zero hk hl,?_⟩
  rw [word,List.map_append,List.prod_append,← word,← word,ex,ey,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

private def scale {A : Mat} {m : ℕ} {k : ℚ} (ha : Compiled A m) (hk : k ≠ 0) : Compiled (k • A) m := by
  obtain ⟨xs,hx,sx,l,hl,eq⟩ := ha
  refine ⟨xs,hx,sx,l/k,div_ne_zero hl hk,?_⟩
  rw [eq,smul_smul,div_mul_cancel₀ _ hk]

private def g : ℚ := -64/h
private def norm (a : ℚ) : ℚ := (1+4*a)/(1-2*a)
private def fac (a : ℚ) : ℚ := 1/(1-2*a)

private theorem edge (a : ℚ) (ha : 1-2*a ≠ 0) :
    step (norm a) = fac a • (D a * gram) := by
  have cancel : (1-2*a)*(1-2*a)⁻¹ = 1 := mul_inv_cancel₀ ha
  have c₀ : (norm a+2)/3 = fac a := by
    unfold norm fac
    linear_combination (-2/3:ℚ)*cancel
  have c₁ : (norm a-1)/6 = fac a*a := by
    unfold norm fac
    linear_combination (1/6:ℚ)*cancel
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step,c₀,c₁,D,gram] <;> ring

private def κ : ℚ := 4096+g*s*s
private theorem fixed : 1-2*g ≠ 0 ∧ 1-g ≠ 0 ∧ κ ≠ 0 ∧ h ≠ 0 := by decide +kernel

private def two_diag (b : ℚ) (hb : 1-2*(b*g) ≠ 0) : Compiled (D b) 2 := by
  have he : (D (b*g)*gram)*(D g*gram) = κ • D b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,gram,κ,g] <;> field_simp [fixed.2.2.2] <;> ring
  refine ⟨[norm (b*g),norm g],⟨1,rfl⟩,by simp,fac (b*g)*fac g*κ,
    mul_ne_zero (mul_ne_zero (one_div_ne_zero hb) (one_div_ne_zero fixed.1)) fixed.2.2.1,?_⟩
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,edge _ hb,edge _ fixed.1]
  rw [Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,mul_assoc]

private def diagonal (b : ℚ) : Compiled (D b) 4 := by
  by_cases ok : 1-2*(b*g) ≠ 0
  · exact widen (two_diag b ok) (by decide)
  · have eq : 1-2*(b*g) = 0 := not_ne_iff.mp ok
    have first := two_diag (2*b) (by intro hbad; linarith)
    have second := two_diag (1/2) (by convert fixed.2.1 using 1; ring)
    have joined := compose first second
    have he : D (2*b)*D (1/2) = D b := by simp [D]; ring
    rwa [he] at joined

private def P : Mat := gram*gram
private def plain : Compiled P 2 := by
  refine ⟨[-5,-5],⟨1,rfl⟩,by decide,1,one_ne_zero,?_⟩
  decide +kernel

private def S := P*P
private def q : ℚ := -(S 0 0 * P 0 1)/(S 0 1 * P 1 1)
private def lowerSeed := S*D q*P
private def upperSeed := P*D q*S
private def a := lowerSeed 0 0
private def b := lowerSeed 1 0
private def d := lowerSeed 1 1

private theorem seeds : lowerSeed = !![a,0;b,d] ∧ upperSeed = !![a,b;0,d] ∧
    a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 := by decide +kernel

private def shears (x : ℚ) : Compiled (L x) 18 × Compiled (U x) 18 := by
  by_cases hx : x = 0
  · subst x
    have hL : L 0 = 1 := by decide
    have hU : U 0 = 1 := by decide
    exact ⟨hL ▸ widen unit (by decide),hU ▸ widen unit (by decide)⟩
  let p := x*a/b
  let r := a/(p*d)
  obtain ⟨hl,hu,ha,hb,hd⟩ := seeds
  have hp : p ≠ 0 := div_ne_zero (mul_ne_zero hx ha) hb
  have left := compose (compose (diagonal p) (compose (compose (compose plain plain) (diagonal q)) plain)) (diagonal r)
  have right := compose (compose (diagonal r) (compose (compose plain (diagonal q)) (compose plain plain))) (diagonal p)
  change Compiled (D p * lowerSeed * D r) 18 at left
  change Compiled (D r * upperSeed * D p) 18 at right
  have eL : D p * lowerSeed * D r = a • L x := by
    rw [hl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,L,r,p] <;> field_simp
  have eU : D r * upperSeed * D p = a • U x := by
    rw [hu]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,U,r,p] <;> field_simp
  rw [eL] at left
  rw [eU] at right
  simpa [smul_smul,ha] using Prod.mk (scale left (inv_ne_zero ha)) (scale right (inv_ne_zero ha))

private def pivot (A : Mat) (hp : A 0 0 ≠ 0) : Compiled A 40 := by
  let p := A 0 0
  have known := scale (compose (compose (shears (A 1 0/p)).1 (diagonal ((A 0 0*A 1 1-A 0 1*A 1 0)/p^2)))
    (shears (A 0 1/p)).2) hp
  have eq : p • (L (A 1 0/p)*D ((A 0 0*A 1 1-A 0 1*A 1 0)/p^2)*U (A 0 1/p)) = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L,D,U,p] <;> field_simp [hp]
    ring
  rwa [eq] at known

private def firstColumn (A : Mat) (hn : A 0 0 ≠ 0 ∨ A 1 0 ≠ 0) : Compiled A 58 := by
  by_cases good : A 0 0 ≠ 0
  · exact widen (pivot A good) (by decide)
  · have zero : A 0 0 = 0 := not_ne_iff.mp good
    have nonzero : (U 1*A) 0 0 ≠ 0 := by
      simpa [U,Matrix.mul_apply,Fin.sum_univ_two,zero] using hn.resolve_left good
    have got := compose (shears (-1)).2 (pivot (U 1*A) nonzero)
    have cancel : U (-1)*U 1 = 1 := by decide +kernel
    rwa [← mul_assoc,cancel,one_mul] at got

/-- Singular matrices use the raw rank-one edge through D 0. This also
covers the identically zero factor. All paths have even length. -/
def compile (A : Mat) : Compiled A 76 := by
  by_cases first : A 0 0 ≠ 0 ∨ A 1 0 ≠ 0
  · exact widen (firstColumn A first) (by decide)
  push Not at first
  by_cases second : A 0 1 ≠ 0 ∨ A 1 1 ≠ 0
  · have shifted : (A*L 1) 0 0 ≠ 0 ∨ (A*L 1) 1 0 ≠ 0 := by
      simpa [L,Matrix.mul_apply,Fin.sum_univ_two,first.1,first.2] using second
    have got := compose (firstColumn _ shifted) (shears (-1)).1
    have cancel : L 1*L (-1) = 1 := by decide +kernel
    rwa [mul_assoc,cancel,mul_one] at got
  · push Not at second
    have z : A = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [first.1,first.2,second.1,second.2]
    let swap : Mat := !![0,1;1,0]
    have hs : Compiled swap 58 := firstColumn _ (Or.inr (by decide))
    have kill : D 0*swap*D 0 = 0 := by decide +kernel
    rw [z,← kill]
    exact widen (compose (compose (diagonal 0) hs) (diagonal 0)) (by decide)

theorem attain (A : Mat) : Attains A 76 :=
  let w := compile A
  ⟨w.edges,w.even,w.length_le,w.multiplier,w.nonzero,w.evaluates⟩

end D5.S3.Geometry.AngularReadouts.EvenAngularWords
