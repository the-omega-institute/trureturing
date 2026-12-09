/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantClauseReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantClauseReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On an explicit power-of-two baseline, the projected grid arrays passing the physical clause-word restrictions are in bijection with the satisfying assignments of the monotone signed clause list. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseFiber

namespace D5.S3.Geometry.AngularReadouts.KleinOctantClauseReduction
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedChain KleinOctantFoldedInterval KleinOctantEndpointLifts
open KleinOctantMaskReader KleinOctantMaskChain KleinOctantClauseBits KleinOctantClauseFiber TernarySupportTransfer
variable {m n : ℕ}
abbrev Clauses (m n : ℕ) := Fin (m+1) → KleinOctantClauseBits.Mask n
def scale (m n : ℕ) := 32*4^m*2^n
def rootWord (a : Fin (m+1) → Array107 ℚ) (p : ℕ) := (3*(p:ℚ))*a 0 (coord 4 0)
def encode (s : Clauses m n) (pos : Fin (m+1) → Bool) (x : Bits n) (i : Fin (m+1)) :=
  point (scale m n) (rootOffset (4^i.val) x) (pickOffset (4^i.val) (s i) x) (threshold (4^i.val) (s i) (pos i))
def keeps (s : Clauses m n) (pos : Fin (m+1) → Bool) (a : Fin (m+1) → Array107 ℚ) :=
  ∃ f : Chain m, fits f ∧ onGrid (3*scale m n) f ∧ (∀ i j, (f i j).1=a i j) ∧
    (∃ x : Bits n, rootWord a (scale m n)=scale m n+(2:ℚ)^n+readWord x) ∧
    ∀ i, fixedWords (scale m n) (4^i.val) (s i) (pos i) (f i)

private theorem bounds (s : KleinOctantClauseBits.Mask n) (p : Bool) (x : Bits n) (i : Fin (m+1)) :
    4*rootOffset (4^i.val) x+4*threshold (4^i.val) s p<scale m n ∧
    pickOffset (4^i.val) s x<rootOffset (4^i.val) x := by
  let a := 4^i.val
  have pos : 0<a := by dsimp [a]; positivity
  have cap : a≤4^m := pow_le_pow_right₀ (by decide) (by omega)
  have h1 := bound x
  have h2 := bound (ones s)
  have h3 := bound (keep s x)
  have ht : threshold a s p≤a*2^n := by
    cases p
    · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ h2.le)
    · exact Nat.zero_le _
  have hd : rootOffset a x<a*(2*2^n) := Nat.mul_lt_mul_of_pos_left (by omega) pos
  have hq := Nat.mul_le_mul_right (2^n) cap
  have z : 0<a*2^n := Nat.mul_pos pos (by positivity)
  constructor
  · change 4*rootOffset a x+4*threshold a s p<_
    unfold scale
    rw [Nat.mul_left_comm a 2] at hd
    rw [Nat.mul_comm a (2^n)] at hd
    nlinarith only [ht,hd,hq,z]
  · apply Nat.mul_lt_mul_of_pos_left _ pos
    exact h3.trans_le (Nat.le_add_right _ _)

private theorem propagate {p : ℕ} {f : Chain m} (hf : fits f) (x : Bits n)
    (h0 : numeral p (f 0) (coord 4 0)=p+(2:ℚ)^n+readWord x) (i : Fin (m+1)) :
    numeral p (f i) (coord 4 0)=p+(rootOffset (4^i.val) x:ℚ) := by
  have eq (j : Fin (m+1)) := congrArg Prod.fst (KleinOctantFoldedInterval.ports (hf.1 j)).1
  induction i using Fin.induction with
  | zero => simpa [rootOffset,add_assoc] using h0
  | succ j ih =>
    have g := congrArg Prod.fst (hf.2.1 j)
    have v := congrArg Prod.fst (KleinOctantFoldedInterval.ports (hf.1 j.castSucc)).2.2.2
    change (f j.castSucc (slack 47)).1+(f j.succ (coord 0 2)).1=1 at g
    change (f j.castSucc (slack 47)).1=4*(mass (f j.castSucc)).1-1 at v
    have t : (f j.succ (coord 4 0)).1=4*(f j.castSucc (coord 4 0)).1-1 := by
      have a := eq j.succ
      change (f j.succ (coord 4 0)).1=1-(f j.succ (coord 0 2)).1 at a
      rw [eq j.castSucc]; linarith only [v,g,a]
    simp only [numeral,t,rootOffset,Fin.val_castSucc,Fin.val_succ,pow_succ,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_ofNat] at ih ⊢
    linear_combination 4*ih

theorem root_read (s : Clauses m n) (pos : Fin (m+1) → Bool) (x : Bits n) :
    rootWord (encode s pos x) (scale m n)=scale m n+(2:ℚ)^n+readWord x := by
  let p := scale m n
  let y (i : Fin (m+1)) := pickOffset (4^i.val) (s i) x
  let q (i : Fin (m+1)) := threshold (4^i.val) (s i) (pos i)
  have h := bounds (s 0) (pos 0) x (0 : Fin (m+1))
  let d := rootOffset 1 x
  have modl := local_model (p:=p) (d:=d) (y:=y 0) (q:=q 0) h.1 h.2 0
  have eq := congrArg Prod.fst (KleinOctantFoldedInterval.ports modl).1
  change point p d (y 0) (q 0) (coord 4 0)=1-point p d (y 0) (q 0) (coord 0 2) at eq
  have rd : data p d (y 0) (q 0) (coord 0 2)=2*p-(d:ℤ) := readout _ _ _ _ 0
  have pg : 0<p := by dsimp [p,scale]; positivity
  change 3*(p:ℚ)*point p d (y 0) (q 0) (coord 4 0)=_
  rw [eq]; unfold point; rw [rd]
  push_cast
  change _=(p:ℚ)+2^n+readWord x
  simp only [d,rootOffset,one_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  field_simp; ring

theorem bijection (s : Clauses m n) (pos : Fin (m+1) → Bool) (ne : ∀ i, 0<full (s i))
    (a : Fin (m+1) → Array107 ℚ) :
    keeps s pos a ↔ ∃! x : Bits n, (∀ i, sat (pos i) (s i) x) ∧ a=encode s pos x := by
  constructor
  · rintro ⟨f,hf,_,ha,⟨x,hx⟩,pins⟩
    have root : numeral (scale m n) (f 0) (coord 4 0)=_ := (congrArg (fun t : ℚ => (3*(scale m n:ℚ))*t) (ha 0 (coord 4 0))).trans hx
    have each (i) := necessity (by positivity : 0<4^i.val) (s i) (pos i) (ne i) x
      (bounds (s i) (pos i) x i).1 (bounds (s i) (pos i) x i).2 (hf.1 i) (propagate hf x root i) (pins i)
    refine ⟨x,⟨fun i => (each i).1,funext fun i => funext fun j => (ha i j).symm.trans ((each i).2 j)⟩,?_⟩
    intro u hu
    have e := root_read s pos u
    rw [←hu.2,hx] at e
    apply word_inj
    exact_mod_cast (show (readWord u:ℚ)=readWord x by linarith only [e])
  · rintro ⟨x,⟨ok,rfl⟩,_⟩
    let y (i : Fin (m+1)) := pickOffset (4^i.val) (s i) x
    let q (i : Fin (m+1)) := threshold (4^i.val) (s i) (pos i)
    let w := 2^n+readWord x
    have chain := realize (p:=scale m n) (w:=w) y q (fun i => (bounds (s i) (pos i) x i).1)
      (fun i => (bounds (s i) (pos i) x i).2)
    refine ⟨_,chain.1,chain.2,fun _ _ => rfl,⟨x,root_read s pos x⟩,fun i => ?_⟩
    exact sufficient (by unfold scale; positivity) (by positivity) (s i) (pos i) (ne i) x (ok i) _


/-- The entire canonical family, including unsatisfied Boolean words, has one
zero pattern in every block. This is independent of the clause polarity and mask. -/
theorem zero_profile (s : Clauses m n) (pos : Fin (m+1) → Bool) (x : Bits n)
    (i : Fin (m+1)) (j : Fin 107) : encode s pos x i j=0 ↔ j∈zeroCoords := by
  obtain ⟨margin,lt⟩ := bounds (s i) (pos i) x i
  have hp : 0<scale m n := by unfold scale; positivity
  simp only [encode,point,div_eq_zero_iff,show (3*(scale m n:ℚ))≠0 by positivity,or_false,Int.cast_eq_zero]
  apply data_zero_iff
  · exact_mod_cast margin
  · exact_mod_cast lt
  · positivity
  · positivity

end D5.S3.Geometry.AngularReadouts.KleinOctantClauseReduction
