/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantClauseFiber
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantClauseFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At a prescribed root, independent binary restrictions on the reader coordinates select exactly one rational array for a satisfied monotone clause, and no array for a failed clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantMaskChain
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseBits

namespace D5.S3.Geometry.AngularReadouts.KleinOctantClauseFiber
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantMaskReader KleinOctantMaskChain KleinOctantClauseBits
open KleinOctantFoldedInterval KleinOctantFoldedChain KleinOctantFoldedGraph TernarySupportTransfer
variable {n : ℕ}
def numeral (p : ℕ) (f : Block) (j : Fin 107) := (3*(p:ℚ))*(f j).1
def threshold (a : ℕ) (s : Mask n) (pos : Bool) := if pos then 0 else a*full s-1
def fixedWords (p a : ℕ) (s : Mask n) (pos : Bool) (f : Block) :=
  (∀ v : Vertex, v=8 ∨ v=7 ∨ v=10 → ∀ j, numeral p f (coord v j)=p) ∧
  numeral p f (coord 3 2)=(p:ℚ)-threshold a s pos ∧
  (∃ u : Bits n, allows s u ∧ numeral p f (coord 3 1)=(p:ℚ)+a*readWord u) ∧
  (∃ v : Bits n, allows (fun i => !s i) v ∧ numeral p f (slack 34)=(a:ℚ)*(2^n+readWord v)) ∧
  (if pos then numeral p f (coord 3 0)<p else (p:ℚ)≤numeral p f (coord 3 0))

def rootOffset (a : ℕ) (x : Bits n) := a*(2^n+readWord x)
def pickOffset (a : ℕ) (s : Mask n) (x : Bits n) := a*picked s x
private theorem scalePoint {p : ℕ} (hp : 0<p) (d y q : ℕ) (j : Fin 107) :
    (3*(p:ℚ))*point p d y q j=(data p d y q j:ℚ) := by unfold point; field_simp

private theorem comparison (a : ℕ) (ha : 0<a) (s : Mask n) (pos : Bool) (nonempty : 0<full s) (x : Bits n) :
    sat pos s x ↔ if pos then (threshold a s pos:ℚ)<pickOffset a s x else
      (pickOffset a s x:ℚ)≤threshold a s pos := by
  rw [compare]
  cases pos
  · simp only [Bool.false_eq_true,ite_false,threshold,pickOffset]
    have cap : 0<a*full s := Nat.mul_pos ha nonempty
    have iff : a*picked s x≤a*full s-1 ↔ picked s x<full s := by
      rw [show (a*picked s x≤a*full s-1) ↔ a*picked s x<a*full s by omega,
        Nat.mul_lt_mul_left ha]
    exact_mod_cast iff.symm
  · simp [threshold,pickOffset,ha]

private theorem word_eq {p : ℕ} (hp : 0<p) {f : Block} {d y q : ℕ} {j}
    (eq : numeral p f j=(data p d y q j:ℚ)) : (f j).1=point p d y q j := by
  apply mul_left_cancel₀ (show (3*(p:ℚ))≠0 by positivity)
  exact eq.trans (scalePoint hp _ _ _ _).symm

private theorem sum_vertex {f : Block} (hf : model f) (p : ℕ) (v : Vertex) :
    numeral p f (coord v 0)+numeral p f (coord v 1)+numeral p f (coord v 2)=3*p := by
  have eq := congrArg Prod.fst (hf.2.1 (vertexRow v))
  simp only [rows,vertexRow,Equiv.symm_apply_apply,Sum.elim_inl] at eq
  change (f (coord v 0)).1+(f (coord v 1)).1+(f (coord v 2)).1=1 at eq
  unfold numeral; linear_combination (3*(p:ℚ))*eq

/-- Edge 34 compares the free green coordinate with the modeled root. Its
fixed endpoint is shared by every block at the same paired root. -/
private theorem splitter {p d : ℕ} (hp : 0<p) (margin : 4*d<p) (hd : 0<d)
    {f : Block} (hf : model f) (hr : numeral p f (coord 4 0)=p+(d:ℚ)) :
    numeral p f (coord 3 1)+numeral p f (slack 34)=p+(d:ℚ) := by
  let g := block p d 0 0 (1-(f (coord 0 2)).2)
  have hg : model g := local_model (by simpa using margin) hd _
  have mr := congrArg Prod.fst (KleinOctantFoldedInterval.ports hf).1
  change (f (coord 4 0)).1=1-(f (coord 0 2)).1 at mr
  have root : read f 0 2=read g 0 2 := by
    apply Prod.ext
    · apply word_eq hp
      have e : data p d 0 0 (coord 0 2)=2*p-(d:ℤ) := readout _ _ _ _ 0
      simp only [Nat.cast_zero,e] ; push_cast; unfold numeral at hr ⊢; rw [mr] at hr; linarith only [hr]
    · change (f (coord 0 2)).2=signed _ (coord 0 2)
      rw [(signed_ports _).1]; ring
  have anchor := congrFun (KleinOctantFoldedAnchors.fixed_rows (forget hf) (forget hg) root 5 (by
    unfold KleinOctantFoldedAnchors.free; decide)) 1
  have edge (k : Block) (hk : model k) :
      numeral p k (coord 3 1)+numeral p k (coord 5 1)+numeral p k (slack 34)=3*p := by
    have e := congrArg Prod.fst (hk.2.1 (edgeRow 34))
    change (k (coord 3 1)).1+(k (coord 5 1)).1+(k (slack 34)).1=1 at e
    unfold numeral; linear_combination (3*(p:ℚ))*e
  have same : numeral p f (coord 5 1)=numeral p g (coord 5 1) := congrArg (fun t : ColorSameLayerWire.A => (3*(p:ℚ))*t.1) anchor
  have red : data p d 0 0 (coord 3 1)=p+0 := readout _ _ _ _ 4
  have slackEq : data p d 0 0 (slack 34)=(d:ℤ)-0 := readout _ _ _ _ 6
  have eg := edge g hg
  change 3*(p:ℚ)*point p d 0 0 (coord 3 1)+_+3*(p:ℚ)*point p d 0 0 (slack 34)=_ at eg
  simp only [scalePoint hp,Nat.cast_zero,red,slackEq] at eg
  push_cast at eg
  linarith only [edge f hf,same,eg]

theorem necessity {p a : ℕ} (ha : 0<a) (s : Mask n) (pos : Bool) (ne : 0<full s) (x : Bits n)
    (margin : 4*rootOffset a x+4*threshold a s pos<p) (lt : pickOffset a s x<rootOffset a x)
    {f : Block} (hf : model f) (hr : numeral p f (coord 4 0)=p+(rootOffset a x:ℚ)) (pins : fixedWords p a s pos f)
    :
    sat pos s x ∧ ∀ j, (f j).1=point p (rootOffset a x) (pickOffset a s x) (threshold a s pos) j := by
  obtain ⟨rest,blue,⟨u,us,green⟩,⟨v,vs,edge⟩,red⟩ := pins
  have hp : 0<p := by omega
  have splitEq := splitter hp (by omega : 4*rootOffset a x<p) (by omega : 0<rootOffset a x) hf hr
  rw [green,edge] at splitEq
  unfold rootOffset at splitEq
  push_cast at splitEq
  have sum : readWord u+readWord v=readWord x := by
    have e : (a:ℚ)*((readWord u:ℚ)+readWord v)=(a:ℚ)*readWord x := by linarith only [splitEq]
    exact_mod_cast mul_left_cancel₀ (by positivity : (a:ℚ)≠0) e
  obtain ⟨eu,_⟩ := unique_split s x u v us vs sum
  rw [eu] at green
  have vrow := sum_vertex hf p 3
  let D := rootOffset a x
  let Y := pickOffset a s x
  let Q := threshold a s pos
  change numeral p f (coord 3 1)=p+(a:ℚ)*picked s x at green
  have gy : numeral p f (coord 3 1)=p+(Y:ℚ) := by simpa [Y,pickOffset] using green
  have ry : numeral p f (coord 3 0)=p+(Q:ℚ)-Y := by change _=(p:ℚ)-Q at blue; linarith
  have root : (f (coord 0 2)).1=point p D Y Q (coord 0 2) := by
    apply word_eq hp
    have e : data p D Y Q (coord 0 2)=2*p-(D:ℤ) := readout _ _ _ _ 0
    rw [e]; push_cast
    have mr := congrArg Prod.fst (KleinOctantFoldedInterval.ports hf).1
    change (f (coord 4 0)).1=1-(f (coord 0 2)).1 at mr
    unfold numeral at hr ⊢; rw [mr] at hr; change _=p+(D:ℚ) at hr; linarith only [hr]
  refine ⟨(comparison a ha s pos ne x).2 ?_,determined margin lt hf root ?_⟩
  · cases pos <;> simp_all only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  · intro v free j
    apply word_eq hp
    unfold KleinOctantFoldedAnchors.free at free
    rcases free with rfl|other
    · fin_cases j
      · have e : data p D Y Q (coord 3 0)=p+(Q:ℤ)-Y := readout _ _ _ _ 3
        change numeral p f (coord 3 0)=(data p D Y Q (coord 3 0):ℚ)
        rw [e]; exact_mod_cast ry
      · have e : data p D Y Q (coord 3 1)=p+(Y:ℤ) := readout _ _ _ _ 4
        change numeral p f (coord 3 1)=(data p D Y Q (coord 3 1):ℚ)
        rw [e]; exact_mod_cast gy
      · have e : data p D Y Q (coord 3 2)=(p:ℤ)-Q := readout _ _ _ _ 5
        change numeral p f (coord 3 2)=(data p D Y Q (coord 3 2):ℚ)
        rw [e]; exact_mod_cast blue
    · rw [free_rest _ _ _ _ _ other]; exact_mod_cast rest _ other j

theorem sufficient {p a : ℕ} (hp : 0<p) (ha : 0<a) (s : Mask n) (pos : Bool)
    (ne : 0<full s) (x : Bits n) (ok : sat pos s x) (T : ℤ) :
    fixedWords p a s pos (block p (rootOffset a x) (pickOffset a s x) (threshold a s pos) T) := by
  let D := rootOffset a x
  let Y := pickOffset a s x
  let Q := threshold a s pos
  let f := block p D Y Q T
  have obs (j) : numeral p f j=(data p D Y Q j:ℚ) := scalePoint hp _ _ _ _
  have rd (i : Fin 7) := readout (p:ℤ) (D:ℤ) (Y:ℤ) (Q:ℤ) i
  change fixedWords p a s pos f
  refine ⟨fun v hv j => ?_,?_,⟨keep s x,?_,?_⟩,⟨keep (fun i => !s i) x,?_,?_⟩,?_⟩
  · rw [obs,free_rest _ _ _ _ _ hv]; push_cast; rfl
  · rw [obs]; have e : data p D Y Q (coord 3 2)=(p:ℤ)-Q := rd 5
    rw [e]; push_cast; rfl
  · intro i hi; simp [keep,hi]
  · rw [obs]; have e : data p D Y Q (coord 3 1)=(p:ℤ)+Y := rd 4
    rw [e]; simp [Y,pickOffset,picked]
  · intro i hi; simp [keep,hi]
  · rw [obs]; have e : data p D Y Q (slack 34)=(D:ℤ)-Y := rd 6
    rw [e]
    have h : (picked s x:ℚ)+picked (fun i => !s i) x=readWord x := by exact_mod_cast split s x
    simp [D,Y,rootOffset,pickOffset,picked]
    unfold picked at h
    linear_combination -(a:ℚ)*h
  · have e : data p D Y Q (coord 3 0)=(p:ℤ)+Q-Y := rd 3
    have comp := (comparison a ha s pos ne x).1 ok
    rw [obs,e]; push_cast
    change (if pos then (Q:ℚ)<Y else (Y:ℚ)≤Q) at comp
    cases pos <;> simp_all only [Bool.false_eq_true,ite_false,ite_true] <;> linarith


end D5.S3.Geometry.AngularReadouts.KleinOctantClauseFiber
