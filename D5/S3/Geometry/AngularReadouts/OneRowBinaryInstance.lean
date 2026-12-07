/- GID: D5/S3/Geometry/AngularReadouts/OneRowBinaryInstance
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OneRowBinaryInstance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The one-row data matrix, marked row and column mask admit fixed-width binary fields whose decoded partition preserves a scaled signed permanent comparison. -/
import D5.S3.Geometry.AngularReadouts.OneRowEncodingBounds
import Mathlib.Data.Rat.Lemmas

namespace D5.S3.Geometry.AngularReadouts.OneRowBinaryInstance
open PermanentSuffixChain PermanentRootAssembly SignedPermanentOneRow OneRowEncodingBounds
set_option autoImplicit false

/-- Reduction to lowest terms preserves the bounds even for unreduced input. -/
theorem reduced_bounds {b : ℕ} {x : ℚ} (h : Fits b x) (hx : 0 ≤ x) :
    x.num.natAbs < 2^b ∧ x.den < 2^b := by
  obtain ⟨p,q,hq,hp,hq',e⟩ := h
  rw [abs_of_nonneg hx] at e
  have he : x = Rat.divInt (p : ℤ) (q : ℤ) := by simpa [Rat.divInt_eq_div] using e
  have nz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have den : x.den ∣ q := Int.natCast_dvd_natCast.mp (he ▸ Rat.den_dvd p q)
  refine ⟨?_,(Nat.le_of_dvd hq den).trans_lt hq'⟩
  by_cases pos : 0 < p
  · have num : x.num.natAbs ∣ p := by
      have hn : x.num ∣ (p : ℤ) := by rw [he]; exact Rat.num_dvd _ nz
      exact Int.natAbs_dvd_natAbs.mpr hn
    exact (Nat.le_of_dvd pos num).trans_lt hp
  · have pz : p = 0 := by omega
    simp [pz] at e
    simp [e]

structure Payload (m w : ℕ) where
  numerator : Fin m → Fin m → BitVec w
  denominator : Fin m → Fin m → BitVec w
  marked : BitVec m.size
  mask : Fin m → Bool
  row_lt : marked.toNat < m
  denom_pos : ∀ i j, 0 < (denominator i j).toNat

def Payload.matrix {m w : ℕ} (P : Payload m w) : Sq m :=
  Matrix.of fun i j => ((P.numerator i j).toNat : ℚ)/(P.denominator i j).toNat

def Payload.row {m w : ℕ} (P : Payload m w) : Fin m := ⟨_,P.row_lt⟩
def Payload.columns {m w : ℕ} (P : Payload m w) := Finset.univ.filter fun j => P.mask j

def encode {m w : ℕ} (B : Sq m) (r : Fin m) (S : Finset (Fin m))
    (hb : ∀ i j, Fits w (B i j)) (hn : ∀ i j, 0 ≤ B i j) : Payload m w where
  numerator i j := BitVec.ofNatLT _ (reduced_bounds (hb i j) (hn i j)).1
  denominator i j := BitVec.ofNatLT _ (reduced_bounds (hb i j) (hn i j)).2
  marked := BitVec.ofNatLT r.val (r.isLt.trans (Nat.lt_size_self _))
  mask j := decide (j ∈ S)
  row_lt := r.isLt
  denom_pos i j := (B i j).den_pos

theorem decode {m w : ℕ} (B : Sq m) (r : Fin m) (S : Finset (Fin m)) (hb hn) :
    let P := @encode m w B r S hb hn
    P.matrix = B ∧ P.row = r ∧ P.columns = S := by
  dsimp only
  refine ⟨?_,rfl,?_⟩
  · ext i j
    change (((B i j).num.natAbs : ℕ) : ℚ) / (B i j).den = B i j
    rw [Nat.cast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr (hn i j)),Rat.num_div_den]
  · ext j
    simp [Payload.columns,encode]

private def word {w : ℕ} (x : BitVec w) : List Bool :=
  List.ofFn (fun i : Fin w => x.getLsbD i.val)

/-- For known dimensions, pack the row index, mask, then row-major pairs of
unsigned words (least-significant bit first). -/
def Payload.bits {m w : ℕ} (P : Payload m w) : List Bool :=
  word P.marked ++ List.ofFn P.mask ++
    (List.ofFn (fun i => (List.ofFn (fun j =>
       word (P.numerator i j) ++ word (P.denominator i j))).flatten)).flatten

private theorem flatLength {m : ℕ} {α : Type} (f : Fin m → List α) (k : ℕ)
    (h : ∀ i, (f i).length = k) : (List.ofFn f).flatten.length = m*k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ih _ (fun i => h i.succ),Nat.succ_mul,Nat.add_comm]

theorem bits_length {m w : ℕ} (P : Payload m w) :
    P.bits.length = m.size + m + 2*w*m*m := by
  unfold Payload.bits
  simp only [List.length_append,word,List.length_ofFn]
  rw [flatLength _ (m*(w+w)) (fun i => flatLength _ (w+w) (fun j => by simp))]
  ring

private abbrev Reader (α : Type) := List Bool → Option (α × List Bool)

private def readBit : Reader Bool
  | [] => none
  | x::xs => some (x,xs)

private def readMany {α : Type} (read : Reader α) : (m : ℕ) → Reader (Fin m → α)
  | 0, xs => some (Fin.elim0,xs)
  | n+1, xs => do
    let (x,ys) ← read xs
    let (tail,zs) ← readMany read n ys
    return (Fin.cases x tail,zs)

private theorem read_many {α : Type} (read : Reader α) (emit : α → List Bool)
    (inv : ∀ x xs, read (emit x ++ xs) = some (x,xs)) {m : ℕ} (f : Fin m → α) (xs : List Bool) :
    readMany read m ((List.ofFn (fun i => emit (f i))).flatten ++ xs) = some (f,xs) := by
  induction m generalizing xs with
  | zero =>
    simp only [List.ofFn_zero,List.flatten_nil,List.nil_append,readMany]
    congr 2
    exact Subsingleton.elim _ _
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc,readMany,inv]
    simp only [Bind.bind,Option.bind]
    rw [ih (fun i => f i.succ) xs]
    simp only [pure,Option.some.injEq,Prod.mk.injEq,and_true]

    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem read_bools {m : ℕ} (f : Fin m → Bool) (xs : List Bool) :
    readMany readBit m (List.ofFn f ++ xs) = some (f,xs) := by
  have he : (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.ofFn_succ,ih]
  simpa only [he] using read_many readBit (fun x => [x]) (fun _ _ => rfl) f xs

private def readWord (w : ℕ) : Reader (BitVec w) := fun xs => do
  let (f,tail) ← readMany readBit w xs
  return ((BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn),tail)

private theorem read_word {w : ℕ} (x : BitVec w) (xs : List Bool) :
    readWord w (word x ++ xs) = some (x,xs) := by
  rw [readWord,word,read_bools]
  simp only [Bind.bind,pure,Option.bind,Option.some.injEq,Prod.mk.injEq,and_true]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [hi]

private def readPair (w : ℕ) : Reader (BitVec w × BitVec w) := fun xs => do
  let (a,ys) ← readWord w xs
  let (d,zs) ← readWord w ys
  return ((a,d),zs)

private def pairBits {w : ℕ} (p : BitVec w × BitVec w) := word p.1 ++ word p.2

private theorem read_pair {w : ℕ} (p : BitVec w × BitVec w) (xs : List Bool) :
    readPair w (pairBits p ++ xs) = some (p,xs) := by
  simp [pairBits,List.append_assoc,readPair,read_word]

/-- Decode a complete payload for known m,w, checking the marked row, all
denominators and end-of-input. -/
def parse (m w : ℕ) (xs : List Bool) : Option (Payload m w) := do
  let (r,tail) ← readWord m.size xs
  let (mask,tail) ← readMany readBit m tail
  let (a,tail) ← readMany (readMany (readPair w) m) m tail
  if tail ≠ [] then return ← none
  if hr : r.toNat < m then
    if hd : ∀ i j, 0 < (a i j).2.toNat then
      return ⟨fun i j => (a i j).1,fun i j => (a i j).2,r,mask,hr,hd⟩
  none

theorem parse_bits {m w : ℕ} (P : Payload m w) : parse m w P.bits = some P := by
  let rows (i j : Fin m) := (P.numerator i j,P.denominator i j)
  let emitRow (f : Fin m → BitVec w × BitVec w) := (List.ofFn (fun j => pairBits (f j))).flatten
  have rowRead (f : Fin m → BitVec w × BitVec w) (xs : List Bool) :
      readMany (readPair w) m (emitRow f ++ xs) = some (f,xs) :=
    read_many _ _ read_pair _ _
  have allRead := read_many (readMany (readPair w) m) emitRow rowRead rows []
  rw [List.append_nil] at allRead
  change (do
    let (r,ys) ← readWord m.size (word P.marked ++ List.ofFn P.mask ++ (List.ofFn (fun i => emitRow (rows i))).flatten)
    _) = _
  simp only [List.append_assoc,read_word,Bind.bind,Option.bind,read_bools,allRead,pure]
  simp [rows,P.row_lt,P.denom_pos]

/-- A header is the unary magnitude length, followed by a zero delimiter
and the unsigned magnitude bits. Zero has just its delimiter. -/
private def header (n : ℕ) :=
  List.replicate n.size true ++ [false] ++ word (BitVec.ofNatLT n (Nat.lt_size_self _))

private def readWidth : Reader ℕ
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => do
    let (w,tail) ← readWidth xs
    return (w+1,tail)

private theorem read_width (w : ℕ) (xs : List Bool) :
    readWidth (List.replicate w true ++ false :: xs) = some (w,xs) := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ,readWidth,ih]

private def readNat : Reader ℕ := fun xs => do
  let (w,ys) ← readWidth xs
  let (x,zs) ← readWord w ys
  if x.toNat.size = w then return (x.toNat,zs) else none

private theorem read_header (n : ℕ) (xs : List Bool) :
    readNat (header n ++ xs) = some (n,xs) := by
  simp [header,List.append_assoc,readNat,read_width,read_word]

def Payload.file {m w : ℕ} (P : Payload m w) := header m ++ header w ++ P.bits

def readFile (xs : List Bool) : Option ((m : ℕ) × (w : ℕ) × Payload m w) := do
  let (m,ys) ← readNat xs
  let (w,tail) ← readNat ys
  if tail.length ≠ m.size+m+2*w*m*m then return ← none
  let p ← parse m w tail
  return ⟨m,w,p⟩

theorem file_roundtrip {m w : ℕ} (P : Payload m w) :
    readFile P.file = some ⟨m,w,P⟩ := by
  simp [Payload.file,List.append_assoc,readFile,read_header,bits_length,parse_bits]

theorem file_length {m w : ℕ} (P : Payload m w) :
    P.file.length = 2*w*m*m + m + 3*m.size + 2*w.size + 2 := by
  simp [Payload.file,header,word,bits_length]
  omega

/-- The decoded output, including both markers, has exactly the intended value
after parsing its self-delimiting binary file, with the exact file length. -/
theorem encoded_comparison {n k b : ℕ} (A : Sq n) (B : Sq k) (u v : ℚ)
    (hA : ∀ i j, Fits b (A i j)) (hB : ∀ i j, Fits b (B i j)) (hu : Fits b u) (hv : Fits b v) :
    ∃ (m : ℕ) (P : Payload m (b+max n k+2)) (K : ℚ),
      2*m ≤ 2+(n+1)*(n*(n+1)+4)+(k+1)*(k*(k+1)+4) ∧
      P.file.length = 2*(b+max n k+2)*m*m + m + 3*m.size + 2*(b+max n k+2).size + 2 ∧
      readFile P.file = some ⟨m,_,P⟩ ∧ 0 < K ∧
      GridPortPartition.partition (fun c : GridIncidence.Cell m =>
        SignedRowPartition.matrix P.matrix P.row P.columns 1 c.1 c.2) = K*(u*A.permanent-v*B.permanent) := by
  let ts := pieces A u ++ pieces B (-v)
  have hb := comparison_width A B u v hA hB hu hv
  let P := encode (magnitude ts) (markedRow ts) (negativeColumns ts) hb (fun i j => abs_nonneg _)
  obtain ⟨dm,dr,dc⟩ := decode (magnitude ts) (markedRow ts) (negativeColumns ts) hb (fun i j => abs_nonneg _)
  obtain ⟨hx,cx⟩ := pieces_spec A u
  obtain ⟨hy,cy⟩ := pieces_spec B (-v)
  refine ⟨_,P,(root ts).exposed,?_,file_length _,file_roundtrip _,root_positive ts,?_⟩
  · rw [root_dimension,Nat.mul_add]
    simp only [ts,List.map_append,List.sum_append]
    rw [Nat.mul_add]
    omega
  · change GridPortPartition.partition (fun c : GridIncidence.Cell _ =>
      SignedRowPartition.matrix (encode _ _ _ hb _).matrix (encode _ _ _ hb _).row
        (encode _ _ _ hb _).columns 1 c.1 c.2) = _
    rw [dm,dr,dc,recover,angular_total]
    congr 1
    simpa [ts,total,sub_eq_add_neg] using congrArg₂ (· + ·) hx hy

end D5.S3.Geometry.AngularReadouts.OneRowBinaryInstance
