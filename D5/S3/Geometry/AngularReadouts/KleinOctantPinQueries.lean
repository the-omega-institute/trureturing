/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPinQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPinQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded input queries detect a nonzero pinned cell and a nonzero tip throughout the exact physical certificate, for any number of rows or precision. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCertificateReadback
import D5.S3.Geometry.AngularReadouts.BinaryDecisionConjunction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPinQueries
set_option autoImplicit false

open Complexity StackTableauEmitter NumExpr
open KleinOctantFrameProbe KleinOctantCertificateReadback KleinOctantPermissionReader
open KleinOctantBinaryFrame KleinOctantBinaryGrid KleinOctantSynchronousRows KleinOctantResidueReadback
open KleinOctantFoldedInterval KleinOctantThirdsLink KleinOctantHeaderTags

abbrev Witness (a : File) := KleinOctantSynchronousWeights.Word a.first a.second
def packet (a : File) (w : Witness a) := pairWords (pack a) (certificate w)

def coordinate {n : ℕ} (i : NumExpr n) (j : ℕ) := add (mul (const 107) i) (const j)
def extraCell {n : ℕ} (m : NumExpr n) (tip : Bool) :=
  add (mul (add m (const 1)) (const 107)) (const (if tip then 1 else 0))

/-- Read a selected binary digit from the certificate in the original paired input. -/
def cellBit {n : ℕ} (m b rank h : NumExpr n) (whenOne : ClauseProgram n) :=
  let start := add (mul (const 2) (fileSize m b)) (const 1)
  bit (track (add start (add h (mul b rank))) 0) whenOne

theorem cell_hit {n : ℕ} (m b rank h : NumExpr n) (p : ClauseProgram n) (env : Env n)
    (a : File) (w : Witness a) (c : Cell a.first) (digit : Fin a.second)
    (hm : m.eval env=a.first) (hb : b.eval env=a.second)
    (hc : rank.eval env=(cellIndex c).val) (hh : h.eval env=digit.val) :
    (cellBit m b rank h p).emit (tags 3 (packet a w)) env≠[] ↔
      w digit c≠0 ∧ p.emit (tags 3 (packet a w)) env≠[] := by
  rw [cellBit,hit_bit]
  apply and_congr_left'
  simp only [track,fileSize,NumExpr.eval,hm,hb,hc,hh,Nat.add_zero,data_at]
  change (packet a w)[2*fileLength a.first a.second+1+(index (c,digit)).val]?=some true ↔ _
  rw [packet,packet_bit,Option.some.injEq]
  generalize w digit c=v
  fin_cases v <;> decide

def someExtra (tip : Bool) : ClauseProgram 3 :=
  .forDown (var 0) (cellBit (var 2) (var 1) (extraCell (var 2) tip) (var 0) (.clause []))

private def edgeBit (e : Edge) : ClauseProgram 5 :=
  cellBit (var 3) (var 2) (coordinate (var 1) (slack e).val) (var 0) (.clause [])

def each {α : Type} {n : ℕ} (xs : List α) (f : α → ClauseProgram n) : ClauseProgram n :=
  xs.foldr (fun a p => .seq (f a) p) .skip

private theorem nonempty_append {α : Type} (a b : List α) : a++b≠[] ↔ a≠[] ∨ b≠[] := by
  cases a <;> simp

theorem hit_each {α : Type} {n : ℕ} (xs : List α) (f : α → ClauseProgram n) (input : Word) (env : Env n) :
    (each xs f).emit input env≠[] ↔ ∃ a∈xs, (f a).emit input env≠[] := by
  induction xs with
  | nil => simp [each]
  | cons a xs ih =>
    change ((f a).emit input env++(each xs f).emit input env)≠[] ↔ _
    rw [nonempty_append,ih]
    simp

def pinnedHit : ClauseProgram 3 := .seq (someExtra false)
  (.forDown (add (var 1) (const 1)) (.forDown (var 1) (each ((List.finRange 71).filter (fun e => decide (e∈marks))) edgeBit)))

def hits (p : ClauseProgram 3) (a : File) (w : Witness a) :=
  p.emit (tags 3 (packet a w)) (envFor (packet a w) a.first a.second)≠[]

theorem extra_exact (tip : Bool) (a : File) (w : Witness a) :
    hits (someExtra tip) a w ↔ ¬zeroAt w (.inr tip) := by
  rw [hits,someExtra,hit_loop]
  let input := tags 3 (packet a w)
  let env := envFor (packet a w) a.first a.second
  have one (h : Fin a.second) := cell_hit (var 2) (var 1) (extraCell (var 2) tip) (var 0)
    (.clause []) (extend h.val env) a w (.inr tip) h rfl rfl (by cases tip <;> rfl) rfl
  simp only [ClauseProgram.emit_clause,List.map_nil,ne_eq,List.cons_ne_self] at one
  constructor
  · rintro ⟨h,hb,ok⟩ z
    exact ((one ⟨h,hb⟩).1 ok).1 (z _)
  · intro nz
    obtain ⟨h,bad⟩ := not_forall.mp nz
    exact ⟨h.val,h.isLt,(one h).2 ⟨bad,by decide⟩⟩

theorem pinned_exact (a : File) (w : Witness a) : hits pinnedHit a w ↔ ¬pinned w := by
  let env := envFor (packet a w) a.first a.second
  have one (i : Fin (a.first+1)) (h : Fin a.second) (e : Edge) :
      (edgeBit e).emit (tags 3 (packet a w)) (extend h.val (extend i.val env))≠[] ↔
        w h (physical i (slack e))≠0 := by
    rw [edgeBit,cell_hit _ _ _ _ _ _ a w (physical i (slack e)) h rfl rfl (by
      change 107*i.val+(slack e).val=(slack e).val+107*i.val
      omega) rfl]
    simp
  have aux := extra_exact false a w
  change (someExtra false).emit _ _≠[] ↔ ¬zeroAt w zeroCell at aux
  simp only [hits,pinnedHit,ClauseProgram.emit_seq,nonempty_append,aux,hit_loop,hit_each,
    List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro (z|⟨i,hi,h,hh,e,he,bad⟩) pin
    · exact z (pin _ (Or.inl rfl))
    · exact ((one ⟨i,hi⟩ ⟨h,hh⟩ e).1 bad) (pin _ (Or.inr ⟨_,_,he,rfl⟩) _)
  · intro n
    by_cases z : zeroAt w zeroCell
    · right
      by_contra no
      apply n
      intro c mark h
      rcases mark with rfl|⟨i,e,he,rfl⟩
      · exact z h
      · by_contra v
        exact no ⟨i.val,i.isLt,h.val,h.isLt,e,he,(one i h e).2 v⟩
    · exact Or.inl z

def inspect (f : (a : File) → Witness a → Bool) (xs : Word) := (StackPair.decodePair xs).any fun (file,cert) =>
  (parse KleinOctantUniformVerifier.denseInputBits file).any fun a =>
    (vector (KleinOctantUniformVerifier.witnessBits a.first a.second) cert).any fun v => f a (decode v)

theorem inspect_packet (f : (a : File) → Witness a → Bool) (a : File) (w : Witness a) :
    inspect f (packet a w)=f a w := by
  let bits := certificate w
  let v : Bits (KleinOctantUniformVerifier.witnessBits a.first a.second) :=
    fun i => bits[i.val]'(by rw [certificate_length w]; exact i.isLt)
  have same : List.ofFn v=bits := by apply List.ext_getElem <;> simp [v,bits,certificate_length]
  have hv := (vector_eq bits v).2 same.symm
  obtain ⟨_,_,unique⟩ := (unique_word (m:=a.first) (b:=a.second) bits).1 (certificate_length w)
  have eq : decode v=w := (unique _ ((encode_decode v).trans same)).trans (unique _ rfl).symm
  simp only [inspect,packet,StackPair.decodePair_pairWords,Option.any_some,parse_pack]
  change (vector _ bits).any _=_
  rw [hv,Option.any_some,eq]

theorem inspect_iff (f : (a : File) → Witness a → Bool) (xs : Word) :
    inspect f xs=true ↔ ∃ a w, xs=packet a w ∧ f a w=true := by
  constructor
  · intro pass
    obtain ⟨⟨file,cert⟩,pair,body⟩ := (Option.any_eq_true _ _).1 pass
    obtain ⟨a,ha,p⟩ := (Option.any_eq_true _ _).1 body
    obtain ⟨v,hv,ok⟩ := (Option.any_eq_true _ _).1 p
    refine ⟨a,decode v,?_,ok⟩
    rw [(StackPair.decodePair_eq_some_iff ..).1 pair,canonical ha,(vector_eq _ v).1 hv,packet,encode_decode]
  · rintro ⟨a,w,rfl,ok⟩
    rwa [inspect_packet]

/-- Transfer a query's single-tape time bound to its direct file-and-certificate implementation. -/
theorem inspect_in_p (p : ClauseProgram 3) (f : (a : File) → Witness a → Bool)
    (exactQuery : ∀ a w, hits p a w ↔ f a w=true) : InP (fun xs => inspect f xs=true) := by
  have eq : (fun xs => inspect f xs=true) =
      (fun xs => ∃ m b, shaped xs m b ∧ p.emit (tags 3 xs) (envFor xs m b)≠[]) := by
    funext xs
    apply propext
    rw [inspect_iff]
    constructor
    · rintro ⟨a,w,rfl,ok⟩
      exact ⟨a.first,a.second,(shaped_iff _ _ _).2 ⟨a.data,certificate w,rfl,certificate_length w⟩,
        (exactQuery a w).2 ok⟩
    · rintro ⟨m,b,shape,yes⟩
      obtain ⟨v,cert,rfl,len⟩ := (shaped_iff _ _ _).1 shape
      obtain ⟨w,rfl,_⟩ := (unique_word (m:=m) (b:=b) cert).1 len
      exact ⟨⟨m,b,v⟩,w,rfl,(exactQuery _ _).1 yes⟩
  rw [eq]
  exact query_in_p p


end D5.S3.Geometry.AngularReadouts.KleinOctantPinQueries
