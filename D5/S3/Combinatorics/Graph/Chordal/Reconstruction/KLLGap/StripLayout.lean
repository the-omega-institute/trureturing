/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/StripLayout
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rooted triangulation partitions into two-label strips with a chord count controlled by label changes. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Polygon
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.TriangleStrip

namespace KLLChordalGap

noncomputable section

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

structure StripPiece (G : SimpleGraph V) where
  first : G.Dart
  left : List G.Dart
  right : List G.Dart
  last : Option G.Dart
  strip : TriangleStrip G first.fst first.snd left right last

def StripPiece.boundary (S : StripPiece G) : List G.Dart := S.left ++ S.right

def StripPiece.chords (S : StripPiece G) : ℕ := 1 + S.last.isSome.toNat

private def StripPiece.ear {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    StripPiece G :=
  ⟨⟨(a,c), hac⟩, [⟨(a,b), hab⟩], [⟨(b,c), hbc⟩], none, .ear hab hbc hac⟩

private inductive StripContext (G : SimpleGraph V) : V → V → V → V → List G.Dart → List G.Dart → Type _
  | nil (a b : V) : StripContext G a b a b [] []
  | left {a b c x y : V} (hab : G.Adj a b) (hac : G.Adj a c) {l r} :
      StripContext G b c x y l r → StripContext G a c x y (⟨(a,b),hab⟩ :: l) r
  | right {a b c x y : V} (hbc : G.Adj b c) (hac : G.Adj a c) {l r} :
      StripContext G a b x y l r → StripContext G a c x y l (r ++ [⟨(b,c),hbc⟩])

private def StripContext.appendLeft {a b x y z : V} {l r : List G.Dart}
    (C : StripContext G a b x z l r) (hxy : G.Adj x y) (hxz : G.Adj x z) :
    StripContext G a b y z (l ++ [⟨(x,y),hxy⟩]) r := by
  induction C with
  | nil a b => exact .left hxy hxz (.nil y b)
  | left hab hac C ih => exact .left hab hac (ih hxy hxz)
  | right hbc hac C ih => exact .right hbc hac (ih hxy hxz)

private def StripContext.appendRight {a b x y z : V} {l r : List G.Dart}
    (C : StripContext G a b x z l r) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    StripContext G a b x y l (⟨(y,z),hyz⟩ :: r) := by
  induction C with
  | nil a b => exact .right hyz hxz (.nil a y)
  | left hab hac C ih => exact .left hab hac (ih hyz hxz)
  | right hbc hac C ih => exact .right hbc hac (ih hyz hxz)

private def StripContext.finish {a b x y : V} {l r ll rr : List G.Dart} {e : Option G.Dart}
    (C : StripContext G a b x y l r) (S : TriangleStrip G x y ll rr e) :
    TriangleStrip G a b (l ++ ll) (rr ++ r) e := by
  induction C with
  | nil a b => simpa using S
  | left hab hac C ih => exact .left hab hac (ih S)
  | right hbc hac C ih => simpa only [List.append_assoc] using TriangleStrip.right hbc hac (ih S)

private theorem StripContext.startAdj {a b x y : V} {l r ll rr : List G.Dart} {e : Option G.Dart}
    (C : StripContext G a b x y l r) (S : TriangleStrip G x y ll rr e) : G.Adj a b := by
  cases C with
  | nil => cases S <;> assumption
  | left _ h _ => exact h
  | right _ h _ => exact h

private def StripContext.piece {a b x y : V} {l r ll rr : List G.Dart} {e : Option G.Dart}
    (C : StripContext G a b x y l r) (S : TriangleStrip G x y ll rr e) : StripPiece G :=
  ⟨⟨(a,b), C.startAdj S⟩, l ++ ll, rr ++ r, e, C.finish S⟩


def PolygonTree.isLeaf {a b : V} {l : List G.Dart} : PolygonTree G a b l → Bool
  | .leaf _ => true
  | .branch _ _ _ => false

def PolygonTree.forks {a b : V} {l : List G.Dart} : PolygonTree G a b l → ℕ
  | .leaf _ => 0
  | .branch _ L R => (if L.isLeaf || R.isLeaf then 0 else 1) + L.forks + R.forks

def PairJump {P : Type*} [DecidableEq P] (a b : P) : ℕ := if a = b then 0 else 1

def jumps {P : Type*} [DecidableEq P] : List P → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: r => PairJump a b + jumps (b :: r)

private theorem jumps_cons {P : Type*} [DecidableEq P] (a : P) (r : List P) :
    jumps (a :: r) = jumps r + (r.head?.map (PairJump a)).getD 0 := by
  cases r with
  | nil => simp [jumps]
  | cons b tail => simp [jumps, Nat.add_comm]

/-- Appending label lists adds at most one new adjacent pair. -/
theorem jumps_append {P : Type*} [DecidableEq P] (l r : List P) :
    jumps (l ++ r) = jumps l + jumps r +
      ((l.getLast?.bind fun a => r.head?.map (PairJump a))).getD 0 := by
  induction l with
  | nil => simp [jumps]
  | cons a l ih =>
    cases l with
    | nil => simp [jumps_cons, jumps]
    | cons b l =>
      have hi : jumps (b :: (l ++ r)) = jumps (b :: l) + jumps r +
          (((b :: l).getLast?.bind fun a => r.head?.map (PairJump a))).getD 0 := ih
      simp only [List.cons_append, jumps, List.getLast?_cons_cons, hi]
      omega

private theorem jumps_cut {P : Type*} [DecidableEq P] (l r m : List P) :
    jumps (l ++ m ++ r) ≥ jumps m := by
  rw [jumps_append, jumps_append]
  omega

private theorem jumps_cut_three {P : Type*} [DecidableEq P] (l r u v : List P) :
    jumps (l ++ (u ++ v) ++ r) ≥ jumps u + jumps v := by
  exact (jumps_cut l r (u ++ v)).trans' (by rw [jumps_append]; omega)


def uniformList {L : Type*} (p : List L) : Prop := ∀ a ∈ p, ∀ b ∈ p, a = b

private theorem uniform_append_single {L : Type*} [DecidableEq L] {l : List L} (a : L)
    (h : uniformList l) (hjump : (l.getLast?.map (fun x => PairJump x a)).getD 0 = 0) :
    uniformList (l ++ [a]) := by
  intro x hx y hy
  have hlb : ∀ x ∈ l, x = a := by
    intro x hx
    have hne : l ≠ [] := by rintro rfl; simp at hx
    let b := l.getLast hne
    have hb : l.getLast? = some b := List.getLast?_eq_some_getLast hne
    rw [hb] at hjump
    have hba : b = a := by simpa [PairJump] using hjump
    exact (h x hx b (List.getLast_mem _)).trans hba
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hy with hy | hy
    · exact h x hx y hy
    · exact (hlb x hx).trans (List.mem_singleton.mp hy).symm
  · have hx := List.mem_singleton.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · exact hx.trans (hlb y hy).symm
    · exact hx.trans (List.mem_singleton.mp hy).symm

private theorem uniform_cons_label {L : Type*} [DecidableEq L] {l : List L} (a : L)
    (h : uniformList l) (hjump : (l.head?.map (PairJump a)).getD 0 = 0) :
    uniformList (a :: l) := by
  intro x hx y hy
  have hlb : ∀ x ∈ l, a = x := by
    intro x hx
    cases l with
    | nil => simp at hx
    | cons b rest =>
      have hab : a = b := by simpa [PairJump] using hjump
      exact hab.trans (h b (by simp) x hx)
  rcases List.mem_cons.mp hx with hx | hx
  · rcases List.mem_cons.mp hy with hy | hy
    · exact hx.trans hy.symm
    · exact hx.trans (hlb y hy)
  · rcases List.mem_cons.mp hy with hy | hy
    · exact (hlb x hx).symm.trans hy.symm
    · exact h x hx y hy

private def frontJump {L : Type*} [DecidableEq L] (a : L) (p : List L) : ℕ :=
  (p.head?.map (PairJump a)).getD 0

private def backJump {L : Type*} [DecidableEq L] (p : List L) (a : L) : ℕ :=
  (p.getLast?.map (fun b => PairJump b a)).getD 0

private theorem jumps_split_left {P : Type*} [DecidableEq P] (l : List P) (a : P)
    (p r : List P) : jumps (l ++ [a] ++ p ++ r) =
      jumps (a :: (p ++ r)) + jumps l + backJump l a := by
  have h : l ++ [a] ++ p ++ r = l ++ (a :: (p ++ r)) := by simp [List.append_assoc]
  rw [h, jumps_append]
  simp only [backJump, List.head?_cons, Option.map_some]
  cases l.getLast? <;> simp <;> omega

private theorem jumps_split_right {P : Type*} [DecidableEq P] (l p : List P) (a : P)
    (r : List P) : jumps (l ++ p ++ [a] ++ r) =
      jumps (l ++ p ++ [a]) + jumps r + frontJump a r := by
  rw [jumps_append]
  simp [frontJump]

def StripPiece.colored {P : Type*} (label : G.Dart → P) (S : StripPiece G) : Prop :=
  uniformList (S.left.map label) ∧ uniformList (S.right.map label)

private theorem piece_close_colored {P : Type*} (label : G.Dart → P)
    {a b x y : V} {l r : List G.Dart} (C : StripContext G a b x y l r)
    (h : G.Adj x y) (hl : uniformList (l.map label)) (hr : uniformList (r.map label)) :
    (C.piece (.seam h)).colored label := by
  simpa [StripPiece.colored, StripContext.piece] using And.intro hl hr

private theorem piece_ear_colored {P : Type*} (label : G.Dart → P)
    {a b x y z : V} {l r : List G.Dart} (C : StripContext G a b x z l r)
    (hab : G.Adj x y) (hbc : G.Adj y z) (hac : G.Adj x z)
    (hl : uniformList ((l ++ [(⟨(x,y),hab⟩ : G.Dart)]).map label))
    (hr : uniformList (((⟨(y,z),hbc⟩ : G.Dart) :: r).map label)) :
    (C.piece (.ear hab hbc hac)).colored label := by
  simpa [StripPiece.colored, StripContext.piece] using And.intro hl hr



private theorem jump_pos_of_ne_zero {n : ℕ} (h : n ≠ 0) : 1 ≤ n :=
  Nat.one_le_iff_ne_zero.mpr h

def PolygonTree.earChanges {P : Type*} [DecidableEq P] (label : G.Dart → P)
    {a b : V} {l : List G.Dart} (T : PolygonTree G a b l) : ℕ :=
  match T with
  | .leaf _ => 0
  | .branch _ L R =>
    match L, R with
    | .leaf h, .leaf k => PairJump (label ⟨(_, _), h⟩) (label ⟨(_, _), k⟩)
    | .leaf _, .branch h R₁ R₂ => (PolygonTree.branch h R₁ R₂).earChanges label
    | .branch h L₁ L₂, .leaf _ => (PolygonTree.branch h L₁ L₂).earChanges label
    | .branch h L₁ L₂, .branch k R₁ R₂ =>
      (PolygonTree.branch h L₁ L₂).earChanges label + (PolygonTree.branch k R₁ R₂).earChanges label
termination_by structural T

private theorem jumps_ear_split {P : Type*} [DecidableEq P] (l r : List P) (a b : P) :
    jumps (l ++ [a,b] ++ r) = jumps l + jumps r + PairJump a b +
      backJump l a + frontJump b r := by
  have h₁ := jumps_split_left l a [b] r
  have h₂ := jumps_cons a (b :: r)
  have h₃ := jumps_cons b r
  simp [frontJump, List.append_assoc] at h₁ h₂ h₃ ⊢
  omega

private theorem scan_colored {P : Type*} [DecidableEq P] (label : G.Dart → P)
    {a b x y : V} {l r p : List G.Dart}
    (T : PolygonTree G x y p) (C : StripContext G a b x y l r)
    (hl : uniformList (l.map label)) (hr : uniformList (r.map label)) :
    ∃ pieces : List (StripPiece G),
      (pieces.flatMap StripPiece.boundary).Perm
        (l ++ (if T.isLeaf then [] else p) ++ r) ∧
      (∀ S ∈ pieces, S.colored label) ∧
      (pieces.map StripPiece.chords).sum + 2 * T.earChanges label ≤
        3 * T.forks + 1 + T.isLeaf.toNat + 2 * jumps ((l ++ p ++ r).map label) := by
  induction T generalizing a b l r with
  | leaf h =>
    refine ⟨[C.piece (.seam h)], ?_, ?_, ?_⟩
    · simp [StripContext.piece, StripPiece.boundary, PolygonTree.isLeaf]
    · simpa using piece_close_colored label C h hl hr
    · simp [StripContext.piece, StripPiece.chords, PolygonTree.forks, PolygonTree.isLeaf, PolygonTree.earChanges]
  | branch h L R ihL ihR =>
    cases L with
    | leaf hL =>
      cases R with
      | leaf hR =>
        let eL : G.Dart := ⟨(_, _), hL⟩
        let eR : G.Dart := ⟨(_, _), hR⟩
        by_cases hboth : backJump (l.map label) (label eL) = 0 ∧
            frontJump (label eR) (r.map label) = 0
        · have hL' := uniform_append_single (label eL) hl hboth.1
          have hR' := uniform_cons_label (label eR) hr hboth.2
          refine ⟨[C.piece (.ear hL hR h)], ?_, ?_, ?_⟩
          · simp [StripContext.piece, StripPiece.boundary, PolygonTree.isLeaf, List.append_assoc]
          · simpa using piece_ear_colored label C hL hR h (by simpa [eL] using hL')
              (by simpa [eR] using hR')
          · have h := jumps_ear_split (l.map label) (r.map label) (label eL) (label eR)
            simp only [StripContext.piece, StripPiece.chords, PolygonTree.forks,
              PolygonTree.isLeaf, PolygonTree.earChanges, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, Option.isSome_none, Bool.toNat_false, Bool.true_or,
              ite_true, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
            change 1 + 2 * PairJump (label eL) (label eR) ≤
              1 + 2 * jumps ((l ++ [eL, eR] ++ r).map label)
            simp only [List.map_append, List.map_cons, List.map_nil] at *
            omega
        · have hj : PairJump (label eL) (label eR) + 1 ≤
              jumps ((l ++ [eL, eR] ++ r).map label) := by
            have h := jumps_ear_split (l.map label) (r.map label) (label eL) (label eR)
            simp only [List.map_append, List.map_cons, List.map_nil]
            by_cases hL' : backJump (l.map label) (label eL) = 0
            · have hh := jump_pos_of_ne_zero fun he => hboth ⟨hL', he⟩
              omega
            · have hh := jump_pos_of_ne_zero hL'
              omega
          let S := StripPiece.ear hL hR h
          refine ⟨[C.piece (.seam h), S], ?_, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, StripContext.piece,
              StripPiece.boundary, StripPiece.ear, PolygonTree.isLeaf, Bool.false_eq_true, ite_false,
              List.nil_append, S]
            simpa only [List.append_assoc, List.cons_append, List.nil_append, eL, eR] using
              (List.perm_append_comm (l₁ := r) (l₂ := [eL, eR])).append_left l
          · intro t ht
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact piece_close_colored label C h hl hr
            · simp [S, StripPiece.ear, StripPiece.colored, uniformList]
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, StripPiece.chords,
              StripContext.piece, Option.isSome_some, Option.isSome_none, Bool.toNat_true,
              Bool.toNat_false, StripPiece.ear, S, PolygonTree.forks, PolygonTree.isLeaf,
              Bool.true_or, ite_true, Nat.add_zero, Nat.mul_zero, Nat.zero_add, PolygonTree.earChanges]
            change 3 + 2 * PairJump (label eL) (label eR) ≤ 1 + 2 * jumps ((l ++ [eL, eR] ++ r).map label)
            omega
      | branch hR R₁ R₂ =>
        let e : G.Dart := ⟨(_, _), hL⟩
        by_cases hj : backJump (l.map label) (label e) = 0
        · have hL' := uniform_append_single (label e) hl hj
          obtain ⟨pieces, hp, hc, hcost⟩ := ihR (C.appendLeft hL h) (by simpa [e] using hL') hr
          refine ⟨pieces, ?_, hc, ?_⟩
          · simpa [PolygonTree.isLeaf, List.append_assoc] using hp
          · simpa [PolygonTree.forks, PolygonTree.isLeaf, List.append_assoc, PolygonTree.earChanges] using hcost
        · let C' := (StripContext.nil _ _).appendLeft hL h
          have hL' : uniformList ([e].map label) := by simp [uniformList]
          have hR' : uniformList (([] : List G.Dart).map label) := by simp [uniformList]
          obtain ⟨pieces, hp, hc, hcost⟩ := ihR C' hL' hR'
          refine ⟨C.piece (.seam h) :: pieces, ?_, ?_, ?_⟩
          · simp only [List.flatMap_cons, StripContext.piece, StripPiece.boundary, List.append_nil,
              List.nil_append, PolygonTree.isLeaf, Bool.false_eq_true, ite_false]
            simp only [PolygonTree.isLeaf, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append] at hp
            refine (hp.append_left (l ++ r)).trans ?_
            have swap (s : List G.Dart) : (l ++ r ++ s).Perm (l ++ s ++ r) := by
              simpa only [List.append_assoc] using
                (List.perm_append_comm (l₁ := r) (l₂ := s)).append_left l
            rename_i mid ls rs
            simpa only [List.append_assoc, List.cons_append, List.nil_append, e] using swap (e :: (ls ++ rs))
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact piece_close_colored label C h hl hr
            · exact hc t ht
          · have hjump := jump_pos_of_ne_zero hj
            rename_i mid ls rs
            have hsplit := jumps_split_left (l.map label) (label e)
              ((ls ++ rs).map label) (r.map label)
            simp only [List.map_append, List.map_cons, List.cons_append,
              List.nil_append, List.append_nil, List.append_assoc] at hsplit hcost ⊢
            simp only [List.sum_cons, StripPiece.chords, StripContext.piece,
              Option.isSome_some, Bool.toNat_true, PolygonTree.forks, PolygonTree.isLeaf,
              Bool.true_or, ite_true, Nat.zero_add, Bool.toNat_false, Nat.add_zero,
              PolygonTree.earChanges] at hcost ⊢
            have hsub : jumps (label e :: (ls.map label ++ rs.map label)) ≤
                jumps (label e :: (ls.map label ++ (rs.map label ++ r.map label))) := by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                jumps_cut [] (r.map label) (label e :: (ls.map label ++ rs.map label))
            dsimp [e] at hsplit hsub hjump
            omega
    | branch hL L₁ L₂ =>
      cases R with
      | leaf hR =>
        let e : G.Dart := ⟨(_, _), hR⟩
        by_cases hj : frontJump (label e) (r.map label) = 0
        · have hR' := uniform_cons_label (label e) hr hj
          obtain ⟨pieces, hp, hc, hcost⟩ := ihL (C.appendRight hR h) hl (by simpa [e] using hR')
          refine ⟨pieces, ?_, hc, ?_⟩
          · simpa [PolygonTree.isLeaf, List.append_assoc] using hp
          · simpa [PolygonTree.forks, PolygonTree.isLeaf, List.append_assoc, PolygonTree.earChanges] using hcost
        · let C' := (StripContext.nil _ _).appendRight hR h
          have hL' : uniformList (([] : List G.Dart).map label) := by simp [uniformList]
          have hR' : uniformList ([e].map label) := by simp [uniformList]
          obtain ⟨pieces, hp, hc, hcost⟩ := ihL C' hL' hR'
          refine ⟨C.piece (.seam h) :: pieces, ?_, ?_, ?_⟩
          · simp only [List.flatMap_cons, StripContext.piece, StripPiece.boundary, List.append_nil,
              List.nil_append, PolygonTree.isLeaf, Bool.false_eq_true, ite_false]
            simp only [PolygonTree.isLeaf, Bool.false_eq_true, ite_false, List.nil_append] at hp
            refine (hp.append_left (l ++ r)).trans ?_
            have swap (s : List G.Dart) : (l ++ r ++ s).Perm (l ++ s ++ r) := by
              simpa only [List.append_assoc] using
                (List.perm_append_comm (l₁ := r) (l₂ := s)).append_left l
            rename_i mid ls rs
            simpa only [List.append_assoc, List.cons_append, List.nil_append, e] using swap (ls ++ rs ++ [e])
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact piece_close_colored label C h hl hr
            · exact hc t ht
          · have hjump := jump_pos_of_ne_zero hj
            rename_i mid ls rs
            have hsplit := jumps_split_right (l.map label)
              ((ls ++ rs).map label) (label e) (r.map label)
            have hsub : jumps (((ls ++ rs ++ [e]).map label)) ≤
                jumps ((l ++ ls ++ rs ++ [e]).map label) := by
              simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.append_nil] using
                jumps_cut (l.map label) [] ((ls ++ rs ++ [e]).map label)
            simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.append_assoc, e] at hsplit hsub hcost ⊢
            simp only [List.sum_cons, StripPiece.chords, StripContext.piece,
              Option.isSome_some, Bool.toNat_true, PolygonTree.forks, PolygonTree.isLeaf,
              Bool.or_true, ite_true, Nat.add_zero, Bool.toNat_false, PolygonTree.earChanges] at hcost ⊢
            dsimp [e] at hjump
            omega
      | branch hR R₁ R₂ =>
        obtain ⟨piecesL, hpL, hcL, hcostL⟩ := ihL (.nil _ _)
          (by simp [uniformList]) (by simp [uniformList])
        obtain ⟨piecesR, hpR, hcR, hcostR⟩ := ihR (.nil _ _)
          (by simp [uniformList]) (by simp [uniformList])
        refine ⟨C.piece (.seam h) :: (piecesL ++ piecesR), ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.flatMap_append, StripContext.piece, StripPiece.boundary,
            List.append_nil, List.nil_append, PolygonTree.isLeaf, Bool.false_eq_true, ite_false] at hpL hpR ⊢
          refine ((hpL.append hpR).append_left (l ++ r)).trans ?_
          rename_i midL ll lr midR rl rr
          simpa only [List.append_assoc] using
            (List.perm_append_comm (l₁ := r) (l₂ := ll ++ lr ++ rl ++ rr)).append_left l
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact piece_close_colored label C h hl hr
          · rcases List.mem_append.mp ht with ht | ht
            · exact hcL t ht
            · exact hcR t ht
        · rename_i midL ll lr midR rl rr
          have hj := jumps_cut_three (l.map label) (r.map label)
            ((ll ++ lr).map label) ((rl ++ rr).map label)
          simp only [List.map_append, List.append_nil, List.nil_append, List.append_assoc] at hj hcostL hcostR ⊢
          simp only [List.map_cons, List.sum_cons, StripPiece.chords,
            StripContext.piece, Option.isSome_some, Bool.toNat_true, PolygonTree.forks,
            PolygonTree.isLeaf, Bool.false_or, ite_false, Bool.false_eq_true, Nat.add_zero,
            Bool.toNat_false, PolygonTree.earChanges] at hcostL hcostR ⊢
          rw [List.map_append, List.sum_append]
          omega

/-- The exterior darts of a rooted triangulation split into strips whose two
boundary chains each have a single label. A label change at an ear corner is
unavailable for additional cuts. -/
theorem PolygonTree.exists_colored_strips {P : Type*} [DecidableEq P] (label : G.Dart → P)
    {a b : V} {boundary : List G.Dart} (T : PolygonTree G a b boundary)
    (h : T.isLeaf = false) :
    ∃ pieces : List (StripPiece G),
      (pieces.flatMap StripPiece.boundary).Perm boundary ∧
      (∀ S ∈ pieces, S.colored label) ∧
      (pieces.map StripPiece.chords).sum + 2 * T.earChanges label ≤
        3 * T.forks + 1 + 2 * jumps (boundary.map label) := by
  simpa [h] using scan_colored label T (.nil _ _) (by simp [uniformList])
    (by simp [uniformList])


/-- The number of non-root ears in the rooted triangulation. -/
def PolygonTree.earCount {a b : V} {l : List G.Dart}
    (T : PolygonTree G a b l) : ℕ :=
  match T with
  | .leaf _ => 0
  | .branch _ L R =>
    match L, R with
    | .leaf _, .leaf _ => 1
    | .leaf _, .branch h R₁ R₂ => (PolygonTree.branch h R₁ R₂).earCount
    | .branch h L₁ L₂, .leaf _ => (PolygonTree.branch h L₁ L₂).earCount
    | .branch h L₁ L₂, .branch k R₁ R₂ =>
      (PolygonTree.branch h L₁ L₂).earCount + (PolygonTree.branch k R₁ R₂).earCount
termination_by structural T

/-- Each branch triangle with two interior children creates one additional non-root ear. -/
theorem PolygonTree.earCount_eq_forks {a b : V} {p : List G.Dart} (T : PolygonTree G a b p) :
    T.earCount + T.isLeaf.toNat = T.forks + 1 := by
  induction T with
  | leaf h => simp [PolygonTree.earCount, PolygonTree.forks, PolygonTree.isLeaf]
  | branch h L R ihL ihR =>
    cases L with
    | leaf hL =>
      cases R with
      | leaf hR => simp [PolygonTree.earCount, PolygonTree.forks, PolygonTree.isLeaf]
      | branch hR R₁ R₂ =>
        simpa [PolygonTree.earCount, PolygonTree.forks, PolygonTree.isLeaf] using ihR
    | branch hL L₁ L₂ =>
      cases R with
      | leaf hR => simpa [PolygonTree.earCount, PolygonTree.forks, PolygonTree.isLeaf] using ihL
      | branch hR R₁ R₂ =>
        simp only [PolygonTree.earCount, PolygonTree.forks, PolygonTree.isLeaf,
          Bool.toNat_false, Nat.add_zero, Bool.false_or, Bool.false_eq_true, ite_false] at *
        omega

/-- The equal-label ears have disjoint exterior darts. A uniform two-edge
loss at those ears therefore bounds their total number by the exterior loss. -/
theorem PolygonTree.equal_ear_loss_le {P : Type*} [DecidableEq P]
    (label : G.Dart → P) (err : G.Dart → ℝ) (hn : ∀ e, 0 ≤ err e)
    (γ : ℝ)
    (hear : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      label ⟨(a,b),hab⟩ = label ⟨(b,c),hbc⟩ →
      γ ≤ err ⟨(a,b),hab⟩ + err ⟨(b,c),hbc⟩)
    {a b : V} {p : List G.Dart} (T : PolygonTree G a b p) :
    γ * ((T.earCount : ℝ) - (T.earChanges label : ℝ)) ≤ (p.map err).sum := by
  induction T with
  | leaf h =>
    simpa [PolygonTree.earCount, PolygonTree.earChanges] using hn ⟨(_, _), h⟩
  | branch h L R ihL ihR =>
    cases L with
    | leaf hL =>
      cases R with
      | leaf hR =>
        by_cases hh : label ⟨(_, _),hL⟩ = label ⟨(_, _),hR⟩
        · simpa [PolygonTree.earCount, PolygonTree.earChanges, PairJump, hh] using
            hear _ _ _ hL hR h hh
        · simp [PolygonTree.earCount, PolygonTree.earChanges, PairJump, hh]
          exact add_nonneg (hn ⟨(_, _), hL⟩) (hn ⟨(_, _), hR⟩)
      | branch hR R₁ R₂ =>
        simp only [PolygonTree.earCount, PolygonTree.earChanges, List.cons_append,
          List.nil_append, List.map_cons, List.sum_cons]
        exact ihR.trans (le_add_of_nonneg_left (hn ⟨(_, _), hL⟩))
    | branch hL L₁ L₂ =>
      cases R with
      | leaf hR =>
        simp only [PolygonTree.earCount, PolygonTree.earChanges, List.map_append,
          List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [List.map_append, List.sum_append] at ihL
        exact ihL.trans (le_add_of_nonneg_right (hn ⟨(_, _), hR⟩))
      | branch hR R₁ R₂ =>
        rw [List.map_append, List.sum_append]
        simp only [PolygonTree.earCount, PolygonTree.earChanges, Nat.cast_add]
        linarith only [ihL, ihR]



private theorem sum_strips_length_le {L : Type*} {label : G.Dart → L}
    {pieces : List (StripPiece G)} (hpieces : ∀ S ∈ pieces, S.colored label)
    (ε : ℝ) (err : G.Dart → ℝ)
    (hstrip : ∀ S : StripPiece G, S.colored label →
      ε * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) + (S.boundary.map err).sum) :
    ε * ((pieces.flatMap StripPiece.boundary).length : ℝ) ≤
      ((pieces.map StripPiece.chords).sum : ℝ) +
      (((pieces.flatMap StripPiece.boundary).map err).sum : ℝ) := by
  induction pieces with
  | nil => simp
  | cons S pieces ih =>
    have hS := hstrip S (hpieces S (List.mem_cons_self ..))
    have hr := ih (fun t ht => hpieces t (List.mem_cons_of_mem _ ht))
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, Nat.cast_add]
    linarith only [hS, hr]

private theorem PolygonTree.earChanges_le_jumps {P : Type*} [DecidableEq P]
    (label : G.Dart → P) {a b : V} {p : List G.Dart} (T : PolygonTree G a b p) :
    T.earChanges label ≤ jumps (p.map label) := by
  induction T with
  | leaf h => simp [PolygonTree.earChanges]
  | @branch a b c l r h L R ihL ihR =>
    cases L with
    | leaf hL =>
      cases R with
      | leaf hR => simp [PolygonTree.earChanges, jumps]
      | @branch _ m _ p q hR R₁ R₂ =>
        have hsub := jumps_cut [label ⟨(a,b), hL⟩] [] ((p ++ q).map label)
        simpa [PolygonTree.earChanges] using ihR.trans hsub
    | @branch _ m _ p q hL L₁ L₂ =>
      cases R with
      | leaf hR =>
        have hsub := jumps_cut [] [label ⟨(b,c), hR⟩] ((p ++ q).map label)
        simpa [PolygonTree.earChanges, List.map_append] using ihL.trans hsub
      | @branch _ n _ u v hR R₁ R₂ =>
        have hj := jumps_append ((p ++ q).map label) ((u ++ v).map label)
        rw [← List.map_append] at hj
        simp only [PolygonTree.earChanges]
        omega

/-- A rooted polygon pays for its exterior length in label transitions and
edge losses, counting each exterior edge exactly once in each loss budget. -/
theorem PolygonTree.colored_length_le {P : Type*} [DecidableEq P]
    (label : G.Dart → P) (err earErr : G.Dart → ℝ) (hn : ∀ e, 0 ≤ earErr e)
    (β γ : ℝ) (hγ : 0 < γ)
    (hear : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      label ⟨(a,b),hab⟩ = label ⟨(b,c),hbc⟩ →
      γ ≤ earErr ⟨(a,b),hab⟩ + earErr ⟨(b,c),hbc⟩)
    (hstrip : ∀ S : StripPiece G, S.colored label →
      β * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) + (S.boundary.map err).sum)
    {a b : V} {p : List G.Dart} (T : PolygonTree G a b p) (hT : T.isLeaf = false) :
    β * (p.length : ℝ) ≤ (3 : ℝ) * jumps (p.map label) +
      3 * ((p.map earErr).sum / γ) + (p.map err).sum - 2 := by
  obtain ⟨pieces, hp, hpieces, hcost⟩ := T.exists_colored_strips label hT
  have hc := sum_strips_length_le hpieces β err hstrip
  rw [hp.length_eq, (hp.map err).sum_eq] at hc
  have he := T.earCount_eq_forks
  simp only [hT, Bool.toNat_false, Nat.add_zero] at he
  have her := T.equal_ear_loss_le label earErr hn γ hear
  have heq := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using her)
  have hcost' : ((pieces.map StripPiece.chords).sum : ℝ) +
      2 * (T.earChanges label : ℝ) ≤ 3 * (T.forks : ℝ) + 1 + 2 * (jumps (p.map label) : ℝ) := by
    exact_mod_cast hcost
  have he' : (T.earCount : ℝ) = (T.forks : ℝ) + 1 := by exact_mod_cast he
  have hchange : (T.earChanges label : ℝ) ≤ (jumps (p.map label) : ℝ) := by
    exact_mod_cast T.earChanges_le_jumps label
  linarith only [hc, heq, hcost', he', hchange]


private theorem PolygonTree.rootAdj {a b : V} {p : List G.Dart} :
    PolygonTree G a b p → G.Adj a b
  | .leaf h | .branch h _ _ => h

private theorem PolygonTree.scalar_excess_le (f : G.Dart → ℝ)
    (htri : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f ⟨(a,b),hab⟩ + f ⟨(b,c),hbc⟩ - f ⟨(a,c),hac⟩ ≤ 1)
    {a b : V} {p : List G.Dart} (T : PolygonTree G a b p) :
    (p.map f).sum - f ⟨(a,b),T.rootAdj⟩ ≤ (p.length : ℝ) - 1 := by
  induction T with
  | leaf h => simp
  | @branch a b c l r h L R ihL ihR =>
    simp only [List.map_append, List.sum_append, List.length_append, Nat.cast_add]
    have hs := htri a b c L.rootAdj R.rootAdj h
    change (l.map f).sum + (r.map f).sum - f ⟨(a,c),h⟩ ≤ _
    linarith only [ihL, ihR, hs]

private theorem exists_repeated_vertex_split {a b : V} (p : G.Walk a b) (hp : ¬p.IsPath) :
    ∃ (v : V) (before : G.Walk a v) (mid : G.Walk v v) (after : G.Walk v b),
      mid.darts ≠ [] ∧ p = before.append (mid.append after) := by
  classical
  induction p with
  | nil => exact (hp Walk.IsPath.nil).elim
  | @cons a x b h p ih =>
    simp only [Walk.cons_isPath_iff, not_and_or, Classical.not_not] at hp
    rcases hp with hp | ha
    · obtain ⟨v, l, m, r, hm, he⟩ := ih hp
      exact ⟨v, .cons h l, m, r, hm, by simpa only [Walk.cons_append] using congrArg (Walk.cons h) he⟩
    · refine ⟨a, .nil, .cons h (p.takeUntil a ha), p.dropUntil a ha, by simp, ?_⟩
      simp

private theorem pairJump_join_le {P : Type*} [DecidableEq P] (l r : List P) :
    ((l.getLast?.bind fun a => r.head?.map (PairJump a))).getD 0 ≤ 1 := by
  cases l.getLast? <;> cases r.head? <;> simp [PairJump] <;> split <;> simp

private theorem jumps_remove_middle {P : Type*} [DecidableEq P] (l m r : List P) :
    jumps (l ++ r) + jumps m ≤ jumps (l ++ m ++ r) + 1 := by
  have h₁ := jumps_append l r
  have h₂ := jumps_append l m
  have h₃ := jumps_append (l ++ m) r
  have h₄ := pairJump_join_le l r
  omega

private theorem snd_eq_of_nodup_fst {U : Type*} {ts : List (G.Dart × U)}
    (h : (ts.map Prod.fst).Nodup) {e : G.Dart} {u v : U}
    (hu : (e,u) ∈ ts) (hv : (e,v) ∈ ts) : u = v := by
  induction ts with
  | nil => simp at hu
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hu with he | he <;> rcases List.mem_cons.mp hv with he' | he'
    · exact congrArg Prod.snd (he.trans he'.symm)
    · have hfst : e = t.1 := congrArg Prod.fst he
      exact (h.1 (List.mem_map.mpr ⟨(e,v), he', hfst⟩)).elim
    · have hfst : e = t.1 := congrArg Prod.fst he'
      exact (h.1 (List.mem_map.mpr ⟨(e,u), he, hfst⟩)).elim
    · exact ih h.2 he he'

private theorem exists_track_assignment {U : Type*} [Nonempty U] {ts : List (G.Dart × U)}
    (h : (ts.map Prod.fst).Nodup) :
    ∃ assign : G.Dart → U, ∀ t ∈ ts, assign t.1 = t.2 := by
  classical
  let assign (e : G.Dart) : U := if h : ∃ u, (e,u) ∈ ts then h.choose else Classical.choice ‹_›
  refine ⟨assign, ?_⟩
  rintro ⟨e,u⟩ hu
  unfold assign
  have he : ∃ w, (e,w) ∈ ts := ⟨u,hu⟩
  rw [dite_eq_left he]
  exact snd_eq_of_nodup_fst h he.choose_spec hu

private theorem scalar_loss_on_path {U : Type*} (f : G.Dart → ℝ)
    (hskew : ∀ a b (hab : G.Adj a b), f ⟨(a,b),hab⟩ = -f ⟨(b,a),hab.symm⟩)
    (htri : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f ⟨(a,b),hab⟩ + f ⟨(b,c),hbc⟩ - f ⟨(a,c),hac⟩ ≤ 1)
    {a b : V} (h : G.Adj a b) {p : List G.Dart} (T : PolygonTree G b a p)
    (t : U) (ts : List (G.Dart × U)) (hts : ts.map Prod.fst = p) :
    2 ≤ (((⟨(a,b),h⟩,t) :: ts).map (fun z => (1 : ℝ) - f z.1)).sum := by
  have hlen := congrArg List.length hts
  simp only [List.length_map] at hlen
  have hs := T.scalar_excess_le f htri
  have hsum (ts : List (G.Dart × U)) :
      (ts.map (fun z => (1 : ℝ) - f z.1)).sum =
        (ts.length : ℝ) - ((ts.map Prod.fst).map f).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  simp only [List.map_cons, List.sum_cons, hsum, hlen, hts]
  linarith only [hs, hskew a b h]

private theorem track_maps_eq_of_assignment {U O : Type*} {ts : List (G.Dart × U)}
    {assign : G.Dart → U} (hassign : ∀ t ∈ ts, assign t.1 = t.2)
    (field : G.Dart → U → O) :
    ts.map (fun t => field t.1 t.2) =
      (ts.map Prod.fst).map (fun e => field e (assign e)) := by
  rw [List.map_map]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, Function.comp_apply]
    rw [hassign t (List.mem_cons_self ..)]
    exact congrArg (List.cons (field t.1 t.2))
      (ih fun z hz => hassign z (List.mem_cons_of_mem _ hz))

private theorem strip_length_on_path {U P : Type*} [DecidableEq P] [Nonempty U]
    (label : G.Dart → U → P) (err earErr : G.Dart → U → ℝ)
    (hn : ∀ e u, 0 ≤ err e u) (hn' : ∀ e u, 0 ≤ earErr e u)
    (β γ : ℝ) (hβ : β ≤ 1) (hγ : 0 < γ)
    (hear : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ u v, label ⟨(a,b),hab⟩ u = label ⟨(b,c),hbc⟩ v →
      γ ≤ earErr ⟨(a,b),hab⟩ u + earErr ⟨(b,c),hbc⟩ v)
    (hstrip : ∀ (U₀ : G.Dart → U) (S : StripPiece G), S.colored (fun e => label e (U₀ e)) →
      β * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => err e (U₀ e)).sum)
    (f : G.Dart → ℝ)
    (hskew : ∀ a b (hab : G.Adj a b), f ⟨(a,b),hab⟩ = -f ⟨(b,a),hab.symm⟩)
    (htri : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f ⟨(a,b),hab⟩ + f ⟨(b,c),hbc⟩ - f ⟨(a,c),hac⟩ ≤ 1)
    {a b : V} (h : G.Adj a b) {p : List G.Dart} (T : PolygonTree G b a p)
    (u : U) (ts : List (G.Dart × U)) (hts : ts.map Prod.fst = p) (hp : p.Nodup) :
    let zs := (⟨(a,b),h⟩,u) :: ts
    β * (zs.length : ℝ) + 3 ≤
      3 * jumps (zs.map fun z => label z.1 z.2) +
      3 * ((zs.map fun z => earErr z.1 z.2).sum / γ) +
      (zs.map fun z => err z.1 z.2).sum +
      (5 / 2 : ℝ) * (zs.map fun z => 1 - f z.1).sum := by
  dsimp only
  have hs := scalar_loss_on_path f hskew htri h T u ts hts
  have hn'ear := div_nonneg (hn' ⟨(a,b),h⟩ u) hγ.le
  have hner := hn ⟨(a,b),h⟩ u
  have hnPieces (field : G.Dart → U → ℝ) (hf : ∀ e u, 0 ≤ field e u) :
      0 ≤ (ts.map fun z => field z.1 z.2).sum := by
    exact List.sum_nonneg fun x hx => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      exact hf _ _
  let L := ts.map fun z => label z.1 z.2
  have hlen := congrArg List.length hts
  simp only [List.length_map] at hlen
  have hj₀ : (jumps L : ℝ) ≤ (jumps (label ⟨(a,b),h⟩ u :: L) : ℝ) := by
    exact_mod_cast (show jumps L ≤ jumps (label ⟨(a,b),h⟩ u :: L) by
      rw [jumps_cons]
      omega)
  simp only [List.map_cons, List.sum_cons] at hs
  dsimp [L] at hj₀
  by_cases hleaf : T.isLeaf
  · have h₁ : p.length = 1 := by cases T <;> simp [PolygonTree.isLeaf] at hleaf ⊢
    have h₂ := Nat.cast_nonneg (α := ℝ) (jumps (label ⟨(a,b),h⟩ u :: L))
    have h₃ := div_nonneg (add_nonneg (hn' ⟨(a,b),h⟩ u) (hnPieces earErr hn')) hγ.le
    have h₄ := add_nonneg hner (hnPieces err hn)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, hlen, h₁, List.map_cons,
      List.sum_cons]
    dsimp [L] at h₂
    linarith only [hβ, hs, h₂, h₃, h₄]
  · obtain ⟨assign, hassign⟩ := exists_track_assignment (hts ▸ hp)
    have hcount := T.colored_length_le (fun e => label e (assign e))
      (fun e => err e (assign e)) (fun e => earErr e (assign e)) (fun e => hn' e (assign e))
      β γ hγ (fun a b c hab hbc hac => hear a b c hab hbc hac _ _) (hstrip assign)
      (Bool.eq_false_of_not_eq_true hleaf)
    have hml := track_maps_eq_of_assignment hassign label
    have hme := track_maps_eq_of_assignment hassign err
    have hma := track_maps_eq_of_assignment hassign earErr
    rw [hts] at hml hme hma
    rw [← hml, ← hme, ← hma, ← hlen] at hcount
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons, add_div]
    linarith only [hcount, hβ, hs, hn'ear, hner, hj₀]

/-- A closed walk's ordered tracks pay for their total length by label changes,
strip and ear losses, and the scalar deficit that accounts for repeated vertices. -/
theorem closed_walk_track_length_le [Finite V] {U P : Type*} [DecidableEq P] [Nonempty U]
    (hG : G.IsChordal) (label : G.Dart → U → P) (err earErr : G.Dart → U → ℝ)
    (hn : ∀ e u, 0 ≤ err e u) (hn' : ∀ e u, 0 ≤ earErr e u)
    (β γ : ℝ) (hβ : β ≤ 1) (hγ : 0 < γ)
    (hear : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c), G.Adj a c →
      ∀ u v, label ⟨(a,b),hab⟩ u = label ⟨(b,c),hbc⟩ v →
      γ ≤ earErr ⟨(a,b),hab⟩ u + earErr ⟨(b,c),hbc⟩ v)
    (hstrip : ∀ (U₀ : G.Dart → U) (S : StripPiece G), S.colored (fun e => label e (U₀ e)) →
      β * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
        (S.boundary.map fun e => err e (U₀ e)).sum)
    (f : G.Dart → ℝ)
    (hskew : ∀ a b (hab : G.Adj a b), f ⟨(a,b),hab⟩ = -f ⟨(b,a),hab.symm⟩)
    (htri : ∀ a b c (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      f ⟨(a,b),hab⟩ + f ⟨(b,c),hbc⟩ - f ⟨(a,c),hac⟩ ≤ 1)
    {a : V} (p : G.Walk a a) (zs : List (G.Dart × U))
    (hzs : zs.map Prod.fst = p.darts) (hne : zs ≠ []) :
    β * (zs.length : ℝ) + 3 ≤
      3 * jumps (zs.map fun z => label z.1 z.2) +
      3 * ((zs.map fun z => earErr z.1 z.2).sum / γ) +
      (zs.map fun z => err z.1 z.2).sum +
      (5 / 2 : ℝ) * (zs.map fun z => 1 - f z.1).sum := by
  classical
  induction hlen : zs.length using Nat.strong_induction_on generalizing a zs with
  | h n ih =>
    cases p with
    | nil =>
      cases zs with
      | nil => exact (hne rfl).elim
      | cons e ts => simp at hzs
    | @cons a b _ h p =>
      cases zs with
      | nil => exact (hne rfl).elim
      | cons z ts =>
        obtain ⟨e, u⟩ := z
        simp only [List.map_cons, Walk.darts_cons, List.cons.injEq] at hzs
        obtain ⟨rfl, hts⟩ := hzs
        by_cases hp : p.IsPath
        · obtain ⟨T⟩ := exists_polygon_tree hG p h.symm hp
          rw [← hlen]
          exact strip_length_on_path label err earErr hn hn' β γ hβ hγ hear hstrip
            f hskew htri h T u ts hts (Walk.darts_nodup_of_support_nodup hp.support_nodup)
        · obtain ⟨v, l, m, r, hm, he⟩ := exists_repeated_vertex_split p hp
          rw [he, Walk.darts_append, Walk.darts_append] at hts
          obtain ⟨before, tail, ht, hb, ht'⟩ := List.map_eq_append_iff.mp hts
          obtain ⟨mid, after, htail, hmid, ha⟩ := List.map_eq_append_iff.mp ht'
          subst tail
          subst ts
          let zs₀ := (⟨(a,b),h⟩,u) :: before
          have hm₀ : mid ≠ [] := by rintro rfl; exact hm hmid.symm
          have hb' : (zs₀ ++ after).map Prod.fst = ((Walk.cons h l).append r).darts := by
            simp [zs₀, hb, ha]
          have hmid_lt : mid.length < n := by
            simp only [List.length_cons, List.length_append] at hlen
            omega
          have hout_lt : (zs₀ ++ after).length < n := by
            simp only [List.length_cons, List.length_append] at hlen
            simp only [zs₀, List.length_cons, List.length_append]
            have hmpos : 0 < mid.length := List.length_pos_iff.mpr hm₀
            omega
          have h₁ := ih _ hmid_lt m mid hmid hm₀ rfl
          have h₂ := ih _ hout_lt ((Walk.cons h l).append r) (zs₀ ++ after) hb' (by simp [zs₀]) rfl
          have hj := (Nat.cast_le (α := ℝ)).mpr
            (jumps_remove_middle (zs₀.map fun z => label z.1 z.2)
              (mid.map fun z => label z.1 z.2) (after.map fun z => label z.1 z.2))
          push_cast at hj
          simp only [← List.map_append] at hj
          change _ ≤ (jumps (((zs₀ ++ mid) ++ after).map fun z => label z.1 z.2) : ℝ) + 1 at hj
          rw [List.append_assoc] at hj
          rw [← hlen]
          change β * ((zs₀ ++ (mid ++ after)).length : ℝ) + 3 ≤ _
          change _ ≤ 3 * jumps ((zs₀ ++ (mid ++ after)).map fun z => label z.1 z.2) +
            3 * (((zs₀ ++ (mid ++ after)).map fun z => earErr z.1 z.2).sum / γ) +
            ((zs₀ ++ (mid ++ after)).map fun z => err z.1 z.2).sum +
            (5 / 2 : ℝ) * ((zs₀ ++ (mid ++ after)).map fun z => 1 - f z.1).sum
          simp only [List.length_append, List.map_append, List.sum_append, Nat.cast_add,
            add_div] at h₂ ⊢
          simp only [List.map_append] at hj
          linarith only [h₁, h₂, hj]

end

end KLLChordalGap
