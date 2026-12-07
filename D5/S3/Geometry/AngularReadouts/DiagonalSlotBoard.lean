/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotBoard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotBoard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit guarded tape places each rational constant or matrix entry on the single diagonal slot and ties repeated names by windows. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotPairs
import D5.S3.Geometry.AngularReadouts.DiagonalSlotOccurrences
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotBoard
open IntervalTape ThreeLiteralRookClauses DiagonalSlotRooks
set_option autoImplicit false

abbrev Label (k : ℕ) := ℚ ⊕ (Fin k × Fin k)
private abbrev Vars (k : ℕ) := Fin (Area k+k)
private inductive Site (k : ℕ)
  | main (i : Vars k)
  | unary (i : Vars k)
  | ban (p : Vars k × Vars k)
  deriving DecidableEq

/-- An auxiliary domain test has a private vertex for its sum over nine colors. -/
private abbrev Vertex (k : ℕ) := Fin 3 ⊕ (Site k × Bool)
private abbrev Edge (k : ℕ) := Vertex k × Vertex k × Label k
private def F {k : ℕ} : Vertex k := .inl 0
private def T {k : ℕ} : Vertex k := .inl 1
private def D {k : ℕ} : Vertex k := .inl 2
private def node {k : ℕ} (s : Site k) : Vertex k := .inr (s,false)

private def domainEdges {k : ℕ} (s : Site k) (l r : Vertex k) : List (Edge k) :=
  let y : Vertex k := .inr (s,true)
  [(y,l,.inl (-7)),(y,r,.inl (-7)),(node s,y,.inl (-49))]

private def cellLabel {k : ℕ} (i : Vars k) : Label k :=
  match finSumFinEquiv.symm i with
  | .inl c => .inr (finProdFinEquiv.symm c)
  | .inr _ => .inl (-1)

private def variableEdges {k : ℕ} (i : Vars k) : List (Edge k) :=
  let x := node (Site.main i)
  let y := node (Site.unary i)
  domainEdges (.main i) F T ++ domainEdges (.unary i) F D ++
    [(x,y,.inl (-7)),(y,D,.inl (-14)),(y,F,cellLabel i),(x,F,.inl (-8))]

private def exclusionEdges {k : ℕ} (e : Vars k × Vars k) : List (Edge k) :=
  let y := node (Site.ban e)
  domainEdges (.ban e) F D ++
    [(node (.main e.1),y,.inl (-7)),(node (.main e.2),y,.inl (-7)),(y,F,.inl (-14))]

def interactions (k : ℕ) := 10*(Area k+k)+6*(boardEdges k).card+1
def exponent (k : ℕ) := 5*interactions k+11*(Area k+k)+7*(boardEdges k).card

private def orderedEdges (k : ℕ) : List (Vars k × Vars k) :=
  (((boardEdges k).image finProdFinEquiv).sort (· ≤ ·)).map finProdFinEquiv.symm

private theorem ordered_count (k : ℕ) : (orderedEdges k).length=(boardEdges k).card := by
  simp [orderedEdges,Finset.card_image_of_injective _ finProdFinEquiv.injective]

private def coreEdges (k : ℕ) : List (Edge k) :=
  (List.finRange (Area k+k)).flatMap variableEdges ++ (orderedEdges k).flatMap exclusionEdges

private def edges (k : ℕ) : List (Edge k) :=
  coreEdges k ++
    [(F,F,.inl (((7:ℚ)^exponent k)⁻¹-7))]

private theorem edge_count (k : ℕ) : (edges k).length=interactions k := by
  have ten (i : Vars k) : (variableEdges i).length=10 := rfl
  have six (e : Vars k × Vars k) : (exclusionEdges e).length=6 := rfl
  simp [edges,coreEdges,interactions,List.length_flatMap,ten,six,ordered_count,Nat.mul_comm]
  omega

private def names (k : ℕ) : List (Vertex k) :=
  F :: (edges k).flatMap (fun (a,b,_) => [a,b])

private def windows (k : ℕ) : List Window :=
  let ns := names k
  DiagonalSlotOccurrences.equalityWindows ns ++ DiagonalSlotOccurrences.pin ns T 1 ++
    DiagonalSlotOccurrences.pin ns D 2

/-- Each graph interaction uses a neutral connecting triple, then a weighted triple. -/
def labels (k : ℕ) : List (Label k) :=
  (edges k).flatMap (fun (_,_,z) => [.inl 0,.inl 0,.inl 0,z,.inl 0,.inl 0])

theorem label_count (k : ℕ) : (labels k).length=3*(2*interactions k) := by
  simp [labels,List.length_flatMap,edge_count]
  omega

def place {k : ℕ} (i : Fin (3*(2*interactions k))) : Label k :=
  (labels k).get (i.cast (label_count k).symm)

def project {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin k) (Fin k) R)
    (i : Fin (3*(2*interactions k))) : R :=
  (place i).elim (algebraMap ℚ R) (fun p => A p.1 p.2)

theorem ordinary {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) (i : Fin (3*(2*interactions k))) :
    (∃ q : ℚ, project A i=algebraMap ℚ R q) ∨ ∃ r c, project A i=A r c := by
  unfold project
  cases place i with
  | inl q => exact Or.inl ⟨q,rfl⟩
  | inr rc => exact Or.inr ⟨rc.1,rc.2,rfl⟩

def rawWindows (k : ℕ) := SlotVisibleFrame.compile (2*interactions k) (windows k)
noncomputable def family (k : ℕ) :=
  DiagonalSlotPolynomial.marked (3*(2*interactions k)) (rawWindows k)

theorem window_bound (k : ℕ) : (rawWindows k).length ≤ 6*interactions k+3 := by
  have count : (names k).length=1+2*interactions k := by
    simp [names,List.length_flatMap,edge_count]; omega
  rw [rawWindows,SlotVisibleFrame.window_count]
  unfold windows DiagonalSlotOccurrences.equalityWindows DiagonalSlotOccurrences.pin
  simp only [List.length_append,List.length_mapIdx,count]
  split_ifs <;> simp <;> omega

private theorem names_length (k : ℕ) : (names k).length=2*interactions k+1 := by
  simp [names,List.length_flatMap,edge_count,Nat.mul_comm]

private def readLabel {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) (l : Label k) := l.elim (algebraMap ℚ R) (fun p => A p.1 p.2)

private theorem read_vertex {k : ℕ} (es : List (Edge k)) (i : ℕ) (hi : i<es.length) (b : Bool) :
    (es.flatMap (fun (u,v,_) => [u,v]))[2*i+b.toNat]'(by
      simp [List.length_flatMap]; cases b <;> simp <;> omega)=if b then es[i].2.1 else es[i].1 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      have lt : i<es.length := by simpa using hi
      simpa only [List.flatMap_cons,List.cons_append,List.nil_append,Nat.mul_succ,
        show 2*i+2+b.toNat=2*i+b.toNat+2 by omega,List.getElem_cons_succ] using ih i lt

private def siteColor (k : ℕ) (c : DiagonalSlotOccurrences.Used (names k) → DiagonalSlotTransfer.Color) :=
  DiagonalSlotOccurrences.valAt (names k) c

private theorem named_end {k : ℕ} (i : Fin (interactions k)) (b : Bool) :
    (DiagonalSlotOccurrences.name (names k) (names_length k)
      (if b then DiagonalSlotPairs.right i else DiagonalSlotPairs.left i)).val =
    let e := (edges k).get (i.cast (edge_count k).symm)
    if b then e.2.1 else e.1 := by
  have h : i.val<(edges k).length := by rw [edge_count]; exact i.isLt
  have r := read_vertex (edges k) i.val h b
  cases b <;> exact r

private theorem root_val (k : ℕ) :
    (DiagonalSlotOccurrences.name (names k) (names_length k) 0).val=F := rfl

/-- The sum uses exactly the vertices named in the compiled tape, and only the
    two non-root pins that occur. Each listed interaction supplies one kernel. -/
private noncomputable def partition {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) (es : List (Edge k)) : R :=
  ∑ c : DiagonalSlotOccurrences.Used (names k) → DiagonalSlotTransfer.Color,
    let s := siteColor k c
    if s F=1 ∧ (T ∈ names k → s T=4) ∧ (D ∈ names k → s D=7) then
      (es.map (fun (u,v,l) => DiagonalSlotTransfer.kernel (readLabel A l) (s u) (s v))).prod else 0

noncomputable def edgePartition {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) := partition A (edges k)

/-- Drop only the final scalar edge; keep the coloring domain and all pins. -/
noncomputable def corePartition {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) := partition A (coreEdges k)

theorem evaluate_edges {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) :
    MvPolynomial.aeval (project A) (family k)=7^(5*interactions k)*edgePartition A := by
  let idAt := DiagonalSlotOccurrences.name (names k) (names_length k)
  let w := fun i : Fin (interactions k) => readLabel A ((edges k).get (i.cast (edge_count k).symm)).2.2
  have eq := DiagonalSlotPairs.contract (edges k) (.inl 0 : Label k) (fun e => e.2.2)
    (readLabel A) (by simp [readLabel]) (edge_count k) (windows k) (project A) (fun _ => rfl)
  rw [family,rawWindows,eq]
  congr 1
  change (∑ p, if DiagonalSlotWiring.allowed p _ then DiagonalSlotPairs.edgeWeight w p else 0)=_
  rw [show windows k=DiagonalSlotOccurrences.equalityWindows (names k) ++
      DiagonalSlotOccurrences.pin (names k) T 1 ++ DiagonalSlotOccurrences.pin (names k) D 2 from rfl,
    DiagonalSlotOccurrences.contract _ (names_length k)]
  apply Finset.sum_congr rfl
  intro c _
  let s := siteColor k c
  have atName (j : Fin (2*interactions k+1)) : c (idAt j)=s (idAt j).val := by
    simp [s,siteColor,DiagonalSlotOccurrences.valAt,(idAt j).property]
  have start : c (idAt 0)=s F := by rw [atName]; rfl
  apply ite_congr
  · change (c (idAt 0)=1 ∧ _) = (s F=1 ∧ _)
    rw [start]
    rfl
  · intro _
    let v (e : Edge k) := DiagonalSlotTransfer.kernel (readLabel A e.2.2) (s e.1) (s e.2.1)
    change (∏ i, DiagonalSlotTransfer.kernel (w i) (c (idAt (DiagonalSlotPairs.left i)))
      (c (idAt (DiagonalSlotPairs.right i)))) = ((edges k).map v).prod
    have prod : ∏ i : Fin (interactions k), v ((edges k).get (i.cast (edge_count k).symm)) =
        ((edges k).map v).prod := by
      rw [← (finCongr (edge_count k)).prod_comp,← List.prod_ofFn]
      simp [finCongr]
    rw [← prod]
    apply Finset.prod_congr rfl
    intro i _
    have l := named_end i false
    have r := named_end i true
    simp only [Bool.false_eq_true,ite_false,ite_true] at l r
    rw [atName,atName]
    exact congrArg₂ (DiagonalSlotTransfer.kernel (w i)) (congrArg s l) (congrArg s r)
  · exact fun _ => rfl

private theorem remove_last {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) : edgePartition A =
      algebraMap ℚ R (((7:ℚ)^exponent k)⁻¹)*corePartition A := by
  unfold edgePartition corePartition partition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  dsimp only
  split
  · simp [edges,List.prod_append,DiagonalSlotTransfer.kernel,readLabel,map_ofNat]
    ring
  · simp

/-- Cancellation of both the tape scale and the scalar edge leaves exactly the
    equality between the expanded and contracted color sums to verify. -/
theorem permanent_iff_core {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) :
    MvPolynomial.aeval (project A) (family k)=A.permanent ↔
      corePartition A=DiagonalSlotRooks.graph (boardEdges k) (ThreeLiteralReverseProjection.substitution A) := by
  let j := 11*(Area k+k)+7*(boardEdges k).card
  have exp : exponent k=5*interactions k+j := by simp [exponent,j,Nat.add_assoc]
  have rscale : (7:ℚ)^(5*interactions k)*((7:ℚ)^exponent k)⁻¹=(7^j)⁻¹ := by
    rw [exp,pow_add]; field_simp
  have invscale : (((7:ℚ)^j)⁻¹)*(7^j)=1 := inv_mul_cancel₀ (by positivity)
  have s := congrArg (algebraMap ℚ R) rscale
  have inv := congrArg (algebraMap ℚ R) invscale
  simp only [map_mul,map_pow,map_ofNat,map_one] at s inv
  rw [evaluate_edges,remove_last,← mul_assoc,s,DiagonalSlotRooks.permanent]
  change _ ↔ corePartition A=7^j*A.permanent
  constructor
  · intro h
    rw [← h,← mul_assoc,mul_comm (7^j),inv,one_mul]
  · intro h
    rw [h,← mul_assoc,inv,one_mul]

end D5.S3.Geometry.AngularReadouts.DiagonalSlotBoard
