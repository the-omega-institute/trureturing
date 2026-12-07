/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotBoard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotBoard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A guarded tape with one diagonal slot variable per frame projects to every rational permanent by ordinary substitutions. -/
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

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotBoard
open DiagonalSlotTransfer DiagonalSlotBoolean DiagonalSlotRooks DiagonalSlotOccurrences ThreeLiteralRookClauses
set_option autoImplicit false
variable {k : ℕ}
private abbrev Conflict (k : ℕ) := ↥(boardEdges k)
private abbrev Config (k : ℕ) :=
  (Vars k → Color) × (Vars k → Color × Color × Color) × (Conflict k → Color × Color)

private def palette {k : ℕ} (a : Config k) : Vertex k → Color
  | .inl j => ![1,4,7] j
  | .inr (.main i,false) => a.1 i
  | .inr (.main i,true) => (a.2.1 i).1
  | .inr (.unary i,false) => (a.2.1 i).2.1
  | .inr (.unary i,true) => (a.2.1 i).2.2
  | .inr (.ban e,b) => if h : e ∈ boardEdges k then
      if b then (a.2.2 ⟨e,h⟩).2 else (a.2.2 ⟨e,h⟩).1 else 0

private def paint (a : Config k) (v : Used (names k)) := palette a v.val
private def gather (c : Used (names k) → Color) : Config k :=
  let s := siteColor k c
  (fun i => s (.inr (.main i,false)),
    (fun i => (s (.inr (.main i,true)),s (.inr (.unary i,false)),s (.inr (.unary i,true)))),
    fun e => (s (.inr (.ban e.val,false)),s (.inr (.ban e.val,true))))

private def ends (es : List (Edge k)) : List (Vertex k) := es.flatMap (fun (u,v,_) => [u,v])
private theorem ordered_mem (e : Vars k × Vars k) : e ∈ orderedEdges k ↔ e ∈ boardEdges k := by
  simp only [orderedEdges,List.mem_map,Finset.mem_sort,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨v,h,rfl⟩,rfl⟩
    simpa using h
  · exact fun h => ⟨_,⟨e,h,rfl⟩,Equiv.symm_apply_apply _ _⟩
private theorem used_local (v : Vertex k) :
    v ∈ names k ↔ v=F ∨
      (∃ i : Vars k, v ∈ ends (variableEdges i)) ∨
      ∃ e ∈ boardEdges k, v ∈ ends (exclusionEdges e) := by
  simp only [names,edges,coreEdges,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.flatMap_assoc,ends,
    List.mem_flatMap,List.mem_finRange,true_and,ordered_mem]
  constructor
  · rintro (h|h|h|h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inl h
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private theorem main_used (i : Vars k) (b : Bool) :
    Sum.inr (Site.main i,b) ∈ names k ∧ Sum.inr (Site.unary i,b) ∈ names k := by
  constructor <;> apply (used_local _).mpr <;> right <;> left <;> refine ⟨i,?_⟩ <;>
    cases b <;> simp [ends,variableEdges,domainEdges,node]

private theorem ban_used (e : Vars k × Vars k) (b : Bool) :
    Sum.inr (Site.ban e,b) ∈ names k ↔ e ∈ boardEdges k := by
  rw [used_local]
  simp [ends,variableEdges,exclusionEdges,domainEdges,node,F,T,D]
  cases b <;> simp <;> exact ⟨fun ⟨u,v,h,eq⟩ => eq ▸ h,fun h => ⟨e.1,e.2,h,rfl⟩⟩

private theorem root_used (k : ℕ) : (F : Vertex k) ∈ names k := (used_local _).mpr (Or.inl rfl)

private theorem at_used (a : Config k) (v : Vertex k) (h : v ∈ names k) :
    siteColor k (paint a) v=palette a v := by simp [siteColor,valAt,h,paint]

private theorem inverse (a : Config k) : gather (paint a)=a := by
  refine Prod.ext (funext (fun i => ?_)) (Prod.ext (funext (fun i => ?_)) (funext (fun e => ?_)))
  · exact at_used a _ (main_used i false).1
  · simp only [gather,at_used a _ (main_used i true).1,at_used a _ (main_used i false).2,
      at_used a _ (main_used i true).2,palette]
  · simp [gather,at_used a _ ((ban_used e.val false).mpr e.property),
      at_used a _ ((ban_used e.val true).mpr e.property),palette,e.property]

private def pinned (c : Used (names k) → Color) := siteColor k c F=1 ∧
  (T ∈ names k → siteColor k c T=4) ∧ (D ∈ names k → siteColor k c D=7)

private theorem painted (a : Config k) : pinned (paint a) := by
  refine ⟨at_used a _ (root_used k),fun h => at_used a _ h,fun h => at_used a _ h⟩

private theorem restore (c : Used (names k) → Color) (h : pinned c) : paint (gather c)=c := by
  funext v
  have val : siteColor k c v.val=c v := by simp [siteColor,valAt,v.property]
  rw [← val]
  rcases v with ⟨i|⟨s,b⟩,hv⟩
  · fin_cases i
    · exact h.1.symm
    · exact (h.2.1 hv).symm
    · exact (h.2.2 hv).symm
  · cases s with
    | main i => cases b <;> rfl
    | unary i => cases b <;> rfl
    | ban e =>
      have he := (ban_used e b).mp hv
      cases b <;> simp [paint,gather,palette,he]

variable {R : Type*} [CommRing R]

private def domainTerm (f t s h : Color) : R :=
  kernel (-7) h f * kernel (-7) h t * kernel (-49) s h
private def oneTerm (z : R) (s : Color) (q : Color × Color × Color) : R :=
  domainTerm 1 4 s q.1 * domainTerm 1 7 q.2.1 q.2.2 *
  (kernel (-7) s q.2.1 * kernel (-14) q.2.1 7 * kernel z q.2.1 1 * kernel (-8) s 1)
private def banTerm (s t : Color) (q : Color × Color) : R :=
  domainTerm 1 7 q.1 q.2 * (kernel (-7) s q.1 * kernel (-7) t q.1 * kernel (-14) q.1 1)

private theorem one_sum (z : R) (s : Color) :
    ∑ q, oneTerm z s q=domain R 1 4 s * unary z s := by
  let u (y : Color) := kernel (-7) s y * kernel (-14) y 7 * kernel z y 1 * kernel (-8) s 1
  change (∑ q : Color × Color × Color, domainTerm 1 4 s q.1 * domainTerm 1 7 q.2.1 q.2.2 * u q.2.1)=_
  simp only [Fintype.sum_prod_type,mul_assoc]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  rfl

private theorem ban_sum (s t : Color) : ∑ q, banTerm (R:=R) s t q=exclusion R s t := by
  simp only [Fintype.sum_prod_type,banTerm,domainTerm,exclusion,domain,Finset.sum_mul]

private theorem expanded_graph (w : Vars k → R) :
    (∑ a : Config k, (∏ i, oneTerm (w i) (a.1 i) (a.2.1 i)) *
      ∏ e : Conflict k, banTerm (a.1 e.val.1) (a.1 e.val.2) (a.2.2 e)) =
    graph (boardEdges k) w := by
  classical
  unfold graph
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.prod_attach (boardEdges k) (fun e => exclusion R (p e.1) (p e.2))]
  simp only [Finset.attach_eq_univ,← one_sum,← ban_sum,Fintype.prod_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

variable [Algebra ℚ R]

private def edgeValue (A : Matrix (Fin k) (Fin k) R) (s : Vertex k → Color) (e : Edge k) :=
  kernel (readLabel A e.2.2) (s e.1) (s e.2.1)

private theorem core_sum (A : Matrix (Fin k) (Fin k) R) :
    corePartition A = ∑ a : Config k, ((coreEdges k).map (edgeValue A (palette a))).prod := by
  classical
  let summand (c : Used (names k) → Color) :=
    if pinned c then ((coreEdges k).map (edgeValue A (siteColor k c))).prod else 0
  have orig : corePartition A=∑ c, summand c := by
    unfold corePartition partition
    apply Finset.sum_congr rfl
    intro c _
    unfold summand
    apply ite_congr <;> intros <;> rfl
  rw [orig]
  have off (c : Used (names k) → Color) (_ : c ∈ Finset.univ) (out : c ∉ Finset.univ.image paint) :
      summand c=0 := by
    apply ite_eq_right
    intro h
    exact out (Finset.mem_image.mpr ⟨gather c,Finset.mem_univ _,restore c h⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image paint)) off,
    Finset.sum_image (fun _ _ _ _ h => by simpa only [inverse] using congrArg gather h)]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [summand]
  rw [ite_eq_left (painted a)]
  congr 1
  apply List.map_congr_left
  intro e he
  have used (v : Vertex k) (hv : v=e.1 ∨ v=e.2.1) : v ∈ names k := by
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨e,List.mem_append_left _ he,by simpa using hv⟩
  simp only [edgeValue,at_used a _ (used _ (Or.inl rfl)),at_used a _ (used _ (Or.inr rfl))]

omit [Algebra ℚ R] in
private theorem ordered_prod (v : Vars k × Vars k → R) :
    ((orderedEdges k).map v).prod=∏ e ∈ boardEdges k, v e := by
  classical
  let f := fun j : Fin ((Area k+k)*(Area k+k)) => v (finProdFinEquiv.symm j)
  let es := (boardEdges k).image finProdFinEquiv
  unfold orderedEdges
  rw [List.map_map]
  change ((es.sort (· ≤ ·)).map f).prod=_
  rw [((Finset.sort_perm_toList es (· ≤ ·)).map f).prod_eq,Finset.prod_map_toList,
    Finset.prod_image (fun _ _ _ _ h => finProdFinEquiv.injective h)]
  simp

private theorem variable_value (A : Matrix (Fin k) (Fin k) R) (a : Config k) (i : Vars k) :
    ((variableEdges i).map (edgeValue A (palette a))).prod=
      oneTerm (readLabel A (cellLabel i)) (a.1 i) (a.2.1 i) := by
  simp [variableEdges,domainEdges,edgeValue,node,palette,F,D,T,oneTerm,domainTerm,readLabel,map_ofNat]
  ring

private theorem conflict_value (A : Matrix (Fin k) (Fin k) R) (a : Config k) (e : Conflict k) :
    ((exclusionEdges e.val).map (edgeValue A (palette a))).prod=
      banTerm (a.1 e.val.1) (a.1 e.val.2) (a.2.2 e) := by
  simp [exclusionEdges,domainEdges,edgeValue,node,palette,F,D,banTerm,domainTerm,readLabel,map_ofNat,e.property]
  ring

private theorem label_eq (A : Matrix (Fin k) (Fin k) R) (i : Vars k) :
    readLabel A (cellLabel i)=ThreeLiteralReverseProjection.substitution A i := by
  unfold cellLabel ThreeLiteralReverseProjection.substitution
  cases finSumFinEquiv.symm i <;> simp [readLabel,ThreeLiteralReverseProjection.unflatten]

theorem core_eq_graph (A : Matrix (Fin k) (Fin k) R) :
    corePartition A=graph (boardEdges k) (ThreeLiteralReverseProjection.substitution A) := by
  classical
  rw [core_sum,← expanded_graph]
  apply Finset.sum_congr rfl
  intro a _
  have flatten {α : Type} (xs : List α) (f : α → List (Edge k)) :
      ((xs.flatMap f).map (edgeValue A (palette a))).prod=
      (xs.map (fun x => ((f x).map (edgeValue A (palette a))).prod)).prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [coreEdges,List.map_append,List.prod_append,flatten]
  congr 1
  · simp only [← List.ofFn_eq_map,List.prod_ofFn,variable_value,label_eq]
  · rw [ordered_prod]
    rw [← Finset.prod_attach (boardEdges k)]
    apply Finset.prod_congr Finset.attach_eq_univ
    intro e _
    exact conflict_value A a e

/-- An ordinary projection from the actual one-diagonal-slot tape to the permanent, at every order. -/
theorem permanent (A : Matrix (Fin k) (Fin k) R) :
    MvPolynomial.aeval (project A) (family k)=A.permanent :=
  (permanent_iff_core A).mpr (core_eq_graph A)

theorem resources (k : ℕ) :
    (labels k).length ≤ 72*k^3+96*k^2+60*k+6 ∧
    (rawWindows k).length ≤ 72*k^3+96*k^2+60*k+9 ∧
    exponent k ≤ 74*k^3+98*k^2+61*k+5 := by
  have h := board_edge_bound k
  have hw := window_bound k
  rw [label_count]
  unfold exponent interactions at *
  simp only [Area,show k*k=k^2 by ring] at *
  omega

end D5.S3.Geometry.AngularReadouts.DiagonalSlotBoard
