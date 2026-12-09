/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantColorTwoSAT
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantColorTwoSAT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Designating winners in arbitrary rows of the 83-row link reduces the common-zero rational/integer feasibility problem to a 36-variable 2-CNF, including observations of a slack coordinate. -/
import D5.S3.Geometry.AngularReadouts.ColorConflictModel
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsLink
import D5.S3.Geometry.AngularReadouts.KleinOctantIntegralLink

namespace D5.S3.Geometry.AngularReadouts.KleinOctantColorTwoSAT
open KleinOctantThirdsLink
open KleinOctantIntegralLink (linear)
open ColorFacePropagation ColorConflictModel ColorFaceTwoSAT
set_option autoImplicit false

def ends (e : Edge) : Position 12 × Position 12 :=
  (((forbid e).1,(forbid e).2.2),((forbid e).2.1,(forbid e).2.2))
def graph : Conflicts 12 := Finset.univ.image ends
def seed : Fin 107 → Bans 12 := pack (fun v k => {(v,k+1),(v,k+2)})
  (fun e => {(ends e).1,(ends e).2})
abbrev Query := Finset (Fin 83 × Fin 3)
def bans (Q : Query) := Q.biUnion (fun q => seed (rows q.1 q.2))
def Original (Q : Query) := ∃ (a : Fin 107 → ℚ) (z : Fin 107 → ℤ),
  linear rows a ∧ linear rows z ∧ (∀ i, 0≤a i) ∧ (∀ i, a i=0 → z i=0) ∧
  ∀ q ∈ Q, a (rows q.1 q.2)=1

private def restrict {R : Type*} (f : Fin 107 → R) (p : Position 12) := f (coord p.1 p.2)
private def extend {R : Type*} [CommRing R] (f : Position 12 → R) :=
  pack (fun v k => f (v,k)) (fun e => rest f (ends e))

private theorem at_vertex {R : Type*} [CommRing R] {f : Fin 107 → R} (h : linear rows f) (v : Vertex) :
    rowSum (restrict f) v=1 := by simpa [rows,vertexRow,rowSum,restrict] using h (vertexRow v)
private theorem at_edge {R : Type*} [CommRing R] {f : Fin 107 → R} (h : linear rows f) (e : Edge) :
    rest (restrict f) (ends e)=f (slack e) := by
  have eq : f (coord (forbid e).1 (forbid e).2.2)+f (coord (forbid e).2.1 (forbid e).2.2)+f (slack e)=1 := by
    simpa [rows,edgeRow] using h (edgeRow e)
  unfold rest restrict ends
  dsimp only
  linear_combination -eq
private theorem extend_linear {R : Type*} [CommRing R] {f : Position 12 → R}
    (sums : ∀ v, rowSum f v=1) : linear rows (extend f) := by
  intro c
  obtain ⟨v|e,rfl⟩ := (@finSumFinEquiv 12 71).surjective c
  · simpa [rows,extend,rowSum] using sums v
  · simp [rows,extend,ends,rest]

private theorem win_iff {a : Fin 107 → ℚ} (h : linear rows a) (pos : ∀ i, 0≤a i) (i : Fin 107) :
    a i=1 ↔ ∀ p ∈ seed i, restrict a p=0 := by
  obtain ⟨j|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective i
  · obtain ⟨⟨v,k⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective j
    change a (coord v k)=1 ↔ ∀ p ∈ seed (coord v k), restrict a p=0
    simp only [seed,read_coord,Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq,restrict]
    have sum := at_vertex h v
    change a (coord v 0)+a (coord v 1)+a (coord v 2)=1 at sum
    have h0 := pos (coord v 0)
    have h1 := pos (coord v 1)
    have h2 := pos (coord v 2)
    fin_cases k <;> norm_num <;> constructor <;> rintro hwin <;> (first | constructor <;> linarith | rcases hwin with ⟨_,_⟩; linarith)
  · change a (slack e)=1 ↔ ∀ p ∈ seed (slack e), restrict a p=0
    simp only [seed,read_slack,Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
    have eq := at_edge h e
    unfold rest at eq
    have h0 : 0≤restrict a (ends e).1 := pos _
    have h1 : 0≤restrict a (ends e).2 := pos _
    constructor
    · intro one; constructor <;> linarith
    · rintro ⟨_,_⟩; linarith

private theorem obs_iff {a : Fin 107 → ℚ} (h : linear rows a) (pos : ∀ i, 0≤a i) (Q : Query) :
    (∀ q ∈ Q, a (rows q.1 q.2)=1) ↔ ∀ p ∈ bans Q, restrict a p=0 := by
  constructor
  · intro wins p hp
    obtain ⟨q,hq,hs⟩ := Finset.mem_biUnion.mp hp
    exact (win_iff h pos _).mp (wins q hq) p hs
  · intro zeros q hq
    exact (win_iff h pos _).mpr (fun p hp => zeros p (Finset.mem_biUnion.mpr ⟨q,hq,hp⟩))

theorem original_iff (Q : Query) : Original Q ↔ Paired graph (bans Q) := by
  constructor
  · rintro ⟨a,z,ha,hz,pos,zero,wins⟩
    refine ⟨restrict a,restrict z,fun v => ⟨at_vertex ha v,at_vertex hz v⟩,
      fun p => ⟨pos _,zero _⟩,?_,(obs_iff ha pos Q).mp wins⟩
    intro edge he
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
    rw [at_edge ha,at_edge hz]
    exact ⟨pos _,zero _⟩
  · rintro ⟨a,z,sums,coords,edges,off⟩
    have edge (e : Edge) := edges (ends e) (Finset.mem_image_of_mem ends (Finset.mem_univ e))
    have all (i : Fin 107) : 0≤extend a i ∧ (extend a i=0 → extend z i=0) := by
      obtain ⟨j|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective i
      · obtain ⟨⟨v,k⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective j
        change 0≤extend a (coord v k) ∧ (extend a (coord v k)=0 → extend z (coord v k)=0)
        simpa [extend] using coords (v,k)
      · change 0≤extend a (slack e) ∧ (extend a (slack e)=0 → extend z (slack e)=0)
        simpa [extend] using edge e
    have ha := extend_linear (fun v => (sums v).1)
    refine ⟨extend a,extend z,ha,extend_linear (fun v => (sums v).2),fun i => (all i).1,
      fun i => (all i).2,(obs_iff ha (fun i => (all i).1) Q).mpr ?_⟩
    simpa [restrict,extend] using off

theorem row_twoSAT (Q : Query) : Original Q ↔ ∃ a, models (formula graph (bans Q)) a :=
  (original_iff Q).trans (twoSAT graph (bans Q))

theorem clause_bound (Q : Query) : (formula graph (bans Q)).card≤143 := by
  have bound := size graph (bans Q)
  have card : graph.card≤71 := by simpa [graph] using (Finset.card_image_le (s:=Finset.univ) (f:=ends))
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantColorTwoSAT
