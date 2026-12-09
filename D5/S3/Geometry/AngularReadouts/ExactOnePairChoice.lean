/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePairChoice
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePairChoice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directly mask nonreference edges incident to selected vertices. Scoring distinct pairs by the remaining cycle rank minimizes the actual number of decoder inputs. -/
import D5.S3.Geometry.AngularReadouts.ExactOneSingleVertexChoice

namespace D5.S3.Geometry.AngularReadouts.ExactOnePairChoice
open ExactOneMatchingSupport ExactOneMatchingChordCode ExactOneChordParity SignedMatchingIsolation
open ExactOneChordRestriction ExactOneJointChordDensity ExactOneChordDensity ExactOneJointChordSum
open ExactOneSingleVertexChoice ExactOneChordEquality Finset
set_option autoImplicit false
variable {n : ℕ} {J : Type*} [Fintype J]

def remaining (E : Edges n) (p : Perm n) (v : J → Vertex n) : Edges n := fun i j =>
  E i j && decide (p j=i ∨ ∀ l, incident (v l) (i,j)=false)

theorem remaining_eq (E : Edges n) (p : Perm n) (v : J → Vertex n) :
    remaining E p v=residual E p v := by
  classical
  funext i j
  let e : Cell n := (i,j)
  have obs : e∈removed (cell E p v) ↔ ∃ l, e∈rest E p (v l) := by
    constructor
    · intro h
      obtain ⟨l,_,rfl'⟩ := mem_image.mp h
      exact ⟨l.1,rfl' ▸ l.2.property⟩
    · rintro ⟨l,h⟩
      exact mem_image.mpr ⟨⟨l,⟨e,h⟩⟩,mem_univ _,rfl⟩
  have edge (l) : e∈rest E p (v l) ↔ E i j=true ∧ incident (v l) e=true ∧ p j≠i := by
    simp only [rest,mem_erase,ExactOneChordParity.star,mem_filter,List.mem_toFinset,mem_cells,
      ne_eq,ExactOneJointChordDecoder.entry]
    change (¬(incident (v l) e=true ∧ p j=i)) ∧ E i j=true ∧ incident (v l) e=true ↔ _
    tauto
  apply Bool.eq_iff_iff.mpr
  simp only [remaining,ExactOneJointChordDensity.residual,remainder,Bool.and_eq_true,decide_eq_true_eq]
  change _ ↔ E i j=true ∧ e∉removed (cell E p v)
  rw [obs]
  simp only [edge]
  by_cases yes : E i j=true
  · by_cases ref : p j=i <;> simp [yes,ref,e]
  · simp [yes]

def two (u w : Vertex n) := fun b : Bool => if b then w else u

def cost (E : Edges n) (p : Perm n) (uw : Vertex n × Vertex n) :=
  degree E uw.1 * degree E uw.2 * 2^rank (remaining E p (two uw.1 uw.2))

theorem cost_eq (E : Edges n) (p : Perm n) (u w : Vertex n) :
    Fintype.card (Choices E p (two u w))=cost E p (u,w) := by
  rw [choices_card]
  simp [cost,remaining_eq,two,star_card,Nat.mul_comm]

theorem cost_swap (E : Edges n) (p : Perm n) (u w : Vertex n) : cost E p (u,w)=cost E p (w,u) := by
  have same : remaining E p (two u w)=remaining E p (two w u) := by
    funext i j
    simp [remaining,two,Bool.forall_bool,and_comm]
  simp only [cost,same,Nat.mul_comm (degree E u) (degree E w)]

private def index : Vertex n → ℕ
  | .inl i => i.val
  | .inr j => n+j.val

private theorem index_injective : Function.Injective (index (n:=n)) := by
  rintro (i|j) (a|b) h <;> simp [index] at h ⊢ <;> omega

def pairs (n : ℕ) := ((vertices n).product (vertices n)).filter (fun uw => index uw.1 < index uw.2)

private theorem mem_pairs (u w : Vertex n) : (u,w)∈pairs n ↔ index u < index w := by
  cases u <;> cases w <;> simp [pairs,vertices]

/-- Each score is computed once before comparing pairs. -/
def bestPair (E : Edges n) (p : Perm n) :=
  (((pairs n).map (fun uw => (uw,cost E p uw))).argmin Prod.snd).map Prod.fst

theorem bestPair_none (E : Edges n) (p : Perm n) : bestPair E p=none ↔ n=0 := by
  simp only [bestPair,Option.map_eq_none_iff,List.argmin_eq_none,List.map_eq_nil_iff]
  constructor
  · intro empty
    by_contra positive
    let i : Fin n := ⟨0,Nat.pos_of_ne_zero positive⟩
    have hit := (mem_pairs (.inl i) (.inr i)).mpr (by simp [index]; omega)
    rw [empty] at hit
    exact List.not_mem_nil hit
  · rintro rfl
    rfl

theorem optimal (E : Edges n) (p : Perm n) {u w : Vertex n} (best : bestPair E p=some (u,w)) :
    u≠w ∧ ∀ x y : Vertex n, x≠y → cost E p (u,w)≤cost E p (x,y) := by
  obtain ⟨⟨uw,b⟩,h,rfl'⟩ := Option.map_eq_some_iff.mp best
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp (List.argmin_mem h)
  have uwEq : z=(u,w) := (congrArg Prod.fst eq).trans rfl'
  subst z
  have cb : cost E p (u,w)=b := congrArg Prod.snd eq
  refine ⟨fun he => (ne_of_lt ((mem_pairs u w).mp hz)) (congrArg index he),?_⟩
  intro x y ne
  have compare (a b' : Vertex n) (lt : index a < index b') : b≤cost E p (a,b') :=
    List.le_of_mem_argmin (f:=Prod.snd) (List.mem_map.mpr ⟨(a,b'),(mem_pairs a b').mpr lt,rfl⟩) h
  rw [cb]
  rcases lt_or_gt_of_ne (fun eq => ne (index_injective eq)) with lt|lt
  · exact compare x y lt
  · rw [cost_swap]
    exact compare y x lt

end D5.S3.Geometry.AngularReadouts.ExactOnePairChoice
