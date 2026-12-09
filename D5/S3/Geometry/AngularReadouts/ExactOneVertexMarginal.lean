/- GID: D5/S3/Geometry/AngularReadouts/ExactOneVertexMarginal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneVertexMarginal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On any selected vertex set the rank drop on adding a vertex has diminishing returns. Local degree and rank drop determine exactly whether the matching decoder enumerates fewer candidates. -/
import D5.S3.Geometry.AngularReadouts.ForestChordMarginal
import D5.S3.Geometry.AngularReadouts.ExactOnePairChoice

namespace D5.S3.Geometry.AngularReadouts.ExactOneVertexMarginal
open ExactOneMatchingSupport ExactOneMatchingChordCode ExactOneJointChordDensity ExactOnePairChoice
open ExactOneSingleVertexChoice ExactOneJointChordSum ExactOneChordParity ExactOneChordDensity
open SignedMatchingIsolation Finset ForestChordMarginal
set_option autoImplicit false
variable {n : ℕ}

abbrev graph (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) := remaining H p (fun v : S => v.val)

def cost (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) :=
  (∏ v ∈ S, degree H v)*2^rank (graph H p S)

theorem cardinality (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) :
    Fintype.card (Choices H p (fun v : S => v.val))=cost H p S := by
  rw [choices_card]
  simp [cost,graph,remaining_eq,star_card]
  exact prod_attach S (degree H)

private def cut (p : Perm n) (v : Vertex n) (e : Cell n) : Bool := decide (p e.2≠e.1 ∧ incident v e=true)

private theorem inserted (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) (v : Vertex n) :
    cells (graph H p (insert v S))=(cells (graph H p S)).filter (fun e => !(cut p v e)) := by
  simp only [cells,List.filter_filter]
  apply List.filter_congr
  rintro ⟨i,j⟩ _
  by_cases hp : p j=i <;> cases inc : incident v (i,j) <;> simp [graph,remaining,cut,hp,inc]

private theorem filter_nested {A : Type*} (a b : A → Bool) (h : ∀ e, a e=true → b e=true) (l : List A) :
    (l.filter a).Sublist (l.filter b) := by
  induction l with
  | nil => exact .slnil
  | cons e l ih =>
    by_cases ha : a e=true
    · simpa [ha,h e ha] using ih.cons_cons e
    · by_cases hb : b e=true
      · simpa [ha,hb] using ih.cons e
      · simpa [ha,hb] using ih

private theorem cells_nested (H : Edges n) (p : Perm n) {S T : Finset (Vertex n)} (sub : S⊆T) :
    (cells (graph H p T)).Sublist (cells (graph H p S)) := by
  apply filter_nested
  rintro ⟨i,j⟩ yes
  simp only [graph,remaining,Bool.and_eq_true,decide_eq_true_eq] at yes ⊢
  exact ⟨yes.1,yes.2.imp_right (fun h l => h ⟨l.val,sub l.property⟩)⟩

def dropRank (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) (v : Vertex n) :=
  rank (graph H p S)-rank (graph H p (insert v S))

private theorem partition_rank (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) (v : Vertex n) :
    rank (graph H p S)=rank (graph H p (insert v S))+
      gain src dst ((cells (graph H p S)).filter (cut p v)) (cells (graph H p (insert v S))) := by
  let es := cells (graph H p S)
  have perm := (List.filter_append_perm (cut p v) es).symm
  have eq := (perm_length src dst perm).trans (append_length src dst _ _)
  simpa only [rank,extra,inserted,es] using eq

theorem drop_add (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) (v : Vertex n) :
    rank (graph H p (insert v S))+dropRank H p S v=rank (graph H p S) := by
  have := partition_rank H p S v
  unfold dropRank
  omega

theorem diminishing (H : Edges n) (p : Perm n) {S T : Finset (Vertex n)} (sub : S⊆T) (v : Vertex n) :
    dropRank H p T v≤dropRank H p S v := by
  have x := partition_rank H p S v
  have y := partition_rank H p T v
  have a := (cells_nested H p sub).filter (cut p v)
  have b := cells_nested H p (insert_subset_insert v sub)
  have mono := gain_mono src dst a b.subset
  unfold dropRank
  omega

/-- Deleting the remaining nonreference star edges can remove at most d−1 cycles. -/
theorem drop_le (H : Edges n) (p : Perm n) (hp : Supported H p) (S : Finset (Vertex n)) (v : Vertex n) :
    dropRank H p S v≤degree H v-1 := by
  let front := (cells (graph H p S)).filter (cut p v)
  have sub : front.toFinset⊆rest H p v := by
    intro e he
    obtain ⟨held,off⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    have original := (Bool.and_eq_true_iff.mp ((mem_cells ..).mp held)).1
    have info := of_decide_eq_true off
    apply mem_erase.mpr
    refine ⟨fun eq => info.1 ((ExactOneJointChordDecoder.entry p v e).mp eq).2,?_⟩
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_cells H e).mpr original),info.2⟩
  have bound := card_le_card sub
  rw [List.toFinset_card_of_nodup ((ExactOneMatchingChordCode.nodup _).filter _)] at bound
  rw [rest,card_erase_of_mem (in_star H hp v),star_card] at bound
  change front.length≤degree H v-1 at bound
  have part := partition_rank H p S v
  have cap := gain_le_length src dst front (cells (graph H p (insert v S)))
  change rank _=rank _+gain src dst front _ at part
  unfold dropRank
  omega

theorem update (H : Edges n) (p : Perm n) (S : Finset (Vertex n)) {v : Vertex n} (fresh : v∉S) :
    cost H p (insert v S)*2^dropRank H p S v=degree H v*cost H p S := by
  unfold cost
  rw [prod_insert fresh, mul_assoc, mul_assoc,←pow_add,drop_add]

theorem positive (H : Edges n) (p : Perm n) (hp : Supported H p) (S : Finset (Vertex n)) :
    0<cost H p S := by
  apply Nat.mul_pos _ (by positivity)
  apply Finset.prod_pos
  intro v _
  rw [←star_card]
  exact card_pos.mpr ⟨_,in_star H hp v⟩

theorem improves_iff (H : Edges n) (p : Perm n) (hp : Supported H p) (S : Finset (Vertex n)) {v : Vertex n}
    (fresh : v∉S) :
    cost H p (insert v S)<cost H p S ↔ degree H v<2^dropRank H p S v := by
  have pos := positive H p hp S
  have power : 0<2^dropRank H p S v := by positivity
  calc
    _ ↔ cost H p (insert v S)*2^dropRank H p S v < cost H p S*2^dropRank H p S v :=
      (Nat.mul_lt_mul_right power).symm
    _ ↔ _ := by rw [update H p S fresh,Nat.mul_comm (cost H p S),Nat.mul_lt_mul_right pos]

/-- With an upper bound on the number selected, a nonimproving vertex can be excluded throughout a subtree. -/
theorem discard (H : Edges n) (p : Perm n) (hp : Supported H p) {S T : Finset (Vertex n)} (sub : S⊆T)
    {v : Vertex n} (fresh : v∉T) (stop : 2^dropRank H p S v≤degree H v) :
    cost H p T≤cost H p (insert v T) := by
  apply Nat.le_of_not_gt
  intro better
  have lower := (improves_iff H p hp T fresh).mp better
  exact (Nat.not_lt_of_ge stop) (lower.trans_le (Nat.pow_le_pow_right (by decide) (diminishing H p sub v)))

end D5.S3.Geometry.AngularReadouts.ExactOneVertexMarginal
