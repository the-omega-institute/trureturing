/- GID: D5/S3/Geometry/AngularReadouts/ExactOneIncidenceRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneIncidenceRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The residual cycle rank counts edges with both endpoints unselected. This discharges the rank hypothesis in the cubic independent-set threshold reduction. -/
import D5.S3.Geometry.AngularReadouts.ExactOneCubicIncidence

namespace D5.S3.Geometry.AngularReadouts.ExactOneIncidenceRank
open ExactOneCubicIncidence ExactOneMatchingChordCode ExactOneVertexMarginal ExactOneBudgetChoice
open Finset
set_option autoImplicit false
variable {n m : ℕ}

private abbrev Index (n m : ℕ) := Fin (2*n+m)
private def back (u : Fin n) : Index n m := ⟨u.val,by omega⟩
private def pick (u : Fin n) : Index n m := ⟨n+u.val,by omega⟩
private def sink (e : Fin m) : Index n m := ⟨2*n+e.val,by omega⟩
private def lo (z : Fin (n-1)) : Fin n := ⟨z.val,by omega⟩
private def hi (z : Fin (n-1)) : Fin n := ⟨z.val+1,by omega⟩
private abbrev residual (G : Input n m) (S : Finset (Fin n)) :=
  graph (mask G) (Equiv.refl _) (selected S)

private theorem retained (G : Input n m) (S : Finset (Fin n)) (i j : Index n m) :
    residual G S i j=true ↔ mask G i j=true ∧ (j=i ∨ ∀ u∈S, pick u≠i) := by
  change (mask G i j && decide (j=i ∨ ∀ t : selected S,
    ExactOneChordParity.incident t.val (i,j)=false))=true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor
  · intro h u hu eq
    have v : selector (m:=m) u∈selected S := mem_image_of_mem _ hu
    have zero := h ⟨_,v⟩
    simp [ExactOneChordParity.incident,src,dst,selector,← eq,pick] at zero
  · rintro h ⟨v,hv⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have ne := (h u hu).symm
    simpa [ExactOneChordParity.incident,src,dst,selector,pick] using ne

private abbrev Labels (G : Input n m) (S : Finset (Fin n)) :=
  Index n m ⊕ Fin (n-1) ⊕ Fin n ⊕ {e : Fin m // G.left e∉S} ⊕ {e : Fin m // G.right e∉S}

private def cell (G : Input n m) (S : Finset (Fin n)) : Labels G S → Cell (2*n+m)
  | .inl i => (i,i)
  | .inr (.inl z) => (back (lo z),back (hi z))
  | .inr (.inr (.inl u)) => (back u,pick u)
  | .inr (.inr (.inr (.inl e))) => (pick (G.left e),sink e)
  | .inr (.inr (.inr (.inr e))) => (pick (G.right e),sink e)

private theorem occurs (G : Input n m) (S : Finset (Fin n)) (i j : Index n m) :
    residual G S i j=true ↔ ∃ z, cell G S z=(i,j) := by
  rw [retained]
  constructor
  · rintro ⟨yes,keep⟩
    rcases of_decide_eq_true yes with rfl|⟨bi,bj,succ⟩|⟨bi,eq⟩|⟨e,ej,li|ri⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr (.inl ⟨i.val,by omega⟩),Prod.ext rfl (Fin.ext succ.symm)⟩
    · exact ⟨.inr (.inr (.inl ⟨i.val,bi⟩)),Prod.ext rfl (Fin.ext eq.symm)⟩
    · have hold : G.left e∉S := by
        intro h
        rcases keep with diag|ok
        · have := congrArg Fin.val diag; omega
        · exact ok _ h (Fin.ext li.symm)
      exact ⟨.inr (.inr (.inr (.inl ⟨e,hold⟩))),Prod.ext (Fin.ext li.symm) (Fin.ext ej.symm)⟩
    · have hold : G.right e∉S := by
        intro h
        rcases keep with diag|ok
        · have := congrArg Fin.val diag; omega
        · exact ok _ h (Fin.ext ri.symm)
      exact ⟨.inr (.inr (.inr (.inr ⟨e,hold⟩))),Prod.ext (Fin.ext ri.symm) (Fin.ext ej.symm)⟩
  · rintro ⟨(a|z|u|l|r),eq⟩ <;> simp only [cell,Prod.mk.injEq] at eq <;> obtain ⟨rfl,rfl⟩ := eq
    · exact ⟨supported G _,Or.inl rfl⟩
    · refine ⟨decide_eq_true (Or.inr (Or.inl ⟨(lo z).isLt,(hi z).isLt,rfl⟩)),Or.inr ?_⟩
      intro a _ eq; have h := congrArg Fin.val eq; dsimp [pick,back,lo] at h; omega
    · refine ⟨decide_eq_true (Or.inr (Or.inr (Or.inl ⟨u.isLt,rfl⟩))),Or.inr ?_⟩
      intro a _ eq; have h := congrArg Fin.val eq; dsimp [pick,back] at h; omega
    · refine ⟨decide_eq_true (Or.inr (Or.inr (Or.inr ⟨l.val,rfl,Or.inl rfl⟩))),Or.inr ?_⟩
      intro a ha eq
      have h : a=G.left l := Fin.ext (by simpa [pick] using congrArg Fin.val eq)
      exact l.property (h ▸ ha)
    · refine ⟨decide_eq_true (Or.inr (Or.inr (Or.inr ⟨r.val,rfl,Or.inr rfl⟩))),Or.inr ?_⟩
      intro a ha eq
      have h : a=G.right r := Fin.ext (by simpa [pick] using congrArg Fin.val eq)
      exact r.property (h ▸ ha)

private theorem distinct_cells (G : Input n m) (S : Finset (Fin n)) (loopless : ∀ e, G.left e ≠ G.right e) :
    Function.Injective (cell G S) := by
  rintro (a|a|a|a|a) (b|b|b|b|b) eq <;>
    simp [cell,back,pick,sink,lo,hi,Fin.ext_iff,Subtype.ext_iff] at eq ⊢ <;>
    first | solve | omega | grind [Fin.ext_iff,Subtype.ext_iff]

private theorem edge_count (G : Input n m) (S : Finset (Fin n)) (loopless : ∀ e, G.left e ≠ G.right e) :
    (cells (residual G S)).length = (2*n+m) + (n-1) + n +
      (univ.filter (fun e => G.left e∉S)).card + (univ.filter (fun e => G.right e∉S)).card := by
  have eq : (cells (residual G S)).toFinset = univ.image (cell G S) := by
    ext ⟨i,j⟩
    simp [mem_cells,occurs]
  rw [← List.toFinset_card_of_nodup (ExactOneMatchingChordCode.nodup _),eq,
    card_image_of_injective _ (distinct_cells G S loopless)]
  simp [Labels,Index,Fintype.card_sum,Fintype.card_subtype,Nat.add_assoc]

private def side : Vertex (2*n+m) → Index n m := Sum.elim id id

private theorem isolated (G : Input n m) (S : Finset (Fin n)) (e : Fin m)
    (hl : G.left e∈S) (hr : G.right e∈S) (x y : Vertex (2*n+m))
    (eq : ForestChordCode.tag src dst (cells (residual G S)) x =
          ForestChordCode.tag src dst (cells (residual G S)) y) :
    side x=sink e ↔ side y=sink e := by
  have conn := (ForestChordCode.components src dst _ x y).mp eq
  clear eq
  induction conn with
  | rel x y edge =>
    obtain ⟨⟨i,j⟩,h,rfl,rfl⟩ := edge
    obtain ⟨z,eq⟩ := (occurs G S i j).mp ((mem_cells ..).mp h)
    change i=sink e ↔ j=sink e
    rcases z with i|a|u|l|r <;> simp only [cell,Prod.mk.injEq] at eq <;> obtain ⟨rfl,rfl⟩ := eq
    · rfl
    · simp only [Fin.ext_iff,back,sink,lo,hi]; omega
    · simp only [Fin.ext_iff,back,pick,sink]; omega
    · have ne : l.val≠e := by rintro eq; exact l.property (eq ▸ hl)
      simp only [Fin.ext_iff,pick,sink] at ne ⊢
      omega
    · have ne : r.val≠e := by rintro eq; exact r.property (eq ▸ hr)
      simp only [Fin.ext_iff,pick,sink] at ne ⊢
      omega
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

private theorem index_cases (i : Index n m) :
    (∃ u : Fin n, i=back u) ∨ (∃ u : Fin n, i=pick u) ∨ ∃ e : Fin m, i=sink e := by
  by_cases a : i.val < n
  · exact Or.inl ⟨⟨i.val,a⟩,rfl⟩
  by_cases b : i.val < 2*n
  · exact Or.inr (Or.inl ⟨⟨i.val-n,by omega⟩,Fin.ext (by dsimp [pick]; omega)⟩)
  · exact Or.inr (Or.inr ⟨⟨i.val-2*n,by omega⟩,Fin.ext (by dsimp [sink]; omega)⟩)

private theorem component_count (G : Input n m) (S : Finset (Fin n)) (hn : 0 < n) :
    (ForestChordCode.roots src dst (cells (residual G S))).card = 1+internal G S := by
  let tag := ForestChordCode.tag src dst (cells (residual G S))
  let row (i : Index n m) := tag (.inl i)
  let col (j : Index n m) := tag (.inr j)
  have link (z : Labels G S) : row (cell G S z).1=col (cell G S z).2 := by
    apply (ForestChordCode.components src dst _ _ _).mpr
    exact .rel _ _ ⟨cell G S z,(mem_cells ..).mpr ((occurs G S _ _).mpr ⟨z,rfl⟩),rfl,rfl⟩
  have diag (i : Index n m) : row i=col i := link (.inl i)
  have join (z : Labels G S) : row (cell G S z).1=row (cell G S z).2 := (link z).trans (diag _).symm
  let zero : Fin n := ⟨0,hn⟩
  let base := row (back zero)
  have backbone (i : ℕ) (hi' : i < n) : row (back ⟨i,hi'⟩)=base := by
    induction i with
    | zero => rfl
    | succ j ih =>
      let z : Fin (n-1) := ⟨j,by omega⟩
      exact (join (.inr (.inl z))).symm.trans (ih (by omega))
  have selectedRow (u : Fin n) : row (pick u)=base :=
    (join (.inr (.inr (.inl u)))).symm.trans (backbone u.val u.isLt)
  let hidden := univ.filter (fun e => G.left e∈S ∧ G.right e∈S)
  let mark (e : Fin m) := row (sink e)
  let reps := insert base (hidden.image mark)
  have cover (i : Index n m) : row i∈reps := by
    rcases index_cases i with ⟨u,rfl⟩|⟨u,rfl⟩|⟨e,rfl⟩
    · rw [backbone u.val u.isLt]; exact mem_insert_self ..
    · rw [selectedRow]; exact mem_insert_self ..
    · by_cases h : G.left e∈S ∧ G.right e∈S
      · exact mem_insert_of_mem (mem_image_of_mem mark (mem_filter.mpr ⟨mem_univ _,h⟩))
      · have eq : mark e=base := by
          by_cases l : G.left e∈S
          · have r := fun (r : G.right e∈S) => h ⟨l,r⟩
            exact (join (.inr (.inr (.inr (.inr ⟨e,r⟩))))).symm.trans (selectedRow _)
          · exact (join (.inr (.inr (.inr (.inl ⟨e,l⟩))))).symm.trans (selectedRow _)
        change mark e∈reps
        rw [eq]
        exact mem_insert_self ..
  have which : ForestChordCode.roots src dst (cells (residual G S)) = reps := by
    ext v
    constructor
    · rintro hv
      obtain ⟨(i|i),_,rfl⟩ := mem_image.mp hv
      · exact cover i
      · change col i∈reps
        rw [← diag]
        exact cover i
    · intro hv
      rcases mem_insert.mp hv with rfl|him
      · exact mem_image_of_mem tag (mem_univ (Sum.inl (back zero)))
      · obtain ⟨e,_,rfl⟩ := mem_image.mp him
        exact mem_image_of_mem tag (mem_univ (Sum.inl (sink e)))
  have inject : Set.InjOn mark hidden := by
    intro e he f _ eq
    obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
    have atSink := (isolated G S e hl hr (.inl (sink e)) (.inl (sink f)) eq).mp rfl
    simpa [side,sink,Fin.ext_iff] using atSink.symm
  have fresh : base∉hidden.image mark := by
    intro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
    have impossible := (isolated G S e hl hr (.inl (sink e)) (.inl (back zero)) eq).mp rfl
    have hval := congrArg Fin.val impossible
    dsimp [side,sink,back,zero] at hval
    omega
  rw [which,show reps=insert base (hidden.image mark) from rfl,card_insert_of_notMem fresh,
    card_image_of_injOn inject,Nat.add_comm]
  rfl

private theorem endpoint_balance (G : Input n m) (S : Finset (Fin n)) :
    (univ.filter (fun e => G.left e∉S)).card + (univ.filter (fun e => G.right e∉S)).card +
      internal G S = m + surviving G S := by
  have each (e : Fin m) :
      (if G.left e∉S then 1 else 0 : ℕ) + (if G.right e∉S then 1 else 0 : ℕ) +
      (if G.left e∈S ∧ G.right e∈S then 1 else 0 : ℕ) =
      1 + (if G.left e∉S ∧ G.right e∉S then 1 else 0 : ℕ) := by
    by_cases l : G.left e∈S <;> by_cases r : G.right e∈S <;> simp [l,r]
  have eq := sum_congr (s₁:=univ) rfl (fun e _ => each e)
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,internal,surviving,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] using eq

/-- No regularity assumption is needed. Parallel input edges occupy separate sink positions. -/
theorem residual_rank (G : Input n m) (loopless : ∀ e, G.left e ≠ G.right e) (S : Finset (Fin n)) :
    rank (graph (mask G) (Equiv.refl _) (selected S))=surviving G S := by
  by_cases hn : 0 < n
  · have eq := rank_eq (residual G S)
    rw [edge_count G S loopless,component_count G S hn] at eq
    have balance := endpoint_balance G S
    change rank (residual G S)=surviving G S
    omega
  · obtain rfl : n=0 := by omega
    obtain rfl : m=0 := by
      by_contra hm
      exact Fin.elim0 (G.left ⟨0,by omega⟩)
    rfl

/-- For the constructed raw table the executable threshold test decides size-k independence. -/
theorem cubic_threshold (G : Input n m) (k : ℕ) (hk : k ≤ m)
    (cubic : ∀ i, (univ.filter (touches G i)).card=3)
    (loopless : ∀ e, G.left e ≠ G.right e) :
    check (mask G) (Equiv.refl _) k (2^(m-k))=true ↔
      ∃ S : Finset (Fin n), S.card=k ∧ independent G S :=
  threshold G k hk cubic loopless (residual_rank G loopless)

end D5.S3.Geometry.AngularReadouts.ExactOneIncidenceRank
