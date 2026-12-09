/- GID: D5/S3/Geometry/AngularReadouts/ExactOneDisjointCells
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneDisjointCells
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive exact-one formulas reduce parsimoniously to unit-slab coordinates. Added windows use only row marks and their logical cells are pairwise distinct. -/
import D5.S3.Geometry.AngularReadouts.ExactOneFourCellBlocks
import D5.S3.Geometry.AngularReadouts.ExactOneOccurrenceChains
import D5.S3.Geometry.AngularReadouts.SlabRookPairedMarks

namespace D5.S3.Geometry.AngularReadouts.ExactOneDisjointCells
open ExactOneFourCellBlocks ExactOneOccurrenceChains SlabRookSelectionLinks
open ExactOneRookBlocks (Formula Satisfies varMap)
open SlabRookMaskedCoordinates SlabRookIncidences BlueprintRayAddress
set_option autoImplicit false

def order (v m : ℕ) := v * 2 + m * 4

def pack (v m : ℕ) : Board v m ≃ Fin (order v m) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def varCell {v : ℕ} (m : ℕ) (x : Fin v) : Cell (order v m) :=
  let i := pack v m (.inl (x,0))
  (i,i)

def clause (v : ℕ) {m : ℕ} (o : Occ m) (b : Bool) : Cell (order v m) :=
  let s := socket b o.2
  (pack v m (.inr (o.1,s.1)),pack v m (.inr (o.1,s.2)))

def source {v m : ℕ} : Vertex v m → Cell (order v m)
  | .inl x => varCell m x
  | .inr o => clause v o true

def links {v m : ℕ} (F : Formula v m) : List (Link (order v m)) :=
  (chains F).map fun l => (source l.1,clause v l.2 false)

private theorem clause_inj {v m : ℕ} {o p : Occ m} {b d : Bool}
    (h : clause v o b = clause v p d) : o=p ∧ b=d := by
  have rows := Sum.inr.inj ((pack v m).injective (congrArg Prod.fst h))
  have cols := Sum.inr.inj ((pack v m).injective (congrArg Prod.snd h))
  have same := socket_unique b o.2 d p.2 (Prod.ext (Prod.mk.inj rows).2 (Prod.mk.inj cols).2)
  exact ⟨Prod.ext (Prod.mk.inj rows).1 same.2,same.1⟩

private theorem variable_ne_clause {v m : ℕ} (x : Fin v) (o : Occ m) (b : Bool) :
    varCell m x ≠ clause v o b :=
  fun h => Sum.inl_ne_inr ((pack v m).injective (congrArg Prod.fst h))

private theorem source_inj {v m : ℕ} : Function.Injective (source (v:=v) (m:=m)) := by
  rintro (x|o) (y|p) eq
  · exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj ((pack v m).injective (congrArg Prod.fst eq))))
  · exact False.elim (variable_ne_clause x p true eq)
  · exact False.elim (variable_ne_clause y o true eq.symm)
  · exact congrArg Sum.inr (clause_inj eq).1

def cells {k : ℕ} (L : List (Link k)) := L.flatMap fun l => [l.1,l.2]

theorem no_cell_reuse {v m : ℕ} (F : Formula v m) : (cells (links F)).Nodup := by
  have perm {k : ℕ} (L : List (Link k)) : (cells L).Perm (L.map Prod.fst ++ L.map Prod.snd) := by
    induction L with
    | nil => exact .nil
    | cons l ls ih => exact ((ih.cons l.2).trans List.perm_middle.symm).cons l.1
  apply (perm _).nodup_iff.mpr
  have dst : Function.Injective (fun o : Occ m => clause v o false) := fun _ _ h => (clause_inj h).1
  have nd := endpoints F
  apply List.nodup_append.mpr
  refine ⟨by simpa [links,Function.comp_def] using nd.1.map source_inj,
    by simpa [links,Function.comp_def] using nd.2.map dst,?_⟩
  intro a ha b hb eq
  simp only [links,List.map_map,Function.comp_def,List.mem_map] at ha hb
  obtain ⟨l,_,rfl⟩ := ha
  obtain ⟨p,_,rfl⟩ := hb
  cases h : l.1 with
  | inl x => rw [h] at eq; exact variable_ne_clause x p.2 false eq
  | inr o => rw [h] at eq; exact Bool.noConfusion (clause_inj (b:=true) (d:=false) eq).2

theorem no_endpoint_reuse {v m : ℕ} (F : Formula v m) :
    (SlabRookPairedMarks.ends ((links F).map window)).Nodup := by
  have inj {k : ℕ} : Function.Injective (markPos (k:=k)) := by
    intro u w h
    apply (SlabRookPairedMarks.port_inj (s:=0) (t:=0) ?_).1
    simpa only [SlabRookPairedMarks.port,SlabRookFrameLabels.pos_val,markPos,Fin.val_zero,Fin.val_one] using h
  have perm {k : ℕ} (L : List (Link k)) :
      (SlabRookPairedMarks.ends (L.map window)).Perm ((cells L).map markPos) := by
    induction L with
    | nil => exact .nil
    | cons l ls ih =>
      let a := markPos l.1
      let b := markPos l.2
      change (min a b :: max a b :: _).Perm (a :: b :: _)
      by_cases h : a ≤ b
      · rw [min_eq_left h,max_eq_right h]
        exact (ih.cons b).cons a
      · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]
        exact (List.Perm.swap _ _ _).trans ((ih.cons b).cons a)
  exact (perm _).nodup_iff.mpr ((no_cell_reuse F).map inj)

def matrix (v m : ℕ) (i j : Fin (order v m)) :=
  adjacent ((pack v m).symm i) ((pack v m).symm j)

def convertPerm (v m : ℕ) : Equiv.Perm (Board v m) ≃ Equiv.Perm (Fin (order v m)) :=
  (pack v m).permCongr.trans (Equiv.symmEquiv _ _)

private theorem occupied {v m : ℕ} (π : Equiv.Perm (Board v m)) (u w : Board v m) :
    pack v m u = convertPerm v m π (pack v m w) ↔ π u=w := by
  change _=((pack v m).permCongr π).symm _ ↔ _
  rw [Equiv.eq_symm_apply]
  simp

private theorem edges {v m : ℕ} (π : Equiv.Perm (Board v m)) :
    (∀ u, adjacent u (π u)=true) ↔ ∀ j, matrix v m (convertPerm v m π j) j=true := by
  constructor
  · intro h j
    obtain ⟨w,rfl⟩ := (pack v m).surjective j
    have eq := (occupied π (π.symm w) w).mpr (π.apply_symm_apply w)
    simpa [matrix,←eq] using h (π.symm w)
  · intro h u
    have eq := (occupied π u (π u)).mpr rfl
    simpa [matrix,←eq] using h (pack v m (π u))

def occupiedCell {k : ℕ} (σ : Equiv.Perm (Fin k)) (u : Cell k) := u.1 = σ u.2

theorem read_variable {v m : ℕ} (z : Choices v m) (x : Fin v) :
    occupiedCell (convertPerm v m (assemble z)) (varCell m x) ↔ z.1 x=true := by
  unfold occupiedCell varCell
  rw [occupied]
  change Sum.inl (β:=Fin m × Fin 4) (x,varMap (z.1 x) 0)=.inl (x,0) ↔ _
  simp only [Sum.inl.injEq,Prod.mk.injEq,true_and]
  exact (by decide : ∀ b, varMap b 0=0 ↔ b=true) _

theorem read_clause {v m : ℕ} (z : Choices v m) (o : Occ m) (b : Bool) :
    occupiedCell (convertPerm v m (assemble z)) (clause v o b) ↔ z.2 o.1=o.2 := by
  unfold occupiedCell clause
  rw [occupied]
  change Sum.inr (α:=Fin v × Fin 2) (o.1,permRow (z.2 o.1) (socket b o.2).1)=.inr (o.1,_) ↔ _
  simp only [Sum.inr.injEq,Prod.mk.injEq,true_and,socket_read]

private def truth {v m : ℕ} (z : Choices v m) : Vertex v m → Prop
  | .inl x => z.1 x=true
  | .inr o => z.2 o.1=o.2

theorem agrees_iff {v m : ℕ} (F : Formula v m) (z : Choices v m) :
    Agrees (links F) (convertPerm v m (assemble z)) ↔ Consistent F z := by
  have src (u : Vertex v m) : occupiedCell (convertPerm v m (assemble z)) (source u) ↔ truth z u := by
    cases u with
    | inl x => exact read_variable z x
    | inr o => exact read_clause z o true
  simp only [Agrees,links,List.forall_mem_map]
  change (∀ l∈chains F, occupiedCell _ (source l.1) ↔ occupiedCell _ (clause v l.2 false)) ↔ _
  simp_rw [src,read_clause]
  exact chain_iff F (truth z)

def Instance {v m : ℕ} (F : Formula v m) (p : Ray) := Linked (matrix v m) (links F) p

noncomputable def coordinates {v m : ℕ} (F : Formula v m) :
    {z // Consistent F z} ≃ {p // Instance F p} :=
  Equiv.ofBijective (fun z => ⟨point (convertPerm v m (assemble z.val)),
    (linked_iff ..).mpr ⟨_,rfl,(edges _).mp (legal z.val),(agrees_iff F _).mpr z.property⟩⟩) (by
    constructor
    · intro z w eq
      exact Subtype.ext (assemble_inj ((convertPerm v m).injective (injective _ (congrArg Subtype.val eq))))
    · rintro ⟨p,h⟩
      obtain ⟨σ,eq,ed,ag⟩ := (linked_iff ..).mp h
      obtain ⟨π,rfl⟩ := (convertPerm v m).surjective σ
      obtain ⟨z,rfl⟩ := classify π ((edges π).mpr ed)
      exact ⟨⟨z,(agrees_iff F z).mp ag⟩,Subtype.ext eq⟩)

noncomputable def reduction {v m : ℕ} (F : Formula v m) :
    {a // Satisfies F a} ≃ {p // Instance F p} := (satisfyingChoices F).trans (coordinates F)

theorem count {v m : ℕ} (F : Formula v m) :
    Nat.card {p // Instance F p} = Nat.card {a // Satisfies F a} := Nat.card_congr (reduction F).symm

theorem decision {v m : ℕ} (F : Formula v m) : (∃ a, Satisfies F a) ↔ ∃ p, Instance F p := by
  simpa only [nonempty_subtype] using (reduction F).nonempty_congr

theorem resources {v m : ℕ} (F : Formula v m) :
    let k := order v m
    frames k=18*k*k+3 ∧ (windows k++(links F).map window).length =
      11*(k*k)+2*(k*(k-1))+3+3*m := by
  refine ⟨rfl,?_⟩
  simp [links,length_chains,SlabRookIncidences.resources,Nat.mul_comm]

end D5.S3.Geometry.AngularReadouts.ExactOneDisjointCells
