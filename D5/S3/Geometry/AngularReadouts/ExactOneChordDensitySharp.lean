/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordDensitySharp
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordDensitySharp
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Diagonal cells together with one complete row and column allow exactly the transpositions of their common index, including the identity. The degree bound is sharp at every positive degree. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordDensity

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordDensitySharp
open ExactOneMatchingSupport ExactOneMatchingEdges ExactOneMatchingChordCode ExactOneChordParity
set_option autoImplicit false
variable {n : ℕ}

def mask (a : Fin n) : Edges n := fun i j => decide (i=j ∨ i=a ∨ j=a)

theorem swap_supported (a k : Fin n) : Supported (mask a) (Equiv.swap a k) := by
  intro j
  by_cases ha : j=a
  · simp [mask,ha]
  by_cases hk : j=k
  · simp [mask,hk]
  simp [mask,Equiv.swap_apply_of_ne_of_ne ha hk]

/-- The row chosen in the distinguished column determines the entire matching. -/
def matchEquiv (a : Fin n) : {q : Equiv.Perm (Fin n) // Supported (mask a) q} ≃ Fin n where
  toFun q := q.val a
  invFun k := ⟨Equiv.swap a k,swap_supported a k⟩
  right_inv k := Equiv.swap_apply_left a k
  left_inv q := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    have edge (t : Fin n) : q.val t=t ∨ q.val t=a ∨ t=a := of_decide_eq_true (q.property t)
    have back : q.val (q.val a)=a := by
      rcases edge (q.val a) with h|h|h
      · exact h.trans (q.val.injective h)
      · exact h
      · rw [h,h]
    by_cases ha : j=a
    · subst j; exact Equiv.swap_apply_left _ _
    by_cases hk : j=q.val a
    · subst j; rw [Equiv.swap_apply_right,back]
    rw [Equiv.swap_apply_of_ne_of_ne ha hk]
    rcases edge j with h|h|h
    · exact h.symm
    · exact False.elim (hk (q.val.injective (h.trans back.symm)))
    · exact False.elim (ha h)

theorem count (a : Fin n) : Nat.card {q : Equiv.Perm (Fin n) // Supported (mask a) q}=n := by
  simpa using Nat.card_congr (matchEquiv a)

theorem prune_mask (a : Fin n) : prune (mask a) (Equiv.refl _)=mask a := by
  have base : Supported (mask a) (Equiv.refl _) := by intro j; simp [mask]
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [prune_iff _ _ base]
  constructor
  · rintro ⟨q,h,rfl⟩
    exact h j
  · intro h
    rcases of_decide_eq_true h with eq|eq|eq
    · subst i; exact ⟨_,base,rfl⟩
    · subst i; exact ⟨_,swap_supported a j,Equiv.swap_apply_right a j⟩
    · subst j; exact ⟨_,swap_supported a i,Equiv.swap_apply_left a i⟩

private theorem size (a : Fin n) : (cells (mask a)).length=n+(n-1)+(n-1) := by
  classical
  let U := (Finset.univ : Finset (Fin n))
  let D := U.image (fun j => (j,j))
  let R := (U.erase a).image (fun j => (a,j))
  let C := (U.erase a).image (fun i => (i,a))
  have parts : (cells (mask a)).toFinset=D ∪ R ∪ C := by
    ext ⟨i,j⟩
    simp [D,R,C,U,mem_cells,mask]
    grind
  have dr : Disjoint D R := by
    apply Finset.disjoint_left.mpr
    simp [D,R,U]
    grind
  have dc : Disjoint (D ∪ R) C := by
    apply Finset.disjoint_left.mpr
    simp [D,R,C,U]
    grind
  have diag : Function.Injective (fun j : Fin n => (j,j)) := fun _ _ eq => congrArg Prod.fst eq
  have row : Function.Injective (fun j : Fin n => (a,j)) := fun _ _ eq => congrArg Prod.snd eq
  have col : Function.Injective (fun i : Fin n => (i,a)) := fun _ _ eq => congrArg Prod.fst eq
  rw [←List.toFinset_card_of_nodup (nodup _),parts,Finset.card_union_of_disjoint dc,Finset.card_union_of_disjoint dr]
  simp [D,R,C,U,Finset.card_image_of_injective _ diag,Finset.card_image_of_injective _ row,Finset.card_image_of_injective _ col]

/-- There is one connected component and each additional diagonal index adds one cycle. -/
theorem cycle_rank (a : Fin n) : rank (mask a)=n-1 := by
  classical
  let es := cells (mask a)
  let tag := ForestChordCode.tag src dst es
  have link (i j : Fin n) (ok : mask a i j=true) : tag (.inl i)=tag (.inr j) :=
    (ForestChordCode.components src dst es _ _).mpr (.rel _ _ ⟨(i,j),(mem_cells _ _).mpr ok,rfl,rfl⟩)
  have same (v : Vertex n) : tag v=tag (.inl a) := by
    cases v with
    | inl i => exact (link i a (by simp [mask])).trans (link a a (by simp [mask])).symm
    | inr j => exact (link a j (by simp [mask])).symm
  have one : (ForestChordCode.roots src dst es).card=1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨tag (.inl a),?_⟩
    ext x
    simp only [ForestChordCode.roots,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun ⟨v,h⟩ => h ▸ same v,fun h => ⟨.inl a,h.symm⟩⟩
  have formula := rank_eq (mask a)
  change (ForestChordCode.roots src dst (cells (mask a))).card=1 at one
  rw [size,one] at formula
  have := a.isLt
  omega

theorem hub_degree (a : Fin n) : (ExactOneChordParity.star (mask a) (.inl a)).card=n := by
  have eq : ExactOneChordParity.star (mask a) (.inl a)=Finset.univ.image (fun j : Fin n => (a,j)) := by
    ext ⟨i,j⟩
    simp [ExactOneChordParity.star,mem_cells,mask,incident,src,dst]
    grind
  rw [eq,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

/-- The pruned vertex bound attains equality at each positive degree. -/
theorem sharp (a : Fin n) :
    let E := mask a
    let H := prune E (Equiv.refl _)
    let d := (ExactOneChordParity.star H (.inl a)).card
    d=n ∧ Nat.card {q : Equiv.Perm (Fin n) // Supported E q}*2^(d-1)=d*2^rank H := by
  dsimp only
  rw [prune_mask,hub_degree,count,cycle_rank]
  exact ⟨rfl,rfl⟩


theorem order_three :
    let E := mask (0 : Fin 3)
    let H := prune E (Equiv.refl _)
    Nat.card {q : Equiv.Perm (Fin 3) // Supported E q}=3 ∧
      rank H=2 ∧ (ExactOneChordParity.star H (.inl 0)).card=3 ∧
      (ExactOneChordParity.star H (.inr 0)).card=3 := by
  exact ⟨count _,by decide,by decide,by decide⟩

end D5.S3.Geometry.AngularReadouts.ExactOneChordDensitySharp
