/- GID: D5/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/TetrahedralMixedFlagRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact mixed-flag multirank coordinate palettes and arbitrary complex orthogonal dimension on the actual full tetrahedral flag graph. -/
import D5.S3.Combinatorics.Probability.Topology.TetrahedralIcosahedralRank
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix
namespace D5.S3.Combinatorics.Probability.Topology.TetrahedralMixedFlagRank
open D5.S3.Combinatorics.Probability.Topology.TetrahedralIcosahedralRank
noncomputable section
set_option autoImplicit false

def posIndex (i : Fin 12) : Fin 24 := ⟨i.val,by omega⟩
def negIndex (i : Fin 12) : Fin 24 := ⟨12+i.val,by omega⟩

/-- Full literal 24 flag labels, with the outgoing and incoming edges.
The first half is the protected positive endpoint indexing. -/
def fullCorners (h : Fin 24) : Fin 4 × Fin 4 × Fin 4 :=
  if he : h.val<12 then corners ⟨h.val,he⟩ else
    let c := corners ⟨h.val-12,by omega⟩
    (c.1,c.2.2,c.2.1)

def fullVertex (h : Fin 24) : Fin 4 := (fullCorners h).1
def fullEdge (h : Fin 24) : Finset (Fin 4) := {(fullCorners h).1,(fullCorners h).2.1}
def fullFace (h : Fin 24) : Finset (Fin 4) := {(fullCorners h).1,(fullCorners h).2.1,(fullCorners h).2.2}

def fullConflict (h k : Fin 24) : Prop :=
  h≠k ∧ (fullVertex h=fullVertex k ∨ fullEdge h=fullEdge k ∨ fullFace h=fullFace k)

private instance fullConflictDecidable (h k : Fin 24) : Decidable (fullConflict h k) := by
  unfold fullConflict
  infer_instance

theorem positive_conflict_iff (i j : Fin 12) :
    fullConflict (posIndex i) (posIndex j) ↔ conflict i j := by
  revert i j
  decide

/-- Actual tetrahedron vertex transposition (0 1), hence orientation reversal. -/
def reflectIndex : Fin 24 → Fin 24 :=
  ![13,12,14,17,16,15,21,23,22,18,20,19,1,0,2,5,4,3,9,11,10,6,8,7]

theorem reflect_involution (h : Fin 24) : reflectIndex (reflectIndex h)=h := by revert h; decide

theorem reflect_sign (h : Fin 24) : (reflectIndex h).val<12 ↔ ¬h.val<12 := by
  revert h
  decide

theorem reflect_conflict (h k : Fin 24) :
    fullConflict (reflectIndex h) (reflectIndex k) ↔ fullConflict h k := by
  revert h k
  decide

/-- All coordinate slots assigned to one flag, with the specified two
orientation multiplicities. -/
def PaletteValid (p q D : ℕ) (C : Fin 24 → Finset ℕ) : Prop :=
  (∀ h,(C h).card = if h.val<12 then p else q) ∧
  (∀ h,C h ⊆ Finset.range D) ∧
  (∀ h k,fullConflict h k → Disjoint (C h) (C k))

private instance paletteDecidable (p q D : ℕ) (C : Fin 24→Finset ℕ) :
    Decidable (PaletteValid p q D C) := by
  unfold PaletteValid
  infer_instance

def palette10 : Fin 24→Finset ℕ :=
  ![{0},{1},{2},{1},{3},{2},{3},{0},{2},{0},{1},{3},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅]
def palette11 : Fin 24→Finset ℕ :=
  ![{0},{2},{4},{4},{3},{1},{3},{1},{2},{0},{5},{3},{1},{3},{5},{2},{0},{5},{5},{0},{4},{4},{1},{2}]
def palette21 : Fin 24→Finset ℕ :=
  ![{7,8},{4,6},{2,3},{3,6},{4,8},{1,5},{0,1},{5,8},{2,7},{2,3},{1,6},{0,7},
    {5},{0},{1},{2},{0},{7},{4},{6},{3},{8},{5},{4}]
def palette31 : Fin 24→Finset ℕ :=
  ![{1,2,10},{7,8,9},{3,5,11},{7,9,11},{0,1,8},{4,5,6},{0,6,8},{1,9,10},{2,3,4},
    {3,10,11},{5,6,7},{0,2,4},{4},{0},{6},{3},{10},{2},{5},{7},{11},{1},{9},{8}]

theorem palette10_valid : PaletteValid 1 0 4 palette10 := by decide
theorem palette11_valid : PaletteValid 1 1 6 palette11 := by decide
theorem palette21_valid : PaletteValid 2 1 9 palette21 := by decide
theorem palette31_valid : PaletteValid 3 1 12 palette31 := by decide

/-- Joining independent coordinate palettes in disjoint intervals. -/
def joinPalette (D : ℕ) (C E : Fin 24→Finset ℕ) : Fin 24→Finset ℕ :=
  fun h => C h ∪ (E h).image (fun c=>D+c)

theorem palette_join {p q D p' q' D' : ℕ} {C E : Fin 24→Finset ℕ}
    (hC : PaletteValid p q D C) (hE : PaletteValid p' q' D' E) :
    PaletteValid (p+p') (q+q') (D+D') (joinPalette D C E) := by
  have hcros (i j : Fin 24) : Disjoint (C i) ((E j).image (fun c=>D+c)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    have h := Finset.mem_range.mp (hC.2.1 i hx)
    omega
  have hshift : Function.Injective (fun c : ℕ=>D+c) := by intro x y h; change D+x=D+y at h; omega
  refine ⟨?_,?_,?_⟩
  · intro h
    unfold joinPalette
    rw [Finset.card_union_of_disjoint (hcros h h),Finset.card_image_of_injective _ hshift,
      hC.1 h,hE.1 h]
    split <;> simp
  · intro h x hx
    unfold joinPalette at hx
    rcases Finset.mem_union.mp hx with hc|he
    · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hC.2.1 h hc); omega)
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hE.2.1 h hc); omega)
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hi hj
    unfold joinPalette at hi hj
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · exact (Finset.disjoint_left.mp (hC.2.2 i j hij)) hi hj
    · exact (Finset.disjoint_left.mp (hcros i j)) hi hj
    · exact (Finset.disjoint_left.mp (hcros j i)) hj hi
    · obtain ⟨a,ha,hae⟩ := Finset.mem_image.mp hi
      obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp hj
      have hab : a=b := hshift (hae.trans hbe.symm)
      rw [←hab] at hb
      exact (Finset.disjoint_left.mp (hE.2.2 i j hij)) ha hb

theorem palette_swap {p q D : ℕ} {C : Fin 24→Finset ℕ}
    (hC : PaletteValid p q D C) :
    PaletteValid q p D (fun h=>C (reflectIndex h)) := by
  refine ⟨?_,fun h=>hC.2.1 (reflectIndex h),?_⟩
  · intro h
    rw [hC.1]
    by_cases he : h.val<12
    · have hn : ¬ (reflectIndex h).val<12 := fun hh=>(reflect_sign h).1 hh he
      simp [he,hn]
    · have hp := (reflect_sign h).2 he
      simp [he,hp]
  · intro h k hc
    exact hC.2.2 _ _ ((reflect_conflict h k).2 hc)

theorem palette_repeat {p q D : ℕ} {C : Fin 24→Finset ℕ}
    (hC : PaletteValid p q D C) (t : ℕ) :
    ∃ E : Fin 24→Finset ℕ, PaletteValid (t*p) (t*q) (t*D) E := by
  induction t with
  | zero =>
    refine ⟨fun _=>∅,?_⟩
    unfold PaletteValid
    simp
  | succ t ih =>
    obtain ⟨E,hE⟩ := ih
    refine ⟨joinPalette (t*D) E C,?_⟩
    simpa [Nat.succ_mul] using palette_join hE hC

/-- Exact upper multicoloring dimension formula, in all natural multiplicities,
using the four finite primitive charts and disjoint interval sums. -/
theorem exact_palette_upper (p q : ℕ) :
    ∃ C : Fin 24→Finset ℕ, PaletteValid p q (max (max (4*p) (4*q)) (3*(p+q))) C := by
  suffices hp : ∀ a b : ℕ, b≤a →
      ∃ C : Fin 24→Finset ℕ, PaletteValid a b (max (max (4*a) (4*b)) (3*(a+b))) C by
    by_cases h : q≤p
    · exact hp p q h
    · obtain ⟨C,hC⟩ := hp q p (by omega)
      exact ⟨fun h=>C (reflectIndex h),by simpa [max_comm,Nat.add_comm] using palette_swap hC⟩
  intro a b hab
  by_cases h : 3*b≤a
  · obtain ⟨C,hC⟩ := palette_repeat palette31_valid b
    obtain ⟨E,hE⟩ := palette_repeat palette10_valid (a-3*b)
    refine ⟨joinPalette (b*12) C E,?_⟩
    have hj := palette_join hC hE
    have ha : b*3+(a-3*b)*1=a := by omega
    have hb : b*1+(a-3*b)*0=b := by omega
    have hD : b*12+(a-3*b)*4 = max (max (4*a) (4*b)) (3*(a+b)) := by omega
    rw [ha,hb,hD] at hj
    exact hj
  · let t := (a-b)/2
    let u := (a-b)%2
    let v := b-t-u
    have htu : t+u≤b := by dsimp [t,u]; omega
    obtain ⟨C,hC⟩ := palette_repeat palette31_valid t
    obtain ⟨E,hE⟩ := palette_repeat palette21_valid u
    obtain ⟨F,hF⟩ := palette_repeat palette11_valid v
    let G := joinPalette (t*12) C E
    refine ⟨joinPalette (t*12+u*9) G F,?_⟩
    have hj := palette_join (palette_join hC hE) hF
    have ha : (t*3+u*2)+v*1=a := by dsimp [t,u,v] at *; omega
    have hb : (t*1+u*1)+v*1=b := by dsimp [v]; omega
    have hD : (t*12+u*9)+v*6 = max (max (4*a) (4*b)) (3*(a+b)) := by dsimp [t,u,v] at *; omega
    rw [ha,hb,hD] at hj
    exact hj

section MixedDimension
variable {I : Type*} [Fintype I] [DecidableEq I] {p q D : ℕ}

/-- The actual two orientation families of rectangular isometries and their
full shared-simplex orthogonality conditions. -/
def MixedFamily (U : Fin 12→Matrix I (Fin p) ℂ) (V : Fin 12→Matrix I (Fin q) ℂ) : Prop :=
  (∀ i,(U i)ᴴ*U i=1) ∧ (∀ i,(V i)ᴴ*V i=1) ∧
    (∀ i j,fullConflict (posIndex i) (posIndex j) → (U i)ᴴ*U j=0) ∧
    (∀ i j,fullConflict (negIndex i) (negIndex j) → (V i)ᴴ*V j=0) ∧
    (∀ i j,fullConflict (posIndex i) (negIndex j) → (U i)ᴴ*V j=0)

def negRelabel : Fin 12→Fin 12 := ![1,0,2,5,4,3,9,11,10,6,8,7]

theorem negative_conflict_relabel (i j : Fin 12) :
    fullConflict (negIndex (negRelabel i)) (negIndex (negRelabel j)) ↔ conflict i j := by
  revert i j
  decide

def face0Index (i : Fin 3) : Fin 12 := ⟨i.val,by omega⟩

theorem pos_face0_conflict (i j : Fin 3) : i≠j →
    fullConflict (posIndex (face0Index i)) (posIndex (face0Index j)) := by
  revert i j
  decide

theorem neg_face0_conflict (i j : Fin 3) : i≠j →
    fullConflict (negIndex (face0Index i)) (negIndex (face0Index j)) := by
  revert i j
  decide

theorem cross_face0_conflict (i j : Fin 3) :
    fullConflict (posIndex (face0Index i)) (negIndex (face0Index j)) := by
  revert i j
  decide

/-- Combine the six actual flag ranges at one face into a single matrix. -/
def faceConcat (U : Fin 12→Matrix I (Fin p) ℂ) (V : Fin 12→Matrix I (Fin q) ℂ) :
    Matrix I (Sum (Fin 3×Fin p) (Fin 3×Fin q)) ℂ :=
  fun k a => match a with
    | Sum.inl ia => U (face0Index ia.1) k ia.2
    | Sum.inr ia => V (face0Index ia.1) k ia.2

omit [DecidableEq I] in
theorem face_concat_isometry (U : Fin 12→Matrix I (Fin p) ℂ)
    (V : Fin 12→Matrix I (Fin q) ℂ) (h : MixedFamily U V) :
    (faceConcat U V)ᴴ*faceConcat U V=1 := by
  ext x y
  rcases x with ⟨i,a⟩|⟨i,a⟩ <;> rcases y with ⟨j,b⟩|⟨j,b⟩
  · change ((U (face0Index i))ᴴ*U (face0Index j)) a b = _
    by_cases he : i=j
    · subst j
      rw [h.1]
      simp [Matrix.one_apply]
    · rw [h.2.2.1 _ _ (pos_face0_conflict i j he)]
      simp [he]
  · change ((U (face0Index i))ᴴ*V (face0Index j)) a b = _
    rw [h.2.2.2.2 _ _ (cross_face0_conflict i j)]
    simp
  · change ((V (face0Index i))ᴴ*U (face0Index j)) a b = _
    have he := congrArg Matrix.conjTranspose (h.2.2.2.2 _ _ (cross_face0_conflict j i))
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at he
    rw [he]
    simp
  · change ((V (face0Index i))ᴴ*V (face0Index j)) a b = _
    by_cases he : i=j
    · subst j
      rw [h.2.1]
      simp [Matrix.one_apply]
    · rw [h.2.2.2.1 _ _ (neg_face0_conflict i j he)]
      simp [he]

omit [DecidableEq I] in
/-- The positive and negative icosahedral graph lower bounds and the full
literal six-flag face clique prove the three sharp dimension inequalities. -/
theorem mixed_dimension_lower (U : Fin 12→Matrix I (Fin p) ℂ)
    (V : Fin 12→Matrix I (Fin q) ℂ) (h : MixedFamily U V) :
    max (max (4*p) (4*q)) (3*(p+q)) ≤ Fintype.card I := by
  have hp := actual_icosahedral_projective_lower U h.1
    (fun i j hc=>h.2.2.1 i j ((positive_conflict_iff i j).2 hc))
  have hq := actual_icosahedral_projective_lower (fun i=>V (negRelabel i))
    (fun i=>h.2.1 _) (fun i j hc=>h.2.2.2.1 _ _ ((negative_conflict_relabel i j).2 hc))
  have hf := congrArg Matrix.rank (face_concat_isometry U V h)
  rw [Matrix.rank_conjTranspose_mul_self,Matrix.rank_one] at hf
  have hb := (faceConcat U V).rank_le_card_height
  rw [hf] at hb
  simp at hb
  omega

/-- Select distinct physical color coordinates from an actual bounded finite
palette of the required cardinality. -/
def colorSlot (S : Finset ℕ) (hc : S.card=p) (hb : S⊆Finset.range D) (a : Fin p) : Fin D :=
  ⟨((S.orderIsoOfFin hc) a).val,Finset.mem_range.mp (hb ((S.orderIsoOfFin hc) a).property)⟩

theorem color_slot_mem (S : Finset ℕ) (hc : S.card=p) (hb : S⊆Finset.range D) (a : Fin p) :
    (colorSlot S hc hb a).val∈S := ((S.orderIsoOfFin hc) a).property

theorem color_slot_injective (S : Finset ℕ) (hc : S.card=p) (hb : S⊆Finset.range D) :
    Function.Injective (colorSlot S hc hb) := by
  intro a b h
  apply (S.orderIsoOfFin hc).injective
  apply Subtype.ext
  exact congrArg Fin.val h

def paletteFrame (S : Finset ℕ) (hc : S.card=p) (hb : S⊆Finset.range D) :
    Matrix (Fin D) (Fin p) ℂ :=
  fun k a=>if k=colorSlot S hc hb a then 1 else 0

theorem palette_frame_isometry (S : Finset ℕ) (hc : S.card=p) (hb : S⊆Finset.range D) :
    (paletteFrame S hc hb)ᴴ*paletteFrame S hc hb=1 := by
  classical
  ext a b
  change (∑ k : Fin D, star (if k=colorSlot S hc hb a then (1:ℂ) else 0)*
    (if k=colorSlot S hc hb b then 1 else 0))=_
  by_cases he : a=b
  · subst b
    rw [Matrix.one_apply_eq,Finset.sum_eq_single (colorSlot S hc hb a)]
    · simp
    · intro k _ h
      simp [h]
    · simp
  · rw [Matrix.one_apply_ne he]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k=colorSlot S hc hb a
    · have hn : k≠colorSlot S hc hb b := fun hh =>
        he (color_slot_injective S hc hb (hk.symm.trans hh))
      rw [ite_eq_left hk,ite_eq_right hn]
      simp
    · rw [ite_eq_right hk]
      simp

theorem disjoint_palette_frames (S T : Finset ℕ)
    (hc : S.card=p) (hb : S⊆Finset.range D)
    (htc : T.card=q) (htb : T⊆Finset.range D) (hd : Disjoint S T) :
    (paletteFrame S hc hb)ᴴ*paletteFrame T htc htb=0 := by
  classical
  ext a b
  change (∑ k : Fin D, star (if k=colorSlot S hc hb a then (1:ℂ) else 0)*
    (if k=colorSlot T htc htb b then 1 else 0))=0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k=colorSlot S hc hb a
  · have hn : k≠colorSlot T htc htb b := by
      intro ht
      apply Finset.disjoint_left.mp hd (color_slot_mem S hc hb a)
      rw [←hk,ht]
      exact color_slot_mem T htc htb b
    rw [ite_eq_left hk,ite_eq_right hn]
    simp
  · rw [ite_eq_right hk]
    simp

/-- The exact upper dimension as actual orthonormal complex columns,
not merely a coloring or a combinatorial slot count. -/
theorem mixed_dimension_upper (p q : ℕ) :
    let D := max (max (4*p) (4*q)) (3*(p+q))
    ∃ (U : Fin 12→Matrix (Fin D) (Fin p) ℂ) (V : Fin 12→Matrix (Fin D) (Fin q) ℂ),
      MixedFamily U V := by
  dsimp only
  obtain ⟨C,hC⟩ := exact_palette_upper p q
  have hp (i : Fin 12) : (C (posIndex i)).card=p := by
    rw [hC.1]
    simp [posIndex,i.isLt]
  have hq (i : Fin 12) : (C (negIndex i)).card=q := by
    rw [hC.1]
    simp [negIndex]
  let U := fun i : Fin 12 => paletteFrame (C (posIndex i)) (hp i) (hC.2.1 (posIndex i))
  let V := fun i : Fin 12 => paletteFrame (C (negIndex i)) (hq i) (hC.2.1 (negIndex i))
  refine ⟨U,V,?_,?_,?_,?_,?_⟩
  · intro i; exact palette_frame_isometry _ _ _
  · intro i; exact palette_frame_isometry _ _ _
  · intro i j h; exact disjoint_palette_frames _ _ _ _ _ _ (hC.2.2 _ _ h)
  · intro i j h; exact disjoint_palette_frames _ _ _ _ _ _ (hC.2.2 _ _ h)
  · intro i j h; exact disjoint_palette_frames _ _ _ _ _ _ (hC.2.2 _ _ h)

end MixedDimension

end
end D5.S3.Combinatorics.Probability.Topology.TetrahedralMixedFlagRank
