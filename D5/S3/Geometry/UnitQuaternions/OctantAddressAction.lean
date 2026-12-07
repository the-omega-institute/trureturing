/- GID: D5/S3/Geometry/UnitQuaternions/OctantAddressAction
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantAddressAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [gid:D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame, gid:D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry]
   utility: none
   digest: Coordinate symmetry acts on the labeled octant mesh and respects pair-groupoid composition exactly at positive even depths. -/

import D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame
import D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.OctantAddressAction

open OctantEdgeSumFrame (Vertex Triangle root split centralChild)
open OctantSlotSymmetry (Digit actSlot rotate reflect evenEncoder evenEncoder_natural
  reverses card_objects_mod_three)

/-- A triangular face with one vertex at each of the three inherited labels. -/
abbrev Face := Fin 3 → Vertex

private def coordinate (v : Vertex) : Fin 3 → Nat := ![v.x,v.y,v.z]

/-- Apply a permutation of the three ambient coordinate axes. -/
def permuteCoordinates (g : Equiv.Perm (Fin 3)) (v : Vertex) : Vertex :=
  ⟨coordinate v (g.symm 0), coordinate v (g.symm 1), coordinate v (g.symm 2)⟩

/-- Apply the same permutation to both the axes and the labels of a face. -/
def permuteFace (g : Equiv.Perm (Fin 3)) (t : Face) : Face :=
  fun i => permuteCoordinates g (t (g.symm i))

private def rootFace : Face := ![root.a,root.b,root.c]

/-- The labeled central child or the labeled child at a chosen corner. -/
def child (t : Face) (d : Digit) : Face :=
  match d with
  | none => fun j => (t (j+1)).add (t (j+2))
  | some i => fun j => if j = i then t i else (t i).add (t j)

private theorem permute_add (g : Equiv.Perm (Fin 3)) (v w : Vertex) :
    permuteCoordinates g (v.add w) = (permuteCoordinates g v).add (permuteCoordinates g w) := by
  have coordinate_add (j : Fin 3) : coordinate (v.add w) j = coordinate v j + coordinate w j := by
    fin_cases j <;> rfl
  simp only [permuteCoordinates, coordinate_add]
  rfl

private theorem vertex_add_comm (v w : Vertex) : v.add w = w.add v := by
  simp only [Vertex.add, Nat.add_comm]

private theorem other_vertices (g : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (g.symm (j+1) = g.symm j + 1 ∧ g.symm (j+2) = g.symm j + 2) ∨
    (g.symm (j+1) = g.symm j + 2 ∧ g.symm (j+2) = g.symm j + 1) := by
  revert g j
  decide +kernel

private theorem child_natural (g : Equiv.Perm (Fin 3)) (t : Face) (d : Digit) :
    child (permuteFace g t) (d.map g) = permuteFace g (child t d) := by
  funext j
  cases d with
  | none =>
    simp only [Option.map_none, child, permuteFace, permute_add]
    rcases other_vertices g j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,vertex_add_comm]
  | some i =>
    simp only [Option.map_some, child, permuteFace]
    by_cases same : j = g i
    · subst j
      simp
    · have different : g.symm j ≠ i := by
        intro eq
        exact same (by rw [← eq, g.apply_symm_apply])
      simp only [same, different, ite_false, Equiv.symm_apply_apply, permute_add]

private theorem root_natural (g : Equiv.Perm (Fin 3)) : permuteFace g rootFace = rootFace := by
  revert g
  decide +kernel

/-- The leaf chart uses the original labels at a corner and transfers each omitted
label to the corresponding midpoint in the central child. -/
def leaf (t : Face) : {n : Nat} → (Fin n → Digit) → Face
  | 0, _ => t
  | n+1, w => leaf (child t (w 0)) (fun i : Fin n => w i.succ)

/-- The labeled geometric face at the specified child address. -/
def octantFace {L : Nat} (w : Fin L → Digit) : Face := leaf rootFace w

private theorem leaf_natural (g : Equiv.Perm (Fin 3)) {L : Nat} (t : Face) (w : Fin L → Digit) :
    leaf (permuteFace g t) (fun j => (w j).map g) = permuteFace g (leaf t w) := by
  induction L generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [leaf, leaf, child_natural]
    exact ih (child t (w 0)) (fun i : Fin n => w i.succ)

/-- Coordinate relabeling of each geometric leaf acts on its depth address letter by letter. -/
theorem mesh_coordinates_natural (g : Equiv.Perm (Fin 3)) {L : Nat} (w : Fin L → Digit) :
    octantFace (fun j => (w j).map g) = permuteFace g (octantFace w) := by
  unfold octantFace
  rw [← leaf_natural, root_natural]

/-- Forget the index function, keeping the chart's labels in order. -/
def asTriangle (t : Face) : Triangle := ⟨t 0,t 1,t 2⟩

/-- Change the starting label by a cyclic shift while preserving the three vertices. -/
def rotateLabels (t : Face) : Face := fun i => t (i+2)

/-- The face charts use exactly the three original corner faces and the original
central face. Only the names of the central face's vertices are cycled. -/
theorem chart_split (t : Face) : split (asTriangle t) =
    [asTriangle (child t (some 0)), asTriangle (child t (some 1)),
     asTriangle (child t (some 2)), asTriangle (rotateLabels (child t none))] := by
  simp [asTriangle, split, centralChild, child, rotateLabels, Fin.reduceAdd, vertex_add_comm]

/-- The cyclic coordinate rotation takes a corner to its cyclic successor. -/
def cyclic : Equiv.Perm (Fin 3) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem rotate_fixed : ∀ d : Digit, rotate d = d → d = none := by
  decide +kernel

private theorem rotate_cube : ∀ d : Digit, rotate (rotate (rotate d)) = d := by
  decide +kernel

private def action (L : Nat) (g : Equiv.Perm (Fin 3)) (w : Fin L → Digit) : Fin L → Digit :=
  fun i => Option.map g (w i)

/-- The endpoint objects for the addresses at the given depth. -/
abbrev Endpoints (L : Nat) := Fin (2^L)

private def allLabels (L : Nat) : Prop :=
  ∃ e : (Fin L → Digit) ≃ (Endpoints L × Endpoints L),
    ∀ g : Equiv.Perm (Fin 3), ∃ p : Equiv.Perm (Endpoints L), ∃ parity : Bool,
      ∀ w, e (action L g w) = actSlot p parity (e w)

private theorem powTwoModThree (L : Nat) : (2^L) % 3 = if L % 2 = 0 then 1 else 2 := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : L % 2 = 0
    · have next : (L+1) % 2 ≠ 0 := by omega
      simp [h,next]
    · have next : (L+1) % 2 = 0 := by omega
      simp [h,next]

private theorem rotate_available_only_even (L : Nat) (positive : 0 < L)
    (e : (Fin L → Digit) ≃ (Endpoints L × Endpoints L))
    (p : Equiv.Perm (Endpoints L)) (b : Bool)
    (he : ∀ w, e (action L cyclic w) = actSlot p b (e w)) :
    L % 2 = 0 := by
  have period (w : Fin L → Digit) :
      action L cyclic (action L cyclic (action L cyclic w)) = w :=
    funext fun i => rotate_cube (w i)
  have induced (pair : Endpoints L × Endpoints L) :
      actSlot p b (actSlot p b (actSlot p b pair)) = pair := by
    obtain ⟨w, rfl⟩ := e.surjective pair
    rw [← he, ← he, ← he, period]
  have orientation : b = false := by
    cases b
    · rfl
    · have identities (x : Endpoints L) : p (p (p x)) = x :=
        congrArg Prod.fst (induced (x,x))
      have posPow : 1 < 2^L := by
        cases L with
        | zero => omega
        | succ k =>
          rw [Nat.pow_succ]
          have := Nat.two_pow_pos k
          omega
      let x : Endpoints L := ⟨0,by omega⟩
      let y : Endpoints L := ⟨1,by omega⟩
      have impossible : (y : Endpoints L) = x := by
        have step := congrArg Prod.fst (induced (x,y))
        change p (p (p y)) = x at step
        rwa [identities] at step
      exact False.elim ((by exact Nat.zero_ne_one.symm : y.val ≠ x.val) (congrArg Fin.val impossible))
  have numeric := card_objects_mod_three (Fin L) (Endpoints L) (fun x => p x) e (by
    intro w
    have atW := he w
    rw [orientation] at atW
    exact atW)
  have one : (2^L)%3 = 1 := by simpa [Nat.ModEq] using numeric
  rw [powTwoModThree] at one
  by_cases h : L%2 = 0
  · exact h
  · simp [h] at one



private theorem odd_impossible (L : Nat) (positive : 0 < L) (yes : allLabels L) :
    L % 2 = 0 := by
  rcases yes with ⟨e, transports⟩
  obtain ⟨p,b,he⟩ := transports cyclic
  exact rotate_available_only_even L positive e p b he

private def splitWord (k : Nat) : (Fin (k+k) → Digit) ≃ (Fin k → Digit × Digit) where
  toFun w i := (w (finSumFinEquiv (.inl i)), w (finSumFinEquiv (.inr i)))
  invFun w i := (finSumFinEquiv.symm i).elim (fun x => (w x).1) (fun x => (w x).2)
  left_inv w := by
    funext i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    change (finSumFinEquiv.symm (finSumFinEquiv i)).elim
      (fun j => w (finSumFinEquiv (.inl j))) (fun j => w (finSumFinEquiv (.inr j))) =
      w (finSumFinEquiv i)
    rw [Equiv.symm_apply_apply]
    cases i <;> rfl
  right_inv w := by
    funext i
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]


private noncomputable def endpointIndex (k : Nat) : (Fin k → Digit) ≃ Endpoints (k+k) :=
  Fintype.equivFinOfCardEq (by
    simp only [Digit, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    rw [Nat.pow_add]
    simp only [← Nat.mul_pow])

private def coordinateAction {k : Nat} (g : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin k → Digit) :=
  Equiv.piCongrRight fun _ => g.optionCongr

private theorem even_available (k : Nat) : allLabels (k+k) := by
  let eqv := endpointIndex k
  let encode := ((splitWord k).trans (evenEncoder (Fin k))).trans (Equiv.prodCongr eqv eqv)
  refine ⟨encode, fun g => ⟨(eqv.symm.trans (coordinateAction g)).trans eqv, reverses g, ?_⟩⟩
  intro w
  have planned := evenEncoder_natural (Fin k) g (splitWord k w)
  change Equiv.prodCongr eqv eqv (evenEncoder (Fin k) (splitWord k (action (k+k) g w))) =
    actSlot ((eqv.symm.trans (coordinateAction g)).trans eqv) (reverses g)
      (Equiv.prodCongr eqv eqv (evenEncoder (Fin k) (splitWord k w)))
  rw [show splitWord k (action (k+k) g w) = (fun i =>
    Prod.map (Option.map g) (Option.map g) (splitWord k w i)) from rfl, planned]
  cases h : reverses g <;> simp [actSlot, coordinateAction] <;> exact ⟨rfl,rfl⟩



private theorem even_depth_exact (L : Nat) (positive : 0 < L) :
    allLabels L ↔ L % 2 = 0 := by
  refine ⟨odd_impossible L positive, ?_⟩
  intro even
  have sum : L = L/2 + L/2 := by omega
  rw [show L = L / 2 + L / 2 from sum]
  exact even_available (L/2)

private def allowedAt (L : Nat) (H : Subgroup (Equiv.Perm (Fin 3))) : Prop :=
  ∃ e : (Fin L → Digit) ≃ (Endpoints L × Endpoints L),
    ∀ g ∈ H, ∃ p : Equiv.Perm (Endpoints L), ∃ parity : Bool,
      ∀ w, e (action L g w) = actSlot p parity (e w)

private theorem nonCyclicPair : ∀ g h : Equiv.Perm (Fin 3), g ≠ 1 → h ≠ 1 → g ≠ h →
    g = cyclic ∨ g⁻¹ = cyclic ∨ h = cyclic ∨ h⁻¹ = cyclic ∨
    g*h = cyclic ∨ (g*h)⁻¹ = cyclic := by
  decide +kernel

private theorem at_most_one_reflection (L : Nat) (odd : L % 2 = 1) (H : Subgroup (Equiv.Perm (Fin 3)))
    (compatible : allowedAt L H) : ∀ g ∈ H, ∀ h ∈ H, g ≠ 1 → h ≠ 1 → g = h := by
  rcases compatible with ⟨e, transports⟩
  have noCycle : cyclic ∉ H := by
    intro inside
    obtain ⟨p,b,he⟩ := transports cyclic inside
    have impossible := rotate_available_only_even L (by omega) e p b he
    omega
  intro g hg h hh gne hne
  by_contra distinct
  rcases nonCyclicPair g h gne hne distinct with rfl | eq | rfl | eq | eq | eq
  · exact noCycle hg
  · exact noCycle (eq ▸ H.inv_mem hg)
  · exact noCycle hh
  · exact noCycle (eq ▸ H.inv_mem hh)
  · exact noCycle (eq ▸ H.mul_mem hg hh)
  · exact noCycle (eq ▸ H.inv_mem (H.mul_mem hg hh))


private def mirrorPerm : Equiv.Perm (Fin 3) where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def mirrorWords (L : Nat) : Equiv.Perm (Fin L → Digit) :=
  Equiv.piCongrRight fun _ => mirrorPerm.optionCongr

private theorem mirror_square (L : Nat) : mirrorWords L ^ 2 = 1 := by
  apply Equiv.ext
  intro w
  funext i
  change reflect (reflect (w i)) = w i
  exact (show ∀ d : Digit, reflect (reflect d) = d by decide +kernel) (w i)

private theorem fixed_reflect :
    ∀ d : Digit, reflect d = d ↔ d = none ∨ d = some 0 := by decide +kernel

private def chosenDigits : {d : Digit // reflect d = d} ≃ Fin 2 where
  toFun x := if x.val = none then 0 else 1
  invFun i := if i = 0 then ⟨none, rfl⟩ else ⟨some 0, by decide⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    rcases (fixed_reflect _).mp x.property with h | h <;> simp [h]
  right_inv i := by
    have either : i = 0 ∨ i = 1 := (by decide +kernel : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    rcases either with rfl | rfl <;> rfl

private def fixedWords (L : Nat) :
    Function.fixedPoints (mirrorWords L) ≃ (Fin L → {d : Digit // reflect d = d}) where
  toFun w i := ⟨w.val i, congrFun w.property i⟩
  invFun w := ⟨fun i => (w i).val, funext fun i => (w i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def diagonalObjects (X : Type) :
    Function.fixedPoints (Equiv.prodComm X X) ≃ X where
  toFun w := w.val.1
  invFun x := ⟨(x,x), rfl⟩
  left_inv w := Subtype.ext (Prod.ext rfl (congrArg Prod.fst w.property).symm)
  right_inv _ := rfl

private theorem same_involution_cycles
    {A : Type} [Fintype A] [DecidableEq A] (x y : Equiv.Perm A)
    (hx : x^2 = 1) (hy : y^2 = 1)
    (same : Fintype.card (Function.fixedPoints x) = Fintype.card (Function.fixedPoints y)) :
    x.cycleType = y.cycleType := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ax := Equiv.Perm.cycleType_of_pow_prime_eq_one hx
  have ay := Equiv.Perm.cycleType_of_pow_prime_eq_one hy
  have xsum : x.cycleType.sum = x.cycleType.card * 2 := by
    conv_lhs => rw [ax]
    simp
  have ysum : y.cycleType.sum = y.cycleType.card * 2 := by
    conv_lhs => rw [ay]
    simp
  rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.card_fixedPoints, xsum, ysum] at same
  have bx := x.sum_cycleType_le
  have by' := y.sum_cycleType_le
  rw [xsum] at bx
  rw [ysum] at by'
  have count : x.cycleType.card = y.cycleType.card := by omega
  rw [ax,ay,count]


private noncomputable def wordSquare (L : Nat) : (Fin L → Digit) ≃ Endpoints L × Endpoints L :=
  Fintype.equivOfCardEq (by
    simp only [Digit, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_prod]
    rw [← Nat.mul_pow])

private def fixedPermCongr {A B : Type} (e : A ≃ B) (p : Equiv.Perm A) :
    Function.fixedPoints p ≃ Function.fixedPoints (e.permCongr p) where
  toFun x := ⟨e x.val, by
    change e (p (e.symm (e x.val))) = e x.val
    rw [Equiv.symm_apply_apply, x.property]⟩
  invFun y := ⟨e.symm y.val, e.injective (by
    have hy : e (p (e.symm y.val)) = y.val := y.property
    simpa only [Equiv.apply_symm_apply] using hy)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

private theorem literal_mirror_available (L : Nat) :
    ∃ e : (Fin L → Digit) ≃ Endpoints L × Endpoints L,
      ∀ w, e (fun i => reflect (w i)) = (e w).swap := by
  let e := wordSquare L
  let p := e.permCongr (mirrorWords L)
  let swap := Equiv.prodComm (Endpoints L) (Endpoints L)
  have psq : p ^ 2 = 1 := by
    apply Equiv.ext
    intro v
    have h := congrArg (fun f : Equiv.Perm (Fin L → Digit) => e (f (e.symm v))) (mirror_square L)
    simpa only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, p, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h
  have ssq : swap ^ 2 = 1 := by
    apply Equiv.ext
    intro v
    rfl
  have counts : Fintype.card (Function.fixedPoints p) =
      Fintype.card (Function.fixedPoints swap) := by
    rw [← Fintype.card_congr (fixedPermCongr e (mirrorWords L)),
      Fintype.card_congr (fixedWords L), Fintype.card_congr (diagonalObjects (Endpoints L)),
      Fintype.card_fun, Fintype.card_congr chosenDigits]
    simp [Endpoints]
  obtain ⟨f, hf⟩ := Equiv.Perm.isConj_of_cycleType_eq (same_involution_cycles p swap psq ssq counts)
  refine ⟨e.trans (↑f : Equiv.Perm _), ?_⟩
  intro w
  have hh := congrArg (fun h : Equiv.Perm (Endpoints L × Endpoints L) => h (e w)) hf
  change (↑f : Equiv.Perm _) (e (mirrorWords L w)) = swap ((↑f : Equiv.Perm _) (e w))
  simpa only [Equiv.Perm.mul_apply, p, Equiv.permCongr_apply, Equiv.symm_apply_apply] using hh


/-- A relabeling sends composable arrows to composable arrows, with the same composite. -/
def PreservesSlots {X : Type} (f : X × X → X × X) : Prop :=
  ∀ i j k, (f (i,j)).2 = (f (j,k)).1 ∧ f (i,k) = ((f (i,j)).1, (f (j,k)).2)

/-- Reversing the endpoints of each output turns a contravariant relabeling into a
covariant one. -/
def RespectsSlots {X : Type} (f : X × X → X × X) : Prop :=
  PreservesSlots f ∨ PreservesSlots (Prod.swap ∘ f)

private theorem preserves_slot_iff {X : Type} (f : Equiv.Perm (X × X)) :
    PreservesSlots f ↔ ∃ p : Equiv.Perm X, ∀ i j, f (i,j) = (p i,p j) := by
  constructor
  · intro h
    let object (i : X) := (f (i,i)).1
    have diag (i : X) : (f (i,i)).2 = object i := (h i i i).1
    have components (i j : X) : f (i,j) = (object i,object j) := by
      apply Prod.ext
      · exact ((h i i j).1).symm.trans (diag i)
      · exact (h i j j).1
    have inj : Function.Injective object := by
      intro i j equal
      have hi : f (i,i) = f (j,j) := by rw [components, components, equal]
      exact congrArg Prod.fst (f.injective hi)
    have surj : Function.Surjective object := by
      intro j
      obtain ⟨⟨i,k⟩, h⟩ := f.surjective (j,j)
      rw [components] at h
      exact ⟨i, congrArg Prod.fst h⟩
    exact ⟨Equiv.ofBijective object ⟨inj,surj⟩, components⟩
  · rintro ⟨p,h⟩ i j k
    simp only [h, and_self]

private theorem respects_slot_iff {X : Type} (f : Equiv.Perm (X × X)) :
    RespectsSlots f ↔ ∃ p : Equiv.Perm X, ∃ b : Bool, ∀ v, f v = actSlot p b v := by
  constructor
  · rintro (h|h)
    · obtain ⟨p,hp⟩ := (preserves_slot_iff f).mp h
      exact ⟨p,false,fun v => hp v.1 v.2⟩
    · obtain ⟨p,hp⟩ := (preserves_slot_iff (f.trans (Equiv.prodComm X X))).mp h
      exact ⟨p,true,fun v => congrArg Prod.swap (hp v.1 v.2)⟩
  · rintro ⟨p,b,h⟩
    cases b
    · exact Or.inl ((preserves_slot_iff f).mpr ⟨p,fun i j => h (i,j)⟩)
    · exact Or.inr ((preserves_slot_iff (f.trans (Equiv.prodComm X X))).mpr
        ⟨p,fun i j => congrArg Prod.swap (h (i,j))⟩)

private def fixedSlots {X : Type} (p : X → X) :
    Function.fixedPoints (Prod.map p p) ≃
      Function.fixedPoints p × Function.fixedPoints p where
  toFun v := (⟨v.val.1, congrArg Prod.fst v.property⟩, ⟨v.val.2, congrArg Prod.snd v.property⟩)
  invFun v := ⟨(v.1.val,v.2.val),Prod.ext v.1.property v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem depth_three_rotation_at_least_four (p : Equiv.Perm (Fin 8))
    (cube : p ^ 3 = 1) :
    4 ≤ Fintype.card (Function.fixedPoints (Prod.map p p)) := by
  let position : Function.End (Fin 8) := p.toFun
  have hc : position ^ 3 ^ 1 = 1 := by
    rw [pow_one]
    funext i
    change p (p (p i)) = i
    exact congrArg (fun q : Equiv.Perm (Fin 8) => q i) cube
  have mod := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hc
  have size : 2 ≤ Fintype.card (Function.fixedPoints p) := by
    change 8 % 3 = Fintype.card (Function.fixedPoints (⇑p)) % 3 at mod
    omega
  rw [Fintype.card_congr (fixedSlots p), Fintype.card_prod]
  exact Nat.mul_le_mul size size

private theorem geometric_rotation_fixes_one (L : Nat) :
    Fintype.card (Function.fixedPoints (action L cyclic)) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨fun _ => none, rfl⟩, fun w => Subtype.ext ?_⟩
  funext i
  exact rotate_fixed (w.val i) (congrFun w.property i)


/-- A coordinate permutation acts on each digit independently. -/
def wordPermutation (L : Nat) (g : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin L → Digit) :=
  Equiv.piCongrRight fun _ => g.optionCongr

/-- A single addressing takes every symmetry in the subgroup to a composition-preserving or
composition-reversing permutation of the arrows. -/
def CompatibleSubgroup (L : Nat) (H : Subgroup (Equiv.Perm (Fin 3))) : Prop :=
  ∃ e : (Fin L → Digit) ≃ (Endpoints L × Endpoints L),
    ∀ g ∈ H, RespectsSlots (e.permCongr (wordPermutation L g))

private theorem slot_transport {L : Nat} (e : (Fin L → Digit) ≃ Endpoints L × Endpoints L)
    (g : Equiv.Perm (Fin 3)) :
    RespectsSlots (e.permCongr (wordPermutation L g)) ↔
    ∃ p : Equiv.Perm (Endpoints L), ∃ b : Bool, ∀ w, e (action L g w) = actSlot p b (e w) := by
  rw [respects_slot_iff]
  have action_eq (w) : wordPermutation L g w = action L g w := rfl
  constructor
  · rintro ⟨p,b,h⟩
    exact ⟨p,b,fun w => by simpa [Equiv.permCongr_apply, action_eq] using h (e w)⟩
  · rintro ⟨p,b,h⟩
    exact ⟨p,b,fun v => by simpa [Equiv.permCongr_apply, action_eq] using h (e.symm v)⟩

private theorem compatible_iff (L : Nat) (H : Subgroup (Equiv.Perm (Fin 3))) :
    CompatibleSubgroup L H ↔ allowedAt L H := by
  simp only [CompatibleSubgroup, allowedAt, slot_transport]

/-- At positive depth all coordinate permutations can respect or reverse arrow
composition in the same addressing exactly at even depth. -/
theorem depth_parity (L : Nat) (positive : 0 < L) :
    CompatibleSubgroup L ⊤ ↔ L % 2 = 0 := by
  simpa [compatible_iff, allowedAt, allLabels] using even_depth_exact L positive

/-- A coordinate reflection is one of the nonidentity involutions. -/
def IsReflection (r : Equiv.Perm (Fin 3)) : Prop := r ≠ 1 ∧ r ^ 2 = 1

/-- An odd-depth compatible subgroup has at most one nonidentity element,
and any such element is a reflection. -/
theorem odd_subgroups (L : Nat) (odd : L % 2 = 1) (H : Subgroup (Equiv.Perm (Fin 3)))
    (compatible : CompatibleSubgroup L H) :
    (∀ g ∈ H, ∀ h ∈ H, g ≠ 1 → h ≠ 1 → g = h) ∧
      (∀ g ∈ H, g ≠ 1 → IsReflection g) := by
  have unique := at_most_one_reflection L odd H ((compatible_iff L H).mp compatible)
  refine ⟨unique, fun g hg nonidentity => ⟨nonidentity, ?_⟩⟩
  rw [sq]
  by_contra h
  have same := unique (g*g) (H.mul_mem hg hg) g hg h nonidentity
  exact nonidentity (mul_right_cancel (show g*g = 1*g by simpa using same))

private theorem conjugate_to_named_mirror :
    ∀ r : Equiv.Perm (Fin 3), IsReflection r →
      ∃ a : Equiv.Perm (Fin 3), a * r = mirrorPerm * a := by
  unfold IsReflection
  decide +kernel

private theorem mirror_conflicts_with_rotation :
    ∀ r : Equiv.Perm (Fin 3), IsReflection r →
      ∃ i : Fin 3, r (cyclic i) ≠ cyclic (r i) := by
  unfold IsReflection
  decide +kernel

/-- Each reflection alone admits a literal endpoint-transpose addressing. -/
theorem mirror_transpose (L : Nat) (r : Equiv.Perm (Fin 3)) (reflection : IsReflection r) :
    ∃ e : (Fin L → Digit) ≃ Endpoints L × Endpoints L,
      ∀ w, e (wordPermutation L r w) = (e w).swap := by
  obtain ⟨a,ha⟩ := conjugate_to_named_mirror r reflection
  obtain ⟨e,he⟩ := literal_mirror_available L
  refine ⟨(wordPermutation L a).trans e, fun w => ?_⟩
  change e (wordPermutation L a (wordPermutation L r w)) = (e (wordPermutation L a w)).swap
  rw [← he]
  apply congrArg e
  funext i
  have hi (j : Fin 3) : a (r j) = mirrorPerm (a j) :=
    congrArg (fun p : Equiv.Perm (Fin 3) => p j) ha
  change (w i |>.map r |>.map a) = reflect ((w i).map a)
  cases w i with
  | none => rfl
  | some j => exact congrArg some (hi j)

/-- Prescribing literal transpose for any coordinate reflection prevents a
compatible addressing for the full coordinate group at positive depth. -/
theorem no_extension_of_transpose {L : Nat} (positive : 0 < L)
    (r : Equiv.Perm (Fin 3)) (reflection : IsReflection r)
    (e : (Fin L → Digit) ≃ Endpoints L × Endpoints L)
    (mirror : ∀ w, e (wordPermutation L r w) = (e w).swap) :
    ¬ ∀ g : Equiv.Perm (Fin 3), RespectsSlots (e.permCongr (wordPermutation L g)) := by
  intro all
  obtain ⟨p,b,hp⟩ := (slot_transport e cyclic).mp (all cyclic)
  obtain ⟨i,different⟩ := mirror_conflicts_with_rotation r reflection
  have commute (slot : Endpoints L × Endpoints L) :
      (actSlot p b slot).swap = actSlot p b slot.swap := by
    cases b <;> rfl
  let w : Fin L → Digit := fun _ => some i
  have equal : wordPermutation L r (action L cyclic w) = action L cyclic (wordPermutation L r w) := by
    apply e.injective
    rw [mirror, hp, hp, mirror, commute]
  exact different (Option.some.inj (congrFun equal ⟨0,positive⟩))

/-- The depth-three word rotation fixes one face. Any order-dividing-three
object relabeling fixes at least four of the sixty-four arrows. -/
theorem depth_three_fixed_counts :
    Fintype.card (Function.fixedPoints (wordPermutation 3 cyclic)) = 1 ∧
    ∀ p : Equiv.Perm (Fin 8), p ^ 3 = 1 →
      4 ≤ Fintype.card (Function.fixedPoints (Prod.map p p)) :=
  ⟨geometric_rotation_fixes_one 3, depth_three_rotation_at_least_four⟩

end D5.S3.Geometry.UnitQuaternions.OctantAddressAction
