/- GID: D5/S3/Combinatorics/Poset/UMEL/CoronFerroniLiQuestion83Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Poset/UMEL/CoronFerroniLiQuestion83Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Order.Grade, mathlib/module/Mathlib.Combinatorics.Matroid.Closure, mathlib/module/Mathlib.Combinatorics.Matroid.IndepAxioms]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Poset/UMEL/CoronFerroniLiQuestion83Refutation.claim; result=D5/S3/Combinatorics/Poset/UMEL/CoronFerroniLiQuestion83Refutation.result; claim=D5/S3/Combinatorics/Poset/UMEL/CoronFerroniLiQuestion83Refutation.claim
   digest: The binary affine geometry of rank four refutes Question 8.3 for every atom order. -/

import Mathlib.Order.Grade
import Mathlib.Order.Atoms
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Matroid.Closure
import D5.S3.Combinatorics.Poset.UMEL.Shellability
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.BVDecide
import Mathlib.Data.Finset.Basic
import Mathlib.Order.SuccPred.Nat
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Set.Card

/-!
Coron–Ferroni–Li, arXiv:2511.13819v2, Question 8.3. The lattice of
affine flats of the eight binary points is rank-uniform, but two covers of
rank-one sources have local index three and unequal descent counts for
every ordering of its atoms.
-/

namespace D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation

namespace CFL

@[ext] structure Atom (L : Type*) [PartialOrder L] [OrderBot L] where
  val : L
  property : IsAtom val

noncomputable instance {L : Type*} [PartialOrder L] [OrderBot L] [Fintype L] :
    Fintype (Atom L) := by
  classical
  let e : {a : L // IsAtom a} ≃ Atom L :=
    ⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a.val, a.property⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.ofEquiv _ e

/-- The order on the flat lattice is the subset order. -/
def Geometric (L : Type) [PartialOrder L] : Prop :=
  ∃ (E : Type) (_ : Fintype E) (M : Matroid E), Nonempty (L ≃o {F : Set E // M.IsFlat F})

section Graded

variable {L : Type} [PartialOrder L] [Fintype L] [GradeOrder ℕ L]

noncomputable def whitney (s : L) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun t => s ≤ t ∧ grade ℕ t = grade ℕ s + k).card

def RankUniform : Prop :=
  ∀ s t : L, grade ℕ s = grade ℕ t → ∀ k > 0, whitney s k = whitney t k

end Graded

section Labeling

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]

abbrev EdgeLabel (L : Type*) [PartialOrder L] [OrderBot L] :=
  (s t : L) → s ⋖ t → Atom L

variable (label : EdgeLabel L)

def asCoverLabel : CoronFerroniLi.CoverLabel L (Atom L) :=
  fun e => label e.val.1 e.val.2 e.property

variable [LinearOrder (Atom L)]

noncomputable def outgoing (s : L) : Finset (Atom L) :=
  CoronFerroniLi.coverOutgoing (asCoverLabel label) s

private theorem mem_outgoing {s : L} {a : Atom L} :
    a ∈ outgoing label s ↔ ∃ t : L, ∃ h : s ⋖ t, label s t h = a := by
  classical
  simp only [outgoing, CoronFerroniLi.coverOutgoing, Finset.mem_image, Finset.mem_attach,
    true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, (Finset.mem_filter.mp t.property).2, rfl⟩
  · rintro ⟨t, h, rfl⟩
    exact ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, rfl⟩

/-- Proposition 8.2's label is the least atom whose join with the source is the target. -/
def MinimumAtomLabel : Prop :=
  ∀ (s t : L) (h : s ⋖ t),
    s ⊔ (label s t h).val = t ∧ ∀ a : Atom L, s ⊔ a.val = t → label s t h ≤ a

noncomputable def index {s t : L} (h : s ⋖ t) : ℕ :=
  CoronFerroniLi.coverIndex (asCoverLabel label) h

noncomputable def descentSet {s t : L} (h : s ⋖ t) : Finset (Atom L) := by
  classical
  exact (outgoing label t).filter (· < label s t h)

noncomputable def descent {s t : L} (h : s ⋖ t) : ℕ :=
  (descentSet label h).card

end Labeling

end CFL

/-- Coron–Ferroni–Li, arXiv:2511.13819v2, Question 8.3. -/
def claim : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] [GradeMinOrder ℕ L],
    CFL.Geometric L → @CFL.RankUniform L _ _ _ →
    ∃ (_ : LinearOrder (CFL.Atom L)) (label : CFL.EdgeLabel L),
      CFL.MinimumAtomLabel label ∧ CoronFerroniLi.CoverUMEL (CFL.asCoverLabel label)

namespace AG3

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Point := Fin 8
abbrev Mask := BitVec 8

private def pointMask (p : Point) : Mask := 1 <<< p.val

private def has (s : Mask) (p : Point) : Bool := s.getLsbD p.val
private def incl (s t : Mask) : Bool := (s &&& t) == s
private def proper (s t : Mask) : Bool := incl s t && s != t

private def points : List Point := List.finRange 8
private def masks : List Mask := List.finRange 256

private def size (s : Mask) : Nat := (points.filter (has s)).length

def rank (s : Mask) : Nat :=
  match size s with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | _ => 4

private def dot (u v : Point) : Nat :=
  let w := u.val &&& v.val
  (w % 2 + (w / 2) % 2 + (w / 4) % 2) % 2

private def fiber (u : Point) (offset : Nat) : Mask :=
  points.foldl (fun s p => if dot u p = offset then s ||| pointMask p else s) 0

private def planes : List Mask :=
  (points.filter (· != 0)).flatMap fun u => [fiber u 0, fiber u 1]

private def incidence (s : Mask) : Bool :=
  decide (size s ≤ 2) || s == 255 || planes.contains s

private def flats : List Mask := masks.filter incidence

/-- Intersection of the incidence flats containing the input. -/
private def affineClosure (s : Mask) : Mask :=
  (flats.filter (incl s)).foldl (· &&& ·) 255

private def coverByRank (s t : Mask) : Bool :=
  proper s t && rank t == rank s + 1

private def coverBySearch (s t : Mask) : Bool :=
  proper s t && !(flats.any fun u => proper s u && proper u t)

private def whitneyMask (s : Mask) (k : Nat) : Nat :=
  (flats.filter fun t => incl s t && rank t == rank s + k).length

def whitneyExpected (r k : Nat) : Nat :=
  match r, k with
  | 0, 1 => 8
  | 0, 2 => 28
  | 0, 3 => 14
  | 1, 1 | 1, 2 => 7
  | 2, 1 => 3
  | 0, 0 | 1, 0 | 2, 0 | 3, 0 | 4, 0 => 1
  | 0, 4 | 1, 3 | 2, 2 | 3, 1 => 1
  | _, _ => 0

private theorem mem_masks (s : Mask) : s ∈ masks := by
  cases s
  simp [masks]

private theorem mem_points (p : Point) : p ∈ points := by
  simp [points]

private theorem mem_flats {s : Mask} : s ∈ flats ↔ incidence s = true := by
  simp [flats, mem_masks]

private theorem incl_iff {s t : Mask} : incl s t = true ↔ ∀ p : Point, has s p = true → has t p = true := by
  simp only [incl, beq_iff_eq]
  constructor
  · intro h p hp
    have he := congrArg (fun (m : Mask) => has m p) h
    simpa [has, show s.getLsbD p.val = true from hp] using he
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := h ⟨i, hi⟩
    change (s.getLsbD i = true → t.getLsbD i = true) at hb
    rw [BitVec.getLsbD_and]
    cases hs : s.getLsbD i
    · rfl
    · simp [hb hs]

private theorem has_pointMask : ∀ p q : Point, has (pointMask p) q = (q == p) := by
  decide +kernel

end AG3

namespace AG3

@[ext] structure Flat where
  val : Mask
  property : val ∈ flats
  deriving DecidableEq

private def flatEquiv : Flat ≃ {s : Mask // s ∈ flats} where
  toFun s := ⟨s.val, s.property⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Flat :=
  letI : Fintype {s : Mask // s ∈ flats} :=
    Fintype.ofFinset flats.toFinset (by intro s; change s ∈ flats.toFinset ↔ s ∈ flats; simp)
  Fintype.ofEquiv _ flatEquiv.symm

private theorem mask_ext {s t : Mask} (h : ∀ p : Point, has s p = has t p) : s = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

private theorem incl_refl (s : Mask) : incl s s = true := incl_iff.mpr fun _ h => h

private theorem incl_trans {s t u : Mask} (hst : incl s t = true) (htu : incl t u = true) :
    incl s u = true :=
  incl_iff.mpr fun p hp => incl_iff.mp htu p (incl_iff.mp hst p hp)

private theorem incl_antisymm {s t : Mask} (hst : incl s t = true) (hts : incl t s = true) : s = t := by
  apply mask_ext
  intro p
  exact Bool.eq_iff_iff.mpr ⟨incl_iff.mp hst p, incl_iff.mp hts p⟩

instance : PartialOrder Flat where
  le s t := incl s.val t.val = true
  le_refl s := incl_refl s.val
  le_trans _ _ _ := incl_trans
  le_antisymm _ _ hst hts := Flat.ext (incl_antisymm hst hts)

private theorem le_iff_incl {s t : Flat} : s ≤ t ↔ incl s.val t.val = true := Iff.rfl

instance : DecidableLE Flat := fun s t => inferInstanceAs (Decidable (incl s.val t.val = true))

private theorem lt_iff_proper {s t : Flat} : s < t ↔ proper s.val t.val = true := by
  rw [lt_iff_le_and_ne, le_iff_incl]
  simp only [proper, Bool.and_eq_true, bne_iff_ne]
  exact and_congr_right fun _ => not_congr ⟨congrArg Flat.val, Flat.ext⟩

private theorem has_inter (s t : Mask) (p : Point) :
    has (s &&& t) p = (has s p && has t p) := BitVec.getLsbD_and

private theorem has_union (s t : Mask) (p : Point) :
    has (s ||| t) p = (has s p || has t p) := BitVec.getLsbD_or

private theorem has_zero (p : Point) : has 0 p = false := by simp [has]

private theorem has_full : ∀ p : Point, has 255 p = true := by decide +kernel

private theorem has_fold_inter (l : List Mask) (s : Mask) (p : Point) :
    has (l.foldl (· &&& ·) s) p = (has s p && l.all (fun t => has t p)) := by
  induction l generalizing s with
  | nil => simp
  | cons t ts ih => simp [ih, has_inter, Bool.and_assoc]

private theorem closure_extensive (s : Mask) : incl s (affineClosure s) = true := by
  refine incl_iff.mpr fun p hp => ?_
  rw [affineClosure, has_fold_inter, has_full, Bool.true_and]
  exact List.all_eq_true.mpr fun t ht => incl_iff.mp (List.mem_filter.mp ht).2 p hp

private theorem closure_le {s t : Mask} (ht : t ∈ flats) (h : incl s t = true) :
    incl (affineClosure s) t = true := by
  refine incl_iff.mpr fun p hp => ?_
  rw [affineClosure, has_fold_inter, has_full, Bool.true_and] at hp
  exact List.all_eq_true.mp hp t (List.mem_filter.mpr ⟨ht, h⟩)

private theorem pair_check {p : Mask → Mask → Bool}
    (h : flats.all (fun s => flats.all (p s)) = true) (s t : Flat) :
    p s.val t.val = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h _ s.property) _ t.property

private theorem inter_check :
    flats.all (fun s => flats.all fun t => incidence (s &&& t)) = true := by decide +kernel

private theorem full_mem : (255 : Mask) ∈ flats := by decide +kernel
private theorem zero_mem : (0 : Mask) ∈ flats := by decide +kernel

private theorem closure_mem (s : Mask) : affineClosure s ∈ flats := by
  unfold affineClosure
  generalize h : flats.filter (incl s) = l
  have hmem : ∀ t ∈ l, t ∈ flats := by
    rw [← h]
    exact fun _ ht => (List.mem_filter.mp ht).1
  have aux (x : Mask) (hx : x ∈ flats) (ts : List Mask)
      (hts : ∀ t ∈ ts, t ∈ flats) : ts.foldl (· &&& ·) x ∈ flats := by
    induction ts generalizing x with
    | nil => exact hx
    | cons t ts ih =>
      apply ih
      · exact mem_flats.mpr (pair_check inter_check ⟨x, hx⟩ ⟨t, hts _ (by simp)⟩)
      · exact fun u hu => hts u (by simp [hu])
  exact aux _ full_mem l hmem

private theorem closure_eq_self {s : Mask} (hs : s ∈ flats) : affineClosure s = s :=
  incl_antisymm (closure_le hs (incl_refl s)) (closure_extensive s)

private theorem closure_mono {s t : Mask} (h : incl s t = true) :
    incl (affineClosure s) (affineClosure t) = true :=
  closure_le (closure_mem t) (incl_trans h (closure_extensive t))

instance : BoundedOrder Flat where
  bot := ⟨0, zero_mem⟩
  top := ⟨255, full_mem⟩
  bot_le s := incl_iff.mpr fun p hp => by have hc := has_zero p; rw [hc] at hp; contradiction
  le_top s := incl_iff.mpr fun p _ => has_full p

instance : Lattice Flat where
  sup s t := ⟨affineClosure (s.val ||| t.val), closure_mem _⟩
  inf s t := ⟨s.val &&& t.val, mem_flats.mpr (pair_check inter_check s t)⟩
  le_sup_left s t := incl_trans
    (incl_iff.mpr fun p hp => by simp [has_union, hp]) (closure_extensive _)
  le_sup_right s t := incl_trans
    (incl_iff.mpr fun p hp => by simp [has_union, hp]) (closure_extensive _)
  sup_le s t u hsu htu := closure_le u.property <| incl_iff.mpr fun p hp => by
    rw [has_union, Bool.or_eq_true] at hp
    exact hp.elim (incl_iff.mp hsu p) (incl_iff.mp htu p)
  inf_le_left s t := incl_iff.mpr fun p hp => (Bool.and_eq_true_iff.mp ((has_inter s.val t.val p).symm ▸ hp)).1
  inf_le_right s t := incl_iff.mpr fun p hp => (Bool.and_eq_true_iff.mp ((has_inter s.val t.val p).symm ▸ hp)).2
  le_inf s t u hst hsu := incl_iff.mpr fun p hp => by
    rw [has_inter, incl_iff.mp hst p hp, incl_iff.mp hsu p hp]
    rfl

private theorem val_sup (s t : Flat) : (s ⊔ t).val = affineClosure (s.val ||| t.val) := rfl

private theorem checkStrictRank :
    flats.all (fun s => flats.all fun t => !proper s t || decide (rank s < rank t)) = true := by
  decide +kernel

private theorem strictRank : StrictMono fun s : Flat => rank s.val := by
  intro s t h
  have hc := pair_check checkStrictRank s t
  simpa [lt_iff_proper.mp h] using hc

private theorem checkCovers :
    flats.all (fun s => flats.all fun t => coverBySearch s t == coverByRank s t) = true := by
  decide +kernel

private theorem covBy_iff (s t : Flat) : s ⋖ t ↔ s < t ∧ rank t.val = rank s.val + 1 := by
  have hbool : coverBySearch s.val t.val = coverByRank s.val t.val :=
    beq_iff_eq.mp (pair_check checkCovers s t)
  have hsearch : coverBySearch s.val t.val = true ↔ s ⋖ t := by
    simp only [coverBySearch, Bool.and_eq_true, ← lt_iff_proper, Bool.not_eq_true',
      List.any_eq_false]
    constructor
    · rintro ⟨hlt, h⟩
      exact ⟨hlt, fun {u} hsu hut =>
        h u.val u.property ⟨lt_iff_proper.mp hsu, lt_iff_proper.mp hut⟩⟩
    · intro h
      refine ⟨h.1, fun u hu ⟨hsu, hut⟩ => ?_⟩
      exact h.2 ((lt_iff_proper (s := s) (t := ⟨u, hu⟩)).mpr hsu) (lt_iff_proper.mpr hut)
  rw [← hsearch, hbool]
  simp [coverByRank, ← lt_iff_proper]

private theorem rank_le_four (s : Flat) : rank s.val ≤ 4 := by
  unfold rank
  split <;> decide

private theorem rank_bot : rank (⊥ : Flat).val = 0 := by decide +kernel

instance : GradeMinOrder ℕ Flat where
  grade s := rank s.val
  grade_strictMono := strictRank
  covBy_grade {s t} h := Nat.covBy_iff_add_one_eq.mpr ((covBy_iff s t).mp h).2.symm
  isMin_grade {s} h := by
    have hs : s = ⊥ := le_antisymm (h bot_le) bot_le
    subst s
    change IsMin (rank (⊥ : Flat).val)
    rw [rank_bot]
    exact isMin_bot

end AG3

namespace AG3

private def pointSet (m : Mask) : Set Point := {p | has m p = true}

private theorem pointSet_subset {s t : Mask} : pointSet s ⊆ pointSet t ↔ incl s t = true :=
  incl_iff.symm

private theorem pointSet_injective : Function.Injective pointSet := by
  intro s t h
  exact incl_antisymm (pointSet_subset.mp h.le) (pointSet_subset.mp h.ge)

private theorem pointSet_union (s t : Mask) : pointSet (s ||| t) = pointSet s ∪ pointSet t := by
  ext p
  simp [pointSet, has_union]

@[simp] private theorem pointSet_point (p : Point) : pointSet (pointMask p) = {p} := by
  ext q
  simp [pointSet, has_pointMask]

private noncomputable def toMask (S : Set Point) : Mask := by
  classical
  exact (points.filter fun p => decide (p ∈ S)).foldl (fun m p => m ||| pointMask p) 0

private theorem has_fold_points (ps : List Point) (s : Mask) (p : Point) :
    has (ps.foldl (fun m q => m ||| pointMask q) s) p = (has s p || ps.contains p) := by
  induction ps generalizing s with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, ih, has_union, has_pointMask, List.contains_cons, Bool.or_assoc]

@[simp] private theorem pointSet_toMask (S : Set Point) : pointSet (toMask S) = S := by
  classical
  ext p
  have h0 : has (0#8) p = false := by simp [has]
  simp [pointSet, toMask, has_fold_points, h0, mem_points]

@[simp] private theorem toMask_pointSet (s : Mask) : toMask (pointSet s) = s :=
  pointSet_injective (pointSet_toMask _)

private theorem pointSet_ncard (s : Mask) : (pointSet s).ncard = size s := by
  have hf : (points.filter (has s)).toFinset = (pointSet s).toFinite.toFinset := by
    ext p
    simp [pointSet, mem_points]
  rw [Set.ncard_eq_toFinset_card _ (pointSet s).toFinite, ← hf]
  apply List.toFinset_card_of_nodup
  exact (List.nodup_finRange 8).filter _

private def independent (s : Mask) : Bool :=
  decide (size s ≤ 3) || (size s == 4 && !incidence s)

private theorem check_indep_rank :
    masks.all (fun s => !independent s || (rank (affineClosure s) == size s)) = true := by
  decide +kernel

private theorem check_indep_insert :
    masks.all (fun s => !independent s || points.all fun p =>
      has s p || (independent (s ||| pointMask p) == !has (affineClosure s) p)) = true := by
  decide +kernel

private theorem rank_closure_indep {s : Mask} (hs : independent s = true) :
    rank (affineClosure s) = size s := by
  simpa [hs] using List.all_eq_true.mp check_indep_rank s (mem_masks s)

private theorem indep_insert {s : Mask} (hs : independent s = true) {p : Point} (hp : has s p = false) :
    independent (s ||| pointMask p) = true ↔ has (affineClosure s) p = false := by
  have h := List.all_eq_true.mp check_indep_insert s (mem_masks s)
  have hh : (points.all fun p => has s p ||
      (independent (s ||| pointMask p) == !has (affineClosure s) p)) = true := by
    simpa [hs] using h
  have he := List.all_eq_true.mp hh p (mem_points p)
  simp only [hp, Bool.false_or, beq_iff_eq] at he
  rw [he]
  simp

private theorem independent_hereditary {s t : Mask} (ht : independent t = true) (hst : incl s t = true) :
    independent s = true := by
  by_cases he : s = t
  · simpa [he] using ht
  · have hsub : pointSet s ⊂ pointSet t := lt_of_le_of_ne (pointSet_subset.mpr hst)
      (fun h => he (pointSet_injective h))
    have hcard := Set.ncard_lt_ncard hsub
    rw [pointSet_ncard, pointSet_ncard] at hcard
    have ht' : size t ≤ 4 := by
      simp only [independent, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at ht
      rcases ht with h | ⟨h, _⟩ <;> omega
    have hs : size s ≤ 3 := by omega
    simp [independent, hs]

private theorem closure_rank_mono {s t : Mask} (h : incl s t = true) :
    rank (affineClosure s) ≤ rank (affineClosure t) :=
  strictRank.monotone (a := ⟨affineClosure s, closure_mem s⟩)
    (b := ⟨affineClosure t, closure_mem t⟩) (closure_mono h)

private theorem closure_aug {s t : Mask} (hs : independent s = true) (ht : independent t = true)
    (hlt : size s < size t) : ∃ p ∈ pointSet t, p ∉ pointSet s ∧
      independent (s ||| pointMask p) = true := by
  have hn : ¬ pointSet t ⊆ pointSet (affineClosure s) := by
    intro h
    have hr := closure_rank_mono (pointSet_subset.mp h)
    rw [closure_eq_self (closure_mem s), rank_closure_indep hs, rank_closure_indep ht] at hr
    omega
  obtain ⟨p, hpt, hpc⟩ := Set.not_subset.mp hn
  have hps : p ∉ pointSet s := fun h => hpc (pointSet_subset.mpr (closure_extensive s) h)
  exact ⟨p, hpt, hps, (indep_insert hs (Bool.eq_false_iff.mpr hps)).mpr (Bool.eq_false_iff.mpr hpc)⟩

private theorem toMask_insert (p : Point) (S : Set Point) :
    toMask (insert p S) = toMask S ||| pointMask p := by
  apply pointSet_injective
  rw [pointSet_toMask, pointSet_union, pointSet_toMask, pointSet_point, Set.union_singleton]

private noncomputable def affineMatroid : Matroid Point :=
  (IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ
    (fun S => independent (toMask S) = true)
    (by have h : toMask ∅ = 0 := by
          apply pointSet_injective
          rw [pointSet_toMask]
          ext p
          simp [pointSet, has]
        rw [h]
        decide +kernel)
    (by intro I J hJ hIJ
        apply independent_hereditary hJ
        apply pointSet_subset.mp
        simpa using hIJ)
    (by intro I J hI hJ hIJ
        have hcard : size (toMask I) < size (toMask J) := by
          rw [← pointSet_ncard, ← pointSet_ncard, pointSet_toMask, pointSet_toMask]
          exact hIJ
        obtain ⟨p, hJp, hIp, h⟩ := closure_aug hI hJ hcard
        exact ⟨p, by simpa using hJp, by simpa using hIp, by rwa [toMask_insert]⟩)
    (fun _ _ => Set.subset_univ _)).matroid

@[simp] private theorem affineMatroid_ground : affineMatroid.E = Set.univ := rfl

private theorem affineMatroid_indep (S : Set Point) :
    affineMatroid.Indep S ↔ independent (toMask S) = true := Iff.rfl

private theorem closure_on_indep {s : Mask} (hs : independent s = true) :
    affineMatroid.closure (pointSet s) = pointSet (affineClosure s) := by
  have hi : affineMatroid.Indep (pointSet s) := (affineMatroid_indep _).mpr (by simpa using hs)
  ext p
  rw [hi.mem_closure_iff', affineMatroid_ground]
  simp only [Set.mem_univ, true_and, affineMatroid_indep, toMask_insert, toMask_pointSet]
  by_cases hp : p ∈ pointSet s
  · exact iff_of_true (fun _ => hp) (pointSet_subset.mpr (closure_extensive s) hp)
  · have hb : has s p = false := Bool.eq_false_iff.mpr hp
    simp only [indep_insert hs hb, pointSet, Set.mem_ofPred_eq, hb]
    cases has (affineClosure s) p <;> simp

private theorem matroid_closure (s : Mask) :
    affineMatroid.closure (pointSet s) = pointSet (affineClosure s) := by
  obtain ⟨I, hI⟩ := affineMatroid.exists_isBasis (X := pointSet s) (by simp)
  have hi : independent (toMask I) = true := (affineMatroid_indep _).mp hI.indep
  have he : affineMatroid.closure I = pointSet (affineClosure (toMask I)) := by
    simpa only [pointSet_toMask] using closure_on_indep hi
  rw [← hI.closure_eq_closure, he]
  apply congrArg pointSet
  apply incl_antisymm
  · apply closure_mono
    apply pointSet_subset.mp
    simpa using hI.subset
  · apply closure_le (closure_mem _)
    apply pointSet_subset.mp
    rw [← he]
    exact hI.subset_closure

private theorem matroid_flat_iff (s : Mask) : affineMatroid.IsFlat (pointSet s) ↔ s ∈ flats := by
  rw [Matroid.isFlat_iff_closure_eq, matroid_closure]
  exact ⟨fun h => pointSet_injective h ▸ closure_mem s,
    fun h => congrArg pointSet (closure_eq_self h)⟩

private noncomputable def affineFlatIso : Flat ≃o {F : Set Point // affineMatroid.IsFlat F} where
  toFun s := ⟨pointSet s.val, (matroid_flat_iff _).mpr s.property⟩
  invFun F := ⟨toMask F.val, (matroid_flat_iff _).mp (by simpa using F.property)⟩
  left_inv s := Flat.ext (toMask_pointSet s.val)
  right_inv F := Subtype.ext (pointSet_toMask F.val)
  map_rel_iff' := pointSet_subset

private theorem geometric : CFL.Geometric Flat :=
  ⟨Point, inferInstance, affineMatroid, ⟨affineFlatIso⟩⟩

end AG3

namespace AG3

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem flatsNodup : flats.Nodup := by decide +kernel

private theorem whitney_check :
    flats.all (fun s => (List.range 5).all fun k =>
      whitneyMask s k == whitneyExpected (rank s) k) = true := by decide +kernel

theorem whitney_eq (s : Flat) (k : Nat) :
    CFL.whitney s k = whitneyExpected (rank s.val) k := by
  classical
  let l := flats.filter fun t => incl s.val t && rank t == rank s.val + k
  let above := @Finset.filter Flat (fun t => s ≤ t ∧ grade ℕ t = grade ℕ s + k)
    (Classical.decPred _) Finset.univ
  have he : above.image Flat.val = l.toFinset := by
    ext t
    simp only [above, l, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq, le_iff_incl]
    change (∃ u : Flat, (incl s.val u.val = true ∧ rank u.val = rank s.val + k) ∧
      u.val = t) ↔ _
    constructor
    · rintro ⟨u, ⟨hu, hr⟩, rfl⟩
      exact ⟨u.property, hu, hr⟩
    · rintro ⟨ht, hi, hr⟩
      exact ⟨⟨t, ht⟩, ⟨hi, hr⟩, rfl⟩
  have hi : Function.Injective Flat.val := fun _ _ => Flat.ext
  have hfilter : CFL.whitney s k = above.card := by
    unfold CFL.whitney
    congr 1
    ext t
    simp [above]
  rw [hfilter]
  rw [← Finset.card_image_of_injective _ hi, he,
    List.toFinset_card_of_nodup (flatsNodup.filter _)]
  change whitneyMask s.val k = _
  by_cases hk : k < 5
  · exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp whitney_check _ s.property) _ (List.mem_range.mpr hk))
  · have hempty : (flats.filter fun t => incl s.val t && rank t == rank s.val + k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      have hrt := rank_le_four (⟨t, ht⟩ : Flat)
      have hn : rank t ≠ rank s.val + k := by change rank t ≤ 4 at hrt; omega
      simp [hn]
    unfold whitneyMask
    rw [hempty]
    have h := rank_le_four s
    have he : whitneyExpected (rank s.val) k = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      unfold whitneyExpected
      split <;> omega
    exact he.symm

private theorem rankUniform : CFL.RankUniform (L := Flat) := by
  intro s t hr k _
  rw [whitney_eq, whitney_eq]
  exact congrArg (fun r => whitneyExpected r k) hr

end AG3

namespace AG3

private theorem grade_eq (s : Flat) : grade ℕ s = rank s.val := rfl

private theorem points_are_flats : ∀ p : Point, pointMask p ∈ flats := by decide +kernel
private theorem points_rank : ∀ p : Point, rank (pointMask p) = 1 := by decide +kernel

private def point (p : Point) : Flat := ⟨pointMask p, points_are_flats p⟩

private theorem point_grade (p : Point) : grade ℕ (point p) = 1 := points_rank p

private theorem point_le_iff (p : Point) (s : Flat) : point p ≤ s ↔ has s.val p = true := by
  rw [le_iff_incl, incl_iff]
  constructor
  · intro h
    exact h p (by simp [point, has_pointMask])
  · intro h q hq
    have hqp : q = p := by simpa [point, has_pointMask] using hq
    simpa [hqp] using h

private theorem point_injective : Function.Injective point := by
  intro p q h
  have hq : point p ≤ point q := h.le
  simpa [point, has_pointMask] using (point_le_iff _ _).mp hq

private theorem point_isAtom (p : Point) : IsAtom (point p) := by
  rw [← bot_covBy_iff, covBy_iff]
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, ?_⟩
  · intro h
    have he := congrArg (grade ℕ) h
    rw [point_grade, grade_eq, rank_bot] at he
    omega
  · exact (points_rank p).trans (by rw [rank_bot])

private theorem rank_one_check :
    flats.all (fun s => rank s != 1 || points.any (fun p => pointMask p == s)) = true := by
  decide +kernel

private noncomputable def atomEquiv : Point ≃ CFL.Atom Flat := by
  classical
  refine Equiv.ofBijective (fun p => ⟨point p, point_isAtom p⟩) ⟨?_, ?_⟩
  · intro p q h
    exact point_injective (congrArg CFL.Atom.val h)
  · intro u
    have hu := (covBy_iff _ _).mp u.property.bot_covBy
    have hr : rank u.val.val = 1 := hu.2.trans (by rw [rank_bot])
    have hc := List.all_eq_true.mp rank_one_check _ u.val.property
    rw [hr] at hc
    simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
    obtain ⟨p, _, hp⟩ := hc
    exact ⟨p, CFL.Atom.ext (Flat.ext hp)⟩

@[simp] private theorem atomEquiv_val (p : Point) : (atomEquiv p).val = point p := rfl

private theorem atom_card : Fintype.card (CFL.Atom Flat) = 8 := by
  classical
  simpa using (Fintype.card_congr atomEquiv).symm

private theorem extending_check :
    flats.all (fun s => points.all fun p => has s p ||
      decide (rank (affineClosure (s ||| pointMask p)) = rank s + 1)) = true := by
  decide +kernel

private theorem point_extend_covers (s : Flat) (p : Point) (hp : ¬ point p ≤ s) :
    s ⋖ s ⊔ point p := by
  refine (covBy_iff _ _).mpr ⟨lt_of_le_of_ne le_sup_left ?_, ?_⟩
  · exact fun h => hp (h ▸ le_sup_right)
  · have h := List.all_eq_true.mp (List.all_eq_true.mp extending_check _ s.property) p
      (mem_points p)
    have hb : has s.val p = false := Bool.eq_false_iff.mpr (hp ∘ (point_le_iff _ _).mpr)
    simpa [hb, val_sup, point] using h

private theorem join_iff_difference {s t : Flat} (h : s ⋖ t) (p : Point) :
    s ⊔ point p = t ↔ point p ≤ t ∧ ¬ point p ≤ s := by
  constructor
  · intro e
    refine ⟨e ▸ le_sup_right, fun hs => h.ne ?_⟩
    exact (sup_eq_left.mpr hs).symm.trans e
  · rintro ⟨ht, hs⟩
    have hle : s ⊔ point p ≤ t := sup_le h.le ht
    rcases lt_or_eq_of_le hle with hlt | he
    · exact False.elim (h.2 (point_extend_covers s p hs).1 hlt)
    · exact he

private def line (z c : Point) : Flat := point z ⊔ point c

private theorem line_check : ∀ z c : Point,
    affineClosure (pointMask z ||| pointMask c) = pointMask z ||| pointMask c := by
  decide +kernel

private theorem point_le_line (p z c : Point) : point p ≤ line z c ↔ p = z ∨ p = c := by
  rw [point_le_iff, line, val_sup]
  change has (affineClosure (pointMask z ||| pointMask c)) p = true ↔ _
  rw [line_check]
  simp [has_union, has_pointMask]

private theorem point_line_cov {z c : Point} (h : z ≠ c) : point z ⋖ line z c := by
  apply point_extend_covers
  rw [point_le_iff]
  change ¬ has (pointMask z) c = true
  intro he
  exact h ((beq_iff_eq.mp ((has_pointMask z c).symm.trans he)).symm)

private def fourth (a b c : Point) : Point := ⟨(BitVec.ofNat 3 a.val ^^^ BitVec.ofNat 3 b.val ^^^
  BitVec.ofNat 3 c.val).toNat, by exact (BitVec.toFin _).isLt⟩

private def outside (a b c : Point) : Point :=
  (points.find? fun p => p != a && p != b && p != c && p != fourth a b c).getD 0

private def prefixCheck (a b c : Point) : Bool :=
  if a = b ∨ a = c ∨ b = c then true
  else
    let x := fourth a b c
    let y := outside a b c
    let tx := pointMask x ||| pointMask c
    let ty := pointMask y ||| pointMask c
    (x != a && x != b && x != c) && (y != a && y != b && y != c && y != x) &&
      (affineClosure (tx ||| pointMask a) == affineClosure (tx ||| pointMask b)) &&
      (affineClosure (ty ||| pointMask a) != affineClosure (ty ||| pointMask b))

private theorem prefix_check : ∀ a b c : Point, prefixCheck a b c = true := by
  decide +kernel

private theorem prefix_geometry {a b c : Point} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let x := fourth a b c
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
    (line x c ⊔ point a = line x c ⊔ point b) ∧
    ∃ y : Point, y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ x ∧
      line y c ⊔ point a ≠ line y c ⊔ point b := by
  dsimp
  have h := prefix_check a b c
  simp only [prefixCheck, hab, hac, hbc, or_self, ↓reduceIte, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hxa, hxb⟩, hxc⟩, ⟨⟨⟨hya, hyb⟩, hyc⟩, hyx⟩⟩, he⟩, hn⟩
  refine ⟨hxa, hxb, hxc, ?_, outside a b c, hya, hyb, hyc, hyx, ?_⟩
  · exact Flat.ext (by simpa [line, val_sup, point, line_check] using he)
  · intro e
    apply hn
    simpa [line, val_sup, point, line_check] using congrArg Flat.val e

end AG3

namespace AG3

set_option maxHeartbeats 300000
set_option Elab.async false

attribute [local irreducible] point line affineClosure


variable [LinearOrder (CFL.Atom Flat)]

variable {label : CFL.EdgeLabel Flat}
variable (minimum : CFL.MinimumAtomLabel label)
include minimum

private theorem point_line_label {z c : Point} (hzc : z ≠ c) :
    label (point z) (line z c) (point_line_cov hzc) = atomEquiv c := by
  let h := point_line_cov hzc
  obtain ⟨p, hp⟩ := atomEquiv.surjective (label _ _ h)
  have hj : point z ⊔ point p = line z c := by
    simpa [← hp] using (minimum _ _ h).1
  obtain ⟨ht, hs⟩ := (join_iff_difference h p).mp hj
  rcases (point_le_line p z c).mp ht with he | he
  · exact False.elim (hs (he ▸ le_rfl))
  · simpa [he] using hp.symm

private theorem point_outgoing_iff {z : Point} {u : CFL.Atom Flat} :
    u ∈ CFL.outgoing label (point z) ↔ u ≠ atomEquiv z := by
  rw [CFL.mem_outgoing]
  constructor
  · rintro ⟨t, h, he⟩ hz
    have hj := (minimum _ _ h).1
    rw [he, hz, atomEquiv_val, sup_idem] at hj
    exact h.ne hj
  · intro hu
    obtain ⟨p, hp⟩ := atomEquiv.surjective u
    have hpz : z ≠ p := by
      intro h
      exact hu (hp.symm.trans (congrArg atomEquiv h.symm))
    exact ⟨line z p, point_line_cov hpz, (point_line_label minimum hpz).trans hp⟩

private theorem smaller_index {a b c : CFL.Atom Flat} {z q : Point}
    (h : z ≠ q) (hlabel : label _ _ (point_line_cov h) = c)
    (earlier : ∀ u : CFL.Atom Flat, u < c ↔ u = a ∨ u = b)
    (hab : a ≠ b) (hza : atomEquiv z ≠ a) (hzb : atomEquiv z ≠ b) :
    CFL.index label (point_line_cov h) = 3 := by
  classical
  have he : ((CFL.outgoing label (point z)).filter (· < c)) = {a, b} := by
    ext u
    rw [Finset.mem_filter, point_outgoing_iff minimum, earlier]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun hu => ⟨fun hz => hu.elim (fun e => hza (hz.symm.trans e))
      (fun e => hzb (hz.symm.trans e)), hu⟩⟩
  change ((CFL.outgoing label (point z)).filter (· < label _ _ (point_line_cov h))).card + 1 = 3
  rw [hlabel, he]
  simp [hab]

/-- The two least atoms generate one or two smaller next labels according as their joins coincide. -/
private theorem smaller_line_labels {a b c : Point} {z : Point}
    (hz : z ≠ c) (ha : a ≠ z) (hb : b ≠ z) (hac : a ≠ c) (hbc : b ≠ c)
    (hab : atomEquiv a < atomEquiv b)
    (earlier : ∀ u : CFL.Atom Flat, u < atomEquiv c ↔ u = atomEquiv a ∨ u = atomEquiv b) :
    (line z c ⊔ point a = line z c ⊔ point b →
      CFL.descentSet label (point_line_cov hz) = {atomEquiv a}) ∧
    (line z c ⊔ point a ≠ line z c ⊔ point b →
      CFL.descentSet label (point_line_cov hz) = {atomEquiv a, atomEquiv b}) := by
  classical
  let s := line z c
  have han : ¬ point a ≤ s := fun h => ((point_le_line a z c).mp h).elim ha hac
  have hbn : ¬ point b ≤ s := fun h => ((point_le_line b z c).mp h).elim hb hbc
  let hA := point_extend_covers s a han
  let hB := point_extend_covers s b hbn
  have haLabel : label s (s ⊔ point a) hA = atomEquiv a := by
    have hmin : label s (s ⊔ point a) hA ≤ atomEquiv a := (minimum _ _ hA).2 _ rfl
    have haC : atomEquiv a < atomEquiv c := (earlier _).mpr (Or.inl rfl)
    rcases (earlier _).mp (lt_of_le_of_lt hmin haC) with he | he
    · exact he
    · exact False.elim ((not_le_of_gt hab) (he ▸ hmin))
  have hbComp : label s (s ⊔ point b) hB = atomEquiv a ∨
      label s (s ⊔ point b) hB = atomEquiv b :=
    (earlier _).mp (lt_of_le_of_lt ((minimum _ _ hB).2 _ rfl)
      ((earlier _).mpr (Or.inr rfl)))
  have hmem (u : CFL.Atom Flat) :
      u ∈ CFL.descentSet label (point_line_cov hz) ↔
        u ∈ CFL.outgoing label s ∧ (u = atomEquiv a ∨ u = atomEquiv b) := by
    rw [CFL.descentSet, Finset.mem_filter, point_line_label minimum hz, earlier]
  have hAout : atomEquiv a ∈ CFL.outgoing label s :=
    (CFL.mem_outgoing label).mpr ⟨_, hA, haLabel⟩
  constructor
  · intro he
    ext u
    rw [hmem, Finset.mem_singleton]
    constructor
    · rintro ⟨hout, hu | hu⟩
      · exact hu
      · rw [hu, CFL.mem_outgoing] at hout
        obtain ⟨t, ht, hlabel⟩ := hout
        have htEq : s ⊔ point b = t := by
          have hj := (minimum _ _ ht).1
          rwa [hlabel, atomEquiv_val] at hj
        have haMin := (minimum _ _ ht).2 (atomEquiv a) (he.trans htEq)
        rw [hlabel] at haMin
        exact False.elim ((not_le_of_gt hab) haMin)
    · rintro rfl
      exact ⟨hAout, Or.inl rfl⟩
  · intro he
    have hbLabel : label s (s ⊔ point b) hB = atomEquiv b := by
      rcases hbComp with ha' | hb'
      · apply False.elim
        have hj := (minimum _ _ hB).1
        rw [ha', atomEquiv_val] at hj
        exact he hj
      · exact hb'
    have hbOut : atomEquiv b ∈ CFL.outgoing label s :=
      (CFL.mem_outgoing label).mpr ⟨_, hB, hbLabel⟩
    ext u
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun hu => ⟨hu.elim (fun e => e.symm ▸ hAout)
      (fun e => e.symm ▸ hbOut), hu⟩⟩

omit minimum

/-- Every order gives two rank-one covers with index three and distinct descent counts. -/
private theorem universal_mismatch (minimum : CFL.MinimumAtomLabel label) :
    ∃ (s t s' t' : Flat) (h : s ⋖ t) (h' : s' ⋖ t'),
      grade ℕ s = 1 ∧ grade ℕ s' = 1 ∧
      CFL.index label h = 3 ∧ CFL.index label h' = 3 ∧
      CFL.descent label h = 1 ∧ CFL.descent label h' = 2 := by
  classical
  let e := Fintype.orderIsoFinOfCardEq (CFL.Atom Flat) atom_card
  let a := atomEquiv.symm (e 0)
  let b := atomEquiv.symm (e 1)
  let c := atomEquiv.symm (e 2)
  have ea : atomEquiv a = e 0 := atomEquiv.apply_symm_apply _
  have eb : atomEquiv b = e 1 := atomEquiv.apply_symm_apply _
  have ec : atomEquiv c = e 2 := atomEquiv.apply_symm_apply _
  have hab : atomEquiv a < atomEquiv b := by rw [ea, eb]; exact e.strictMono (show (0 : Fin 8) < 1 by decide)
  have hac : atomEquiv a < atomEquiv c := by rw [ea, ec]; exact e.strictMono (show (0 : Fin 8) < 2 by decide)
  have hbc : atomEquiv b < atomEquiv c := by rw [eb, ec]; exact e.strictMono (show (1 : Fin 8) < 2 by decide)
  have earlier (u : CFL.Atom Flat) : u < atomEquiv c ↔ u = atomEquiv a ∨ u = atomEquiv b := by
    obtain ⟨i, rfl⟩ := e.surjective u
    rw [ea, eb, ec, e.lt_iff_lt, e.injective.eq_iff, e.injective.eq_iff]
    have key : ∀ i : Fin 8, i < 2 ↔ i = 0 ∨ i = 1 := by decide +kernel
    exact key _
  let x := fourth a b c
  obtain ⟨hxa, hxb, hxc, hx, y, hya, hyb, hyc, _, hy⟩ :=
    prefix_geometry (ne_of_apply_ne _ hab.ne) (ne_of_apply_ne _ hac.ne) (ne_of_apply_ne _ hbc.ne)
  refine ⟨point x, line x c, point y, line y c, point_line_cov hxc, point_line_cov hyc,
    point_grade x, point_grade y, ?_, ?_, ?_, ?_⟩
  · exact smaller_index minimum hxc (point_line_label minimum hxc) earlier hab.ne
      (atomEquiv.injective.ne hxa) (atomEquiv.injective.ne hxb)
  · exact smaller_index minimum hyc (point_line_label minimum hyc) earlier hab.ne
      (atomEquiv.injective.ne hya) (atomEquiv.injective.ne hyb)
  · unfold CFL.descent
    rw [(smaller_line_labels minimum hxc hxa.symm hxb.symm (ne_of_apply_ne _ hac.ne)
      (ne_of_apply_ne _ hbc.ne) hab earlier).1 hx]
    simp
  · unfold CFL.descent
    rw [(smaller_line_labels minimum hyc hya.symm hyb.symm (ne_of_apply_ne _ hac.ne)
      (ne_of_apply_ne _ hbc.ne) hab earlier).2 hy]
    simp [hab.ne]

private theorem not_uniformDescent (minimum : CFL.MinimumAtomLabel label)
    (uniform : CoronFerroniLi.CoverUMEL (CFL.asCoverLabel label)) : False := by
  obtain ⟨s, t, s', t', hs, hs', r, r', i, i', d, d'⟩ := universal_mismatch minimum
  have he := uniform.uniformDescent hs hs' (r.trans r'.symm) (i.trans i'.symm)
  change CFL.descent label hs = CFL.descent label hs' at he
  omega

end AG3

/-- The registered affine geometry witness for Coron–Ferroni–Li Question 8.3. -/
theorem result : ¬ claim := by
  intro question
  obtain ⟨order, label, minimum, uniform⟩ :=
    @question AG3.Flat inferInstance inferInstance inferInstance inferInstance
      AG3.geometric AG3.rankUniform
  exact @AG3.not_uniformDescent order label minimum uniform

end D5.S3.Combinatorics.Poset.UMEL.CoronFerroniLiQuestion83Refutation
