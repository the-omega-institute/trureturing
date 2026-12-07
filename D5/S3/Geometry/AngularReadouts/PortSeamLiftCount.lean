/- GID: D5/S3/Geometry/AngularReadouts/PortSeamLiftCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PortSeamLiftCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Disjoint pairings of port triangles with arbitrary edge permutations consume exactly two bits per seam from the fifteen independent lift bits per block. -/
import D5.S3.Geometry.AngularReadouts.PortTraceCoordinates
import Mathlib.Data.Fintype.Perm

namespace D5.S3.Geometry.AngularReadouts.PortSeamLiftCount
open TetrahedralPortBlock PortBlockEdgeLift PortTraceCoordinates
set_option autoImplicit false

/-- Both occurrences of each seam and every unpaired port are listed once. -/
structure Layout (B M U : Type*) where
  slot : ((M × Bool) ⊕ U) ≃ (B × Fin 4)
  perm : M → Equiv.Perm (Fin 3)

variable {B M U : Type*} (L : Layout B M U)
abbrev Code (M U : Type*) := (M × Bool) ⊕ U

def chart (z : Bool) (a : Bits) : Tri := ![a 0,a 1,z ^^ a 0 ^^ a 1]
def reroute (s : Equiv.Perm (Fin 3)) (z : Bool) (a : Bits) : Bits :=
  fun i => chart z a (s i.castSucc)

private theorem perm_chart : ∀ (s : Equiv.Perm (Fin 3)) (z : Bool) (a : Bits),
    chart z (reroute s z a) = (chart z a) ∘ s := by decide +kernel

variable (F : B → Cell → Faces) (h : ∀ b, compatible (F b))
abbrev Section := (b : B) → Lift (F b)
abbrev Data (B M U : Type*) := (B → Core) × (M → Bits) × (U → Bits)

def value (j : Code M U) := F (L.slot j).1 (some ((L.slot j).2,2)) 0
def faceAgreement := ∀ m : M, value L F (.inl (m,true)) = value L F (.inl (m,false))

def portBits (E : Section F) (j : Code M U) :=
  read (E (L.slot j).1).val (L.slot j).2

def fullTrace (E : Section F) (j : Code M U) :=
  boundary (E (L.slot j).1).val (L.slot j).2

def glued (E : Section F) := ∀ m : M,
  fullTrace L F E (.inl (m,true)) = (fullTrace L F E (.inl (m,false))) ∘ L.perm m

private theorem trace_chart (E : Section F) (j : Code M U) :
    fullTrace L F E j = chart (value L F j) (portBits L F E j) :=
  complete_trace _ _ _

theorem glued_iff (same : faceAgreement L F) (E : Section F) :
    glued L F E ↔ ∀ m, portBits L F E (.inl (m,true)) =
      reroute (L.perm m) (value L F (.inl (m,false))) (portBits L F E (.inl (m,false))) := by
  constructor
  · intro g m
    funext i
    have eq := congrFun (g m) i.castSucc
    rw [trace_chart L F E (.inl (m,false))] at eq
    exact eq
  · intro g m
    rw [trace_chart,trace_chart,same m,g m,perm_chart]

private def assign (d : Data B M U) : Code M U → Bits
  | .inr u => d.2.2 u
  | .inl (m,false) => d.2.1 m
  | .inl (m,true) => reroute (L.perm m) (value L F (.inl (m,false))) (d.2.1 m)

def liftData (d : Data B M U) : Section F := fun b =>
  (coordinates (F b) (h b)).symm (d.1 b,fun p => assign L F d (L.slot.symm (b,p)))

private theorem read_data (d : Data B M U) (j : Code M U) :
    portBits L F (liftData L F h d) j = assign L F d j := by
  have eq := (coordinates _ (h (L.slot j).1)).apply_symm_apply
    (d.1 (L.slot j).1,fun p => assign L F d (L.slot.symm ((L.slot j).1,p)))
  have t := congrFun (congrArg Prod.snd eq) (L.slot j).2
  change portBits L F (liftData L F h d) j = assign L F d (L.slot.symm (L.slot j)) at t
  rwa [L.slot.symm_apply_apply] at t

private def decode (E : Section F) : Data B M U :=
  (fun b => core (seed (E b).val),fun m => portBits L F E (.inl (m,false)),
    fun u => portBits L F E (.inr u))

def seamEquiv (same : faceAgreement L F) : {E : Section F // glued L F E} ≃ Data B M U where
  toFun E := decode L F E.val
  invFun d := ⟨liftData L F h d,(glued_iff L F same _).2 (fun m => by
    simp only [read_data]; rfl)⟩
  left_inv E := by
    apply Subtype.ext
    funext b
    apply (coordinates _ (h b)).injective
    change (coordinates _ (h b)) ((coordinates _ (h b)).symm _) = _
    rw [Equiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext p
    let j := L.slot.symm (b,p)
    have hj : L.slot j = (b,p) := L.slot.apply_symm_apply _
    have ha : assign L F (decode L F E.val) j = portBits L F E.val j := by
      rcases j with ⟨m,d⟩ | u
      · cases d
        · rfl
        · exact ((glued_iff L F same _).1 E.property m).symm
      · rfl
    change assign L F (decode L F E.val) j = read (E.val b).val p
    rw [ha,portBits,hj]
  right_inv d := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext b
      exact congrArg Prod.fst ((coordinates _ (h b)).apply_symm_apply _)
    · funext m
      exact read_data L F h d (.inl (m,false))
    · funext u
      exact read_data L F h d (.inr u)

include h in
open scoped Classical in
theorem lift_count [Fintype B] [Fintype M] [Fintype U] (same : faceAgreement L F) :
    Fintype.card {E : Section F // glued L F E} =
      2 ^ (15 * Fintype.card B - 2 * Fintype.card M) := by
  rw [Fintype.card_congr (seamEquiv L F h same)]
  have slots := Fintype.card_congr L.slot
  simp [Fintype.card_sum,Fintype.card_prod] at slots
  have exponent : 15 * Fintype.card B - 2 * Fintype.card M =
      7 * Fintype.card B + 2 * Fintype.card M + 2 * Fintype.card U := by omega
  rw [exponent]
  have hc : Fintype.card Core = 2^7 := by simp [Core,Bits,Fintype.card_pi]
  have ht : Fintype.card Bits = 2^2 := by simp [Bits,Fintype.card_pi]
  simp only [Data,Fintype.card_prod,Fintype.card_fun,hc,ht,← pow_mul,← pow_add]
  congr 1
  all_goals omega

private theorem even_faces (e : Edges) : even (faces e) := by
  unfold even
  revert e
  decide +kernel

private theorem perm_parity : ∀ (s : Equiv.Perm (Fin 3)) (v : Tri),
    parity (v ∘ s) = parity v := by decide +kernel

theorem necessary (E : Section F) (g : glued L F E) :
    (∀ b, compatible (F b)) ∧ faceAgreement L F := by
  constructor
  · intro b
    have hl := (E b).property
    constructor
    · intro c
      rw [← hl.1 c]
      exact even_faces _
    · intro p s
      rw [← hl.1 (some (p,s)), ← hl.1 (previous p s).1]
      change parity ((E b).val (some (p,s))).1 = _
      rw [hl.2 p s]
      rfl
  · have val (j : Code M U) : parity (fullTrace L F E j) = value L F j :=
      congrFun ((E (L.slot j).1).property.1 (some ((L.slot j).2,2))) 0
    intro m
    rw [← val, ← val, g m, perm_parity]

open scoped Classical in
theorem fiber_count [Fintype B] [Fintype M] [Fintype U] :
    Fintype.card {E : Section F // glued L F E} =
      if (∀ b, compatible (F b)) ∧ faceAgreement L F then
        2 ^ (15 * Fintype.card B - 2 * Fintype.card M) else 0 := by
  classical
  split_ifs with ok
  · exact lift_count L F ok.1 ok.2
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun E => ok (necessary L F E.val E.property)⟩

open scoped Classical in
/-- Weights reading only face labels have the same global normalization.
    The indexing type may encode constraints, input weights and repeated labels. -/
theorem weighted_sum {W R : Type*} [Fintype W] [AddCommMonoid R]
    [Fintype B] [Fintype M] [Fintype U] (family : W → B → Cell → Faces) (weight : W → R) :
    (∑ w : W, ∑ _ : {E : Section (family w) // glued L (family w) E}, weight w) =
      (2 ^ (15 * Fintype.card B - 2 * Fintype.card M) : ℕ) •
        ∑ w : W, if (∀ b, compatible (family w b)) ∧ faceAgreement L (family w)
          then weight w else 0 := by
  classical
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_const, Finset.card_univ, fiber_count]
  split_ifs <;> simp

end D5.S3.Geometry.AngularReadouts.PortSeamLiftCount
