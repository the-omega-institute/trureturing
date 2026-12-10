/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisRootCycles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisRootCycles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rooted cycles with two unary colour lists add distinct neighbours at selected graph sites and preserve the three-axis triangle partition function exactly. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisNineTriangleClause

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisRootCycles
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisNineTriangleClause
set_option autoImplicit false
variable {V E K R : Type}

def leftList (t : Axis) : Bool := t != 1
def rightList (t : Axis) : Bool := t != 0
def fits (x : Axis) (p : Bool → Axis) : Prop :=
  x ≠ p false ∧ p false ≠ p true ∧ p true ≠ x

private instance (x : Axis) (p : Bool → Axis) : Decidable (fits x p) := by
  unfold fits
  infer_instance

theorem unique_extension : ∀ x : Axis, ∃! p : Bool → Axis,
    fits x p ∧ leftList (p false) = true ∧ rightList (p true) = true := by
  unfold ExistsUnique
  decide +kernel

def augment (d : E → V × V) (root : K → V) : E ⊕ (K × Axis) →
    (V ⊕ (K × Bool)) × (V ⊕ (K × Bool)) :=
  Sum.elim (fun e => (.inl (d e).1,.inl (d e).2)) (fun ⟨k,i⟩ =>
    ![(.inl (root k),.inr (k,false)),(.inr (k,false),.inr (k,true)),
      (.inr (k,true),.inl (root k))] i)

def lists [Zero R] [One R] (w : V → Axis → R) : V ⊕ (K × Bool) → Axis → R :=
  Sum.elim w (fun ⟨_,b⟩ t => if (if b then rightList t else leftList t) then 1 else 0)

theorem proper_augment (d : E → V × V) (root : K → V) (a : V → Axis)
    (z : K × Bool → Axis) :
    Proper (augment d root) (Sum.elim a z) ↔ Proper d a ∧ ∀ k, fits (a (root k)) (fun b => z (k,b)) := by
  constructor
  · intro ok
    exact ⟨fun e => ok (.inl e),fun k => ⟨ok (.inr (k,0)),ok (.inr (k,1)),ok (.inr (k,2))⟩⟩
  · rintro ⟨ok,rows⟩ (e|⟨k,i⟩)
    · exact ok e
    · obtain ⟨h₀,h₁,h₂⟩ := rows k
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂

theorem feasible_iff (d : E → V × V) (root : K → V) :
    (∃ a, ∀ e, Legal (triangle (augment d root) e) a) ↔
    ∃ a, ∀ e, Legal (triangle d e) a := by
  rw [feasible,feasible]
  constructor
  · rintro ⟨a,ok⟩
    exact ⟨fun v => a (.inl v),fun e => ok (.inl e)⟩
  · rintro ⟨a,ok⟩
    classical
    let p (k : K) := Classical.choose (unique_extension (a (root k))).exists
    refine ⟨Sum.elim a (Function.uncurry p),(proper_augment ..).mpr ⟨ok,?_⟩⟩
    exact fun k => (Classical.choose_spec (unique_extension (a (root k))).exists).1

private theorem list_mass [CommRing R] (x : Axis) :
    (∑ p : Bool → Axis, if fits x p then
        (if leftList (p false) then (1:R) else 0) * (if rightList (p true) then 1 else 0) else 0) = 1 := by
  classical
  obtain ⟨p,⟨hp,hl,hr⟩,only⟩ := unique_extension x
  rw [Fintype.sum_eq_single p]
  · simp [hp,hl,hr]
  · intro q ne
    by_cases h : fits x q <;> simp [h]
    by_cases l : leftList (q false) = true <;> simp [l]
    by_cases r : rightList (q true) = true
    · exact (ne (only q ⟨h,l,r⟩)).elim
    · simp [r]

open scoped Classical in
theorem preserves [Fintype V] [Fintype E] [Fintype K] [CommRing R]
    (d : E → V × V) (root : K → V) (w : V → Axis → R) :
    triangleSum (augment d root) (lists w) = triangleSum d w := by
  classical
  let : DecidableEq (V ⊕ (K × Bool)) := Classical.decEq _
  let : DecidableEq (K × Bool) := Classical.decEq _
  let mass (a : V ⊕ (K × Bool) → Axis) :=
    if Proper (augment d root) a then ∏ s, lists w s (a s) else 0
  rw [colors,colors]
  change (∑ a, mass a) = _
  rw [←(Equiv.sumArrowEquivProdArrow V (K × Bool) Axis).symm.sum_comp mass,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  let factor (k : K) (p : Bool → Axis) := ∏ b : Bool, lists w (.inr (k,b)) (p b)
  let row (k : K) (p : Bool → Axis) : R := if fits (a (root k)) p then factor k p else 0
  let block (z : K × Bool → Axis) := mass (Sum.elim a z)
  change (∑ z, block z) = _
  rw [←(Equiv.curry K Bool Axis).symm.sum_comp block]
  by_cases ok : Proper d a
  · rw [ite_eq_left ok]
    have one : (∏ k, ∑ p, row k p) = 1 := by
      apply prod_eq_one
      intro k _
      simpa only [row,factor,Fintype.prod_bool,lists,Sum.elim_inr,ite_true,Bool.false_eq_true,
        ite_false,mul_comm] using list_mass (R:=R) (a (root k))
    calc
      _ = ∑ z : K → Bool → Axis, (∏ s, w s (a s)) * ∏ k, row k (z k) := by
        apply sum_congr rfl
        intro z _
        change (if Proper (augment d root) (Sum.elim a (Function.uncurry z)) then _ else 0) = _
        rw [proper_augment, Fintype.prod_sum_type,Fintype.prod_prod_type]
        dsimp only [row]
        rw [Fintype.prod_ite_zero]
        by_cases good : ∀ k, fits (a (root k)) (z k)
        · rw [ite_eq_left ⟨ok,good⟩,ite_eq_left good]
          rfl
        · rw [ite_eq_right (fun h => good h.2),ite_eq_right good,mul_zero]
      _ = _ := by rw [←mul_sum,←Fintype.prod_sum,one,mul_one]
  · rw [ite_eq_right ok]
    apply sum_eq_zero
    intro z _
    change (if Proper (augment d root) (Sum.elim a (Function.uncurry z)) then _ else 0) = _
    simp [proper_augment,ok]

open ExactOnePermutationFormula ExactOnePermanentProjection in
theorem permanent [Fintype K] [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (root : K → Site (varCount n) (clauses n)) :
    triangleSum (augment (ends (formula n)) root) (lists (weight (entry A ∘ (varIndex n).symm))) =
      A.permanent := (preserves ..).trans (KleinOctantSATAxisNineTriangleClause.permanent A)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisRootCycles
