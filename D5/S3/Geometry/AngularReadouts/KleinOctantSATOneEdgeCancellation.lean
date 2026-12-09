/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATOneEdgeCancellation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATOneEdgeCancellation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A support with two different perfect matchings admits exact cancellation by changing one unit entry to a negative rational. Its numerator and denominator are bounded by the factorial of the matrix order. A unique matching survives any support-preserving weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMatrixReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATOneEdgeCancellation
set_option autoImplicit false

open KleinOctantSATMatrixReadout Finset
variable {q : ℕ}
abbrev Edge (q : ℕ) := Fin q × Fin q
abbrev Mask (q : ℕ) := Fin q → Fin q → Bool
abbrev Perm (q : ℕ) := Equiv.Perm (Fin q)

def matchings (E : Mask q) := univ.filter fun p : Perm q => ∀ j, E (p j) j=true

/-- Assign one rational to the distinguished cell, one to other allowed cells, zero elsewhere. -/
def marked (E : Mask q) (e : Edge q) (t : ℚ) : Board q := fun i j =>
  if E i j then (if (i,j)=e then t else 1) else 0

def through (E : Mask q) (e : Edge q) := (matchings E).filter fun p => p e.2=e.1
def around (E : Mask q) (e : Edge q) := (matchings E).filter fun p => p e.2≠e.1

theorem marked_support (E : Mask q) (e : Edge q) {t : ℚ} (ht : t≠0) (i j) :
    marked E e t i j≠0 ↔ E i j=true := by
  by_cases he : (i,j)=e <;> cases h : E i j <;> simp [marked,h,he,ht]

private theorem marked_term (E : Mask q) (e : Edge q) (t : ℚ) (p : Perm q) :
    (∏ j, marked E e t (p j) j)=
      if p∈matchings E then (if p e.2=e.1 then t else 1) else 0 := by
  classical
  by_cases h : ∀ j, E (p j) j=true
  · simp only [matchings,mem_filter,mem_univ,true_and,h,ite_true,marked]
    rw [prod_eq_single e.2]
    · simp [Prod.ext_iff]
    · intro j _ ne
      simp [Prod.ext_iff,ne]
    · simp
  · obtain ⟨j,bad⟩ := not_forall.mp h
    have no : p∉matchings E := by simpa [matchings] using h
    simp only [no,ite_false]
    exact prod_eq_zero (mem_univ j) (by simp [marked,bad])

theorem affine (E : Mask q) (e : Edge q) (t : ℚ) :
    value (marked E e t)=(through E e).card*t+(around E e).card := by
  classical
  rw [permanent,Matrix.permanent]
  simp_rw [marked_term]
  rw [←sum_filter]
  simp [Finset.sum_ite,through,around]

/-- Two distinct matchings supply a separating cell. Counts through and around it
give a nonzero negative rational that cancels the entire grid value. -/
theorem cancel_two (E : Mask q) {p r : Perm q} (hp : p∈matchings E) (hr : r∈matchings E)
    (ne : p≠r) : ∃ (e : Edge q) (a b : ℕ), 0<a ∧ 0<b ∧ a≤q.factorial ∧ b≤q.factorial ∧
      E e.1 e.2=true ∧ value (marked E e (-(a:ℚ)/b))=0 := by
  classical
  obtain ⟨j,h⟩ : ∃ j, p j≠r j := Classical.byContradiction fun none =>
    ne (Equiv.ext fun j => Classical.byContradiction fun bad => none ⟨j,bad⟩)
  let e : Edge q := (p j,j)
  have u : p∈through E e := mem_filter.mpr ⟨hp,rfl⟩
  have v : r∈around E e := mem_filter.mpr ⟨hr,Ne.symm h⟩
  have b := card_pos.mpr ⟨p,u⟩
  have a := card_pos.mpr ⟨r,v⟩
  have bound (s : Finset (Perm q)) : s.card≤q.factorial := by
    simpa [Fintype.card_perm] using s.card_le_univ
  refine ⟨e,_,_,a,b,bound _,bound _,(mem_filter.mp hp).2 j,?_⟩
  rw [affine]
  have nz : ((through E e).card:ℚ)≠0 := Nat.cast_ne_zero.mpr b.ne'
  field_simp
  ring

def sameSupport (E : Mask q) (A : Board q) := ∀ i j, A i j≠0 ↔ E i j=true

private theorem term_ne (A : Board q) (E : Mask q) (hs : sameSupport E A) (p : Perm q) :
    (∏ j, A (p j) j)≠0 ↔ p∈matchings E := by
  simp only [Finset.prod_ne_zero_iff,mem_univ,forall_const,matchings,mem_filter,true_and]
  exact forall_congr' fun j => hs (p j) j

theorem unique_nonzero (A : Board q) (E : Mask q) (hs : sameSupport E A)
    {p : Perm q} (only : matchings E={p}) : value A≠0 := by
  rw [permanent,Matrix.permanent,Finset.sum_eq_single p]
  · exact (term_ne A E hs p).2 (by simp [only])
  · intro r _ ne
    exact not_ne_iff.mp (fun h => ne (by simpa [only] using (term_ne A E hs r).1 h))
  · simp

theorem no_match_zero (A : Board q) (E : Mask q) (hs : sameSupport E A)
    (none : matchings E=∅) : value A=0 := by
  rw [permanent,Matrix.permanent]
  exact sum_eq_zero fun p _ => not_ne_iff.mp (fun h => by simpa [none] using (term_ne A E hs p).1 h)

/-- A support forces a nonzero readout for every rational labeling exactly when
it admits a unique perfect matching. -/
theorem always_nonzero_iff (E : Mask q) :
    (∀ A : Board q, sameSupport E A → value A≠0) ↔ (matchings E).card=1 := by
  classical
  constructor
  · intro robust
    by_contra ne
    by_cases h : (matchings E).card=0
    · have hs : sameSupport E (boolean E) := by
        intro i j
        cases eq : E i j <;> simp [boolean,eq]
      exact robust _ hs (no_match_zero _ E hs (card_eq_zero.mp h))
    · obtain ⟨p,hp,r,hr,diff⟩ := one_lt_card.mp (by omega : 1<(matchings E).card)
      obtain ⟨e,a,b,ha,hb,_,_,_,zero⟩ := cancel_two E hp hr diff
      exact robust _ (marked_support E e (div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne')) (Nat.cast_ne_zero.mpr hb.ne'))) zero
  · rintro one A hs
    obtain ⟨p,only⟩ := card_eq_one.mp one
    exact unique_nonzero A E hs only

/-- A numerator or denominator bounded by q! fits into at most q²+1 binary digits. -/
theorem binary_bound {a : ℕ} (h : a≤q.factorial) : a<2^(q*q+1) := by
  have z := (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le q)
  rw [←pow_mul] at z
  exact (h.trans (q.factorial_le_pow.trans z)).trans_lt (Nat.pow_lt_pow_succ (by decide))

theorem empty_value (A : Board 0) : value A=1 := (permanent A).trans Matrix.permanent_isEmpty

theorem one_value (A : Board 1) : value A=A 0 0 :=
  (permanent A).trans (Matrix.permanent_eq_elem_of_subsingleton A 0)

/-- On the full 2×2 support the two matching monomials are -1 and +1. -/
theorem two_cancel : value (marked (q:=2) (fun _ _ => true) (0,0) (-1))=0 := by
  rw [affine]
  have used : (through (q:=2) (fun _ _ => true) (0,0)).card=1 := by decide +kernel
  have skipped : (around (q:=2) (fun _ _ => true) (0,0)).card=1 := by decide +kernel
  norm_num [used,skipped]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATOneEdgeCancellation
