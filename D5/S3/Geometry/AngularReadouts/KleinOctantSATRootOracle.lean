/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRootOracle
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRootOracle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A unique rational zero of the physical marked-edge readout is an exact oracle answer. Two matching counts determine that answer, including zero slope, with bounded binary numerators and denominators. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATOneEdgeCancellation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRootOracle
set_option autoImplicit false

open KleinOctantSATOneEdgeCancellation KleinOctantSATMatrixReadout Finset
variable {q : ℕ}
abbrev Query (q : ℕ) := Mask q × Edge q

def remove (E : Mask q) (e : Edge q) : Mask q := fun i j => E i j && decide ((i,j)≠e)
def force (E : Mask q) (e : Edge q) : Mask q := fun i j => E i j && decide (j=e.2 → i=e.1)

private theorem at_edge (p : Perm q) (e : Edge q) :
    (∀ j, (p j,j)≠e) ↔ p e.2≠e.1 := by
  rcases e with ⟨i,k⟩
  constructor
  · exact fun h eq => h k (Prod.ext eq rfl)
  · rintro ne j eq
    obtain rfl : j=k := congrArg Prod.snd eq
    exact ne (congrArg Prod.fst eq)

theorem remove_eq (E : Mask q) (e : Edge q) : matchings (remove E e)=around E e := by
  ext p
  simp [matchings,remove,around,forall_and,at_edge]

theorem force_eq (E : Mask q) (e : Edge q) : matchings (force E e)=through E e := by
  ext p
  simp [matchings,force,through,forall_and]
  intro _
  exact ⟨fun h => (h e.2).resolve_left (not_not_intro rfl),fun h j => by by_cases eq : j=e.2 <;> simp_all⟩

theorem counts (E : Mask q) (e : Edge q) :
    (through E e).card+(around E e).card=(matchings E).card :=
  card_filter_add_card_filter_not _

/-- A missing answer means the physical affine readout has no unique rational root. -/
def response (x : Query q) : Option ℚ :=
  let b := (through x.1 x.2).card
  let a := (around x.1 x.2).card
  if b=0 then none else some (-(a:ℚ)/b)

theorem response_spec (E : Mask q) (e : Edge q) (t : ℚ) :
    response (E,e)=some t ↔ value (marked E e t)=0 ∧
      ∀ u, value (marked E e u)=0 → u=t := by
  simp only [affine]
  let a : ℚ := (around E e).card
  let b : ℚ := (through E e).card
  by_cases h : (through E e).card=0
  · simp [response,h]
    exact fun z => ⟨z,t+1,by linarith⟩
  · have hb : b≠0 := Nat.cast_ne_zero.mpr h
    simp only [response,h,ite_false,Option.some.injEq]
    change -a/b=t ↔ b*t+a=0 ∧ ∀ u, b*u+a=0 → u=t
    have iff (u : ℚ) : -a/b=u ↔ b*u+a=0 := by rw [div_eq_iff hb]; constructor <;> intro eq <;> linarith only [eq, mul_comm b u]
    exact ⟨fun eq => ⟨(iff t).1 eq,fun u hu => ((iff u).2 hu).symm.trans eq⟩,fun h => (iff t).2 h.1⟩

theorem count_bound (s : Finset (Perm q)) : s.card≤q.factorial := by
  simpa [Fintype.card_perm] using s.card_le_univ

theorem answer_bits (x : Query q) {t : ℚ} (h : response x=some t) :
    ∃ a b : ℕ, 0<b ∧ a<2^(q*q+1) ∧ b<2^(q*q+1) ∧ t= -(a:ℚ)/b := by
  simp only [response] at h
  split at h
  · contradiction
  · rename_i nz
    exact ⟨_,_,Nat.pos_of_ne_zero nz,binary_bound (count_bound _),binary_bound (count_bound _),(Option.some.inj h).symm⟩

/-- Recover the root by counting the original mask and the mask with the cell deleted. -/
def fromCounts (total skipped : ℕ) : Option ℚ :=
  if total=skipped then none else some (-(skipped:ℚ)/(total-skipped : ℕ))

theorem two_counts (E : Mask q) (e : Edge q) :
    fromCounts (matchings E).card (matchings (remove E e)).card=response (E,e) := by
  rw [remove_eq,←counts E e]
  simp [fromCounts,response]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATRootOracle
