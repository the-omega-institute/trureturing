/- GID: D5/S3/Geometry/AngularReadouts/ResidueReflectionParity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ResidueReflectionParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reflection pairs all nonzero normalized witnesses of any mixed-gap check list. One scan decides parity, and in characteristic two the invariant weighted sum retains only the feasible zero assignment. -/
import D5.S3.Geometry.AngularReadouts.StarQuotientWeights

namespace D5.S3.Geometry.AngularReadouts.ResidueReflectionParity
open MixedStarGaps StarQuotientWeights
set_option autoImplicit false
abbrev Z := Fin 9
variable {V R : Type}

def zeroPass (qs : List (Check V)) := qs.all (fun q => decide (allows q.gap 0))

private theorem zero_value (v : Option V) : value (fun _ : V => (0:Z)) v=0 := by cases v <;> rfl

theorem zero_iff (qs : List (Check V)) : zeroPass qs=true ↔ ∀ q ∈ qs, passes (fun _ => 0) q := by
  simp [zeroPass,passes,zero_value]

private theorem neg_value (c : V → Z) (v : Option V) : value (fun i => -c i) v = -value c v := by
  cases v <;> simp [value]

private def negate (qs : List (Check V)) (c : Original qs) : Original qs :=
  ⟨fun i => -c.val i, fun q h => by
    have hit := (sign q.gap (value c.val q.dst-value c.val q.src)).mpr (c.property q h)
    simpa only [passes,neg_value,neg_sub_neg,neg_sub] using hit⟩

def mirror (qs : List (Check V)) : Original qs ≃ Original qs where
  toFun := negate qs
  invFun := negate qs
  left_inv c := Subtype.ext (funext (fun i => neg_neg (c.val i)))
  right_inv c := Subtype.ext (funext (fun i => neg_neg (c.val i)))

@[simp] theorem mirror_twice (qs : List (Check V)) (c : Original qs) : mirror qs (mirror qs c)=c := (mirror qs).left_inv c

theorem fixed (qs : List (Check V)) (c : Original qs) : mirror qs c=c ↔ c.val=fun _ => 0 := by
  have onlyZero : ∀ x : Z, -x=x ↔ x=0 := by decide
  constructor
  · intro h
    exact funext (fun i => (onlyZero _).mp (congrFun (congrArg Subtype.val h) i))
  · intro h
    exact Subtype.ext (funext (fun i => (onlyZero _).mpr (congrFun h i)))

open scoped Classical in
theorem paired [Fintype V] [DecidableEq V] [CommSemiring R] (qs : List (Check V)) (W : (V → Z) → R)
    (symm : ∀ c : Original qs, W (mirror qs c).val = W c.val) :
    ∃ halves : R, (∑ c : Original qs, W c.val) = (if zeroPass qs then W (fun _ => 0) else 0) + 2*halves := by
  classical
  let rank := Fintype.equivFin (Original qs)
  let pick (c : Original qs) := if rank c < rank (mirror qs c) then W c.val else 0
  let single (c : Original qs) := if c.val=(fun _ => 0) then W c.val else 0
  have split (c : Original qs) : W c.val = single c + pick c + pick (mirror qs c) := by
    rcases lt_trichotomy (rank c) (rank (mirror qs c)) with lo|eq|hi
    · have ne : c.val≠(fun _ => 0) := fun z => lt_irrefl _ ((fixed qs c).mpr z ▸ lo)
      simp [pick,single,mirror_twice,lo,not_lt_of_gt lo,ne]
    · have h := (rank.injective eq).symm
      simp [pick,single,h,(fixed qs c).mp h]
    · have ne : c.val≠(fun _ => 0) := fun z => lt_irrefl _ ((fixed qs c).mpr z ▸ hi)
      simp [pick,single,mirror_twice,hi,not_lt_of_gt hi,ne,symm]
  have fixed_mass : (∑ c, single c) = if zeroPass qs then W (fun _ => 0) else 0 := by
    by_cases h : zeroPass qs=true
    · let z : Original qs := ⟨fun _ => 0,(zero_iff qs).mp h⟩
      have same (c : Original qs) : c.val=(fun _ => 0) ↔ c=z := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      simp [single,same,h,z]
    · have no (c : Original qs) : c.val ≠ (fun _ => 0) := fun eq => h ((zero_iff qs).mpr (eq ▸ c.property))
      simp [single,no,h]
  refine ⟨∑ c, pick c,?_⟩
  calc
    _ = ∑ c, (single c + pick c + pick (mirror qs c)) := Finset.sum_congr rfl (fun c _ => split c)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,(mirror qs).sum_comp, fixed_mass,two_mul,add_assoc]

open scoped Classical in
theorem parity [Fintype V] [DecidableEq V] (qs : List (Check V)) :
    Fintype.card (Original qs) % 2 = (zeroPass qs).toNat := by
  obtain ⟨h,eq⟩ := paired qs (fun _ => (1:ℕ)) (fun _ => rfl)
  simp only [← Fintype.card_eq_sum_ones] at eq
  cases hz : zeroPass qs <;> simp [hz] at eq ⊢ <;> omega

open scoped Classical in
theorem char_two [Fintype V] [DecidableEq V] [CommSemiring R] [CharP R 2] (qs : List (Check V)) (w : V → Z → R)
    (symm : ∀ i x, w i (-x)=w i x) :
    (∑ c : Original qs, ∏ i, w i (c.val i)) = if zeroPass qs then ∏ i, w i 0 else 0 := by
  have invariant (c : Original qs) : (∏ i, w i ((mirror qs c).val i)) = ∏ i, w i (c.val i) :=
    Finset.prod_congr rfl (fun i _ => symm i _)
  obtain ⟨_,eq⟩ := paired qs (fun c => ∏ i, w i (c i)) invariant
  have two : (2:R)=0 := by exact_mod_cast CharP.cast_eq_zero R 2
  simpa only [two,zero_mul,add_zero] using eq

end D5.S3.Geometry.AngularReadouts.ResidueReflectionParity
