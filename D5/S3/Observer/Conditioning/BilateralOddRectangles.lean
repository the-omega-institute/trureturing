/- GID: D5/S3/Observer/Conditioning/BilateralOddRectangles
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/BilateralOddRectangles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The inner-product zero set is a largest bilateral Boolean mask without a primitive four-corner rectangle. -/
import Mathlib.Tactic

namespace D5.S3.Observer.Conditioning.BilateralOddRectangles

abbrev Word (n : ℕ) := Finset (Fin n)
abbrev Mask (n : ℕ) := Word n → Finset (Word n)

/-- The bilateral Boolean inner product, lifted to the integer zero or one. -/
def role {n : ℕ} (r x : Word n) : ℤ := ((x∩r).card%2 : ℕ)

/-- Total retained ports, summing over the right register. -/
def retained {n : ℕ} (M : Mask n) : ℕ := ∑ r,(M r).card

/-- An aligned pair of left-register edges whose four integer roles have primitive contrast. -/
def Primitive {n : ℕ} (M : Mask n) : Prop :=
  ∃ (r s : Word n) (i : Fin n) (x y : Word n), r≠s ∧ i∉x ∧ i∉y ∧
    x∈M r ∧ insert i x∈M r ∧ y∈M s ∧ insert i y∈M s ∧
    |(role r (insert i x)-role r x)-(role s (insert i y)-role s y)|=1

private theorem insert_role {n : ℕ} (r x : Word n) (i : Fin n) (h : i∉x) :
    role r (insert i x)=if i∈r then 1-role r x else role r x := by
  by_cases hr : i∈r
  · simp only [role,ite_eq_left hr,Finset.insert_inter_of_mem hr]
    rw [Finset.card_insert_of_notMem (by simp [h]), Nat.add_mod]
    have rem := Nat.mod_lt (x∩r).card (by decide : 0<2)
    rcases (show (x∩r).card%2=0 ∨ (x∩r).card%2=1 by omega) with e|e <;> rw [e] <;> norm_num
  · simp [role,hr,Finset.insert_inter_of_notMem hr]

private theorem bits {n} (r x : Word n) : role r x=0 ∨ role r x=1 := by unfold role; omega

private def flip {n} (i : Fin n) (x : Word n) : Word n :=
  if i∈x then x.erase i else insert i x

private theorem flip_twice {n} (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  by_cases h : i∈x
  · simp [flip,h,Finset.insert_erase h]
  · simp [flip,h]

private theorem edge {n} (S : Finset (Word n)) (i : Fin n)
    (large : Fintype.card (Word n)<2*S.card) :
    ∃ x, i∉x ∧ x∈S ∧ insert i x∈S := by
  classical
  by_contra! none
  have dis : Disjoint S (S.image (flip i)) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    by_cases h : i∈x
    · have hy' : x.erase i∈S := by simpa [flip,h] using hy
      exact none _ (Finset.notMem_erase i x) hy' (by simpa [Finset.insert_erase h] using hx)
    · exact none _ h hx (by simpa [flip,h] using hy)
  have bound := Finset.card_le_univ (S∪S.image (flip i))
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (flip_twice i).injective] at bound
  omega

private theorem two_rows {n} (M : Mask n) (r s : Word n) (rs : r≠s)
    (hr : Fintype.card (Word n)<2*(M r).card) (hs : Fintype.card (Word n)<2*(M s).card) :
    Primitive M := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ¬(i∈r ↔ i∈s) := by
    by_contra! h
    exact rs (Finset.ext h)
  obtain ⟨x,ix,hx,fx⟩ := edge (M r) i hr
  obtain ⟨y,iy,hy,fy⟩ := edge (M s) i hs
  refine ⟨r,s,i,x,y,rs,ix,iy,hx,fx,hy,fy,?_⟩
  rw [insert_role _ _ _ ix,insert_role _ _ _ iy]
  rcases bits r x with a|a <;> rcases bits s y with b|b <;>
    by_cases ir : i∈r <;> by_cases is : i∈s <;> simp_all

private theorem upper {n} (M : Mask n) (no : ¬Primitive M) :
    2*retained M ≤ Fintype.card (Word n)*Fintype.card (Word n)+Fintype.card (Word n) := by
  classical
  let N := Fintype.card (Word n)
  obtain ⟨r,hr⟩ : ∃ r : Word n, ∀ s : Word n, s≠r → 2*(M s).card≤N := by
    by_cases ex : ∃ r, N<2*(M r).card
    · obtain ⟨r,h⟩ := ex
      exact ⟨r,fun s ne => le_of_not_gt fun bad => no (two_rows M r s ne.symm h bad)⟩
    · exact ⟨∅,fun s _ => le_of_not_gt fun bad => ex ⟨s,bad⟩⟩
  have uniform (s : Word n) : 2*(M s).card ≤ N+(if s=r then N else 0) := by
    by_cases e : s=r
    · simpa [e,two_mul,N] using Nat.add_le_add (Finset.card_le_univ (M r)) (Finset.card_le_univ (M r))
    · simpa [e] using hr s e
  have sum := Finset.sum_le_sum (fun s (_ : s∈Finset.univ) => uniform s)
  simpa [retained,Finset.mul_sum,Finset.sum_add_distrib,N] using sum

private def zeros {n : ℕ} (r : Word n) : Finset (Word n) := Finset.univ.filter (fun x => role r x=0)

private theorem zero_size {n} (r : Word n) (hr : r≠∅) :
    2*(zeros r).card=Fintype.card (Word n) := by
  classical
  obtain ⟨i,ir⟩ := Finset.nonempty_iff_ne_empty.mpr hr
  have transform (x : Word n) : role r (flip i x)=1-role r x := by
    by_cases h : i∈x
    · have e := insert_role r (x.erase i) i (Finset.notMem_erase i x)
      rw [Finset.insert_erase h] at e
      simp only [flip,ite_eq_left h,ite_eq_left ir] at *
      omega
    · simp [flip,h,insert_role r x i h,ir]
  have img : (zeros r).image (flip i)=Finset.univ.filter (fun x => role r x≠0) := by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have v : role r y=0 := (Finset.mem_filter.mp hy).2
      rw [transform,v];norm_num
    · intro h
      refine ⟨flip i x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,flip_twice i x⟩
      rw [transform,(bits r x).resolve_left h];norm_num
  have sum := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x => role r x=0)
  rw [←img,Finset.card_image_of_injective _ (flip_twice i).injective] at sum
  change (zeros r).card+(zeros r).card=Fintype.card (Word n) at sum
  omega

private theorem attained (n : ℕ) : ¬Primitive (zeros (n:=n)) ∧
    2*retained (zeros (n:=n))=Fintype.card (Word n)*Fintype.card (Word n)+Fintype.card (Word n) := by
  classical
  constructor
  · rintro ⟨r,s,i,x,y,_,_,_,hx,fx,hy,fy,contrast⟩
    simp only [zeros,Finset.mem_filter,Finset.mem_univ,true_and] at hx fx hy fy
    norm_num [hx,fx,hy,fy] at contrast
  · let N := Fintype.card (Word n)
    have count (r : Word n) : 2*(zeros r).card=N+(if r=∅ then N else 0) := by
      by_cases h : r=∅
      · subst r
        simp [zeros,role,N,two_mul]
      · simpa [h,N] using zero_size r h
    have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun r _ => count r)
    simpa [retained,Finset.mul_sum,Finset.sum_add_distrib,N] using sum

/-- Above the sharp retained count, two aligned edges give primitive integer contrast.
The entire zero-role mask realizes equality with no primitive rectangle. -/
theorem sharp_odd_rectangle_threshold {n : ℕ} (M : Mask n) :
    (Fintype.card (Word n)*Fintype.card (Word n)+Fintype.card (Word n)<2*retained M → Primitive M) ∧
    ∃ Z : Mask n, ¬Primitive Z ∧
      2*retained Z=Fintype.card (Word n)*Fintype.card (Word n)+Fintype.card (Word n) := by
  refine ⟨fun h => ?_,zeros,attained n⟩
  by_contra no
  exact (not_lt_of_ge (upper M no)) h

end D5.S3.Observer.Conditioning.BilateralOddRectangles
