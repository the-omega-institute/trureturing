/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ten-point witnesses are equivalent to six odd-use rows in a biplane. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OddTenWitness

/-! Reversing the witness construction from Research 23, comment 7836579473. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

private def rowsAt (j : Fin 10) : Finset (Fin 6) :=
  univ.filter fun i => (sixRows[i.val]?.getD 0).testBit (55 - j.val) = true

private theorem pattern_counts :
    (∀ j, (rowsAt j).card = 3) ∧
    ∀ i k : Fin 6, i ≠ k →
      (univ.filter fun j => i ∈ rowsAt j ∧ k ∈ rowsAt j).card = 2 := by
  decide +kernel

variable {W : Type*} [DecidableEq W]

theorem ten_implies_odd (P : Finset W) (R : Finset (Finset W))
    (cap : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card ≤ 2)
    (w : TenWitness P R) : ∃ S ⊆ R, S.card = 6 ∧ OddUses S := by
  obtain ⟨r,c,ir,ic,hr,_,inc⟩ := w
  let S := univ.image r
  have prescribed (i j) (h : i ∈ rowsAt j) : c j ∈ r i := inc i j (mem_filter.mp h).2
  -- Each pair already contains two named points, leaving no room for a third.
  have shared (i k : Fin 6) (ne : i ≠ k) (x : W) (hi : x ∈ r i) (hk : x ∈ r k) :
      ∃ j, i ∈ rowsAt j ∧ k ∈ rowsAt j ∧ c j = x := by
    let J := univ.filter fun j => i ∈ rowsAt j ∧ k ∈ rowsAt j
    have eq : J.image c = r i ∩ r k := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        obtain ⟨_,ij,kj⟩ := mem_filter.mp hj
        exact mem_inter.mpr ⟨prescribed i j ij,prescribed k j kj⟩
      · rw [card_image_of_injective _ ic, show J.card = 2 from pattern_counts.2 i k ne]
        exact cap _ (hr i) _ (hr k) (ir.ne ne)
    have hx : x ∈ J.image c := by rw [eq]; exact mem_inter.mpr ⟨hi,hk⟩
    obtain ⟨j,hj,e⟩ := mem_image.mp hx
    exact ⟨j,(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2,e⟩
  refine ⟨S, image_subset_iff.mpr (fun i _ => hr i), ?_, ?_⟩
  · simp [S,card_image_of_injective _ ir]
  intro A ha x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp ha
  by_cases named : ∃ j, c j = x
  · obtain ⟨j,rfl⟩ := named
    have eq : S.filter (fun B => c j ∈ B) = (rowsAt j).image r := by
      ext B
      constructor
      · intro hb
        obtain ⟨bs,cb⟩ := mem_filter.mp hb
        obtain ⟨i,_,rfl⟩ := mem_image.mp bs
        refine mem_image.mpr ⟨i,?_,rfl⟩
        obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (rowsAt j).card by rw [pattern_counts.1]; decide)
        by_cases e : i = k
        · exact e.symm ▸ hk
        obtain ⟨l,il,_,same⟩ := shared i k e _ cb (prescribed k j hk)
        exact (ic same) ▸ il
      · intro hb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        exact mem_filter.mpr ⟨mem_image_of_mem r (mem_univ i),prescribed i j hi⟩
    rw [eq,card_image_of_injective _ ir,pattern_counts.1]
    decide
  · have eq : S.filter (fun B => x ∈ B) = {r a} := by
      ext B
      rw [mem_singleton]
      constructor
      · intro hb
        obtain ⟨bs,xb⟩ := mem_filter.mp hb
        obtain ⟨i,_,rfl⟩ := mem_image.mp bs
        by_cases e : i = a
        · exact congrArg r e
        obtain ⟨j,_,_,same⟩ := shared i a e x xb hx
        exact (named ⟨j,same⟩).elim
      · rintro rfl
        exact mem_filter.mpr ⟨mem_image_of_mem r (mem_univ a),hx⟩
    simp [eq]

theorem ten_iff_odd (P : Finset W) (R : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) :
    TenWitness P R ↔ ∃ S ⊆ R, S.card = 6 ∧ OddUses S := by
  refine ⟨ten_implies_odd P R (fun A ha B hb ne => (pair A ha B hb ne).le), ?_⟩
  rintro ⟨S,incl,ns,odd⟩
  exact odd_ten_witness P R S np nr sub size pair incl ns odd

end CPECCBridge.Biplane
