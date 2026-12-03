/- GID: D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CayleyTables/EvansMammolitiWanless
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Group.Pointwise.Finset.Basic, mathlib/module/Mathlib.GroupTheory.Coset.Card]
   utility: none
   digest: Extension of a finite dense rectangle to a Latin subsquare of an arbitrary group table. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Additive.Convolution
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group

/-
proof_shape: content
escape_witness: finite subgroup formation by majority intersections and product saturation
  by a complement and the isoperimetric subgroup argument.
admission_basis: escape-witness (preregistered in the-omega-institute/trureturing#37383)
Direct frozen dependencies: none
-/

/-!
# Dense rectangles in Cayley tables

Evans, Mammoliti and Wanless, Conjecture 4.1 (arXiv:1911.05912v2, p. 9).
The majority-overlap step follows Tao's self-product argument. The finite expansion step
uses the isoperimetric minimization underlying Hamidoune's Corollary 6.3, which credits Olson.
-/

open Finset
open scoped Pointwise

namespace EvansMammolitiWanless

variable {G : Type*} [Group G] [DecidableEq G]

/-- Literal row and column slices use all the specified symbols. Group cancellation
gives uniqueness of the position of each symbol in each slice. -/
def IsCayleySubsquare (R C S : Finset G) : Prop :=
  (∀ r ∈ R, ({r} : Finset G) * C = S) ∧
  (∀ c ∈ C, R * ({c} : Finset G) = S)

private theorem subset_mul_of_one_mem {U Q : Finset G} (h : 1 ∈ Q) : U ⊆ U * Q :=
  fun x hx => mem_mul.mpr ⟨x, hx, 1, h, mul_one x⟩

omit [Group G] in
private theorem inter_bound {U V S : Finset G} (hu : U ⊆ S) (hv : V ⊆ S) :
    #U + #V ≤ #S + #(U ∩ V) := by
  have h := card_le_card (union_subset hu hv)
  have hc := card_union_add_card_inter U V
  omega

private theorem exterior_mul_inv_subset [Fintype G] (U Q : Finset G) :
    ((univ : Finset G) \ (U * Q)) * Q⁻¹ ⊆ univ \ U := by
  intro x hx
  obtain ⟨z, hz, q, hq, rfl⟩ := mem_mul.mp hx
  refine mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_sdiff.mp hz).2 ?_⟩
  exact mem_mul.mpr ⟨z * q, hu, q⁻¹, mem_inv'.mp hq, by simp⟩

set_option maxHeartbeats 800000 in
-- The minimization compares two translated finset products and their intersections.
/-- The finite generating-set expansion bound from the two orientations of the
isoperimetric minimization. -/
private theorem generating_expansion [Fintype G] (P F : Finset G)
    (hP : 1 ∈ P) (hgen : Subgroup.closure (P : Set G) = ⊤)
    (hF : F.Nonempty) (hproper : F * P ≠ univ) :
    2 * #F + #P ≤ 2 * #(F * P) := by
  classical
  let n := Fintype.card G
  let admissible (Q U : Finset G) := (Q = P ∨ Q = P⁻¹) ∧ U.Nonempty ∧ U * Q ≠ univ
  let gap (Q U : Finset G) := #(U * Q) - #U
  have one_mem {Q U} (h : admissible Q U) : 1 ∈ Q := by
    rcases h.1 with rfl | rfl
    · exact hP
    · simpa using hP
  have add_gap {Q U} (h : admissible Q U) : #U + gap Q U = #(U * Q) :=
    Nat.add_sub_of_le (card_le_card (subset_mul_of_one_mem (one_mem h)))
  have hex : ∃ k, ∃ Q U, admissible Q U ∧ gap Q U = k :=
    ⟨_, P, F, ⟨Or.inl rfl, hF, hproper⟩, rfl⟩
  let k := Nat.find hex
  have min_gap {Q U} (h : admissible Q U) : k ≤ gap Q U :=
    Nat.find_min' hex ⟨Q, U, h, rfl⟩
  have hexSize : ∃ u, ∃ Q U, admissible Q U ∧ gap Q U = k ∧ #U = u := by
    obtain ⟨Q, U, h, hk⟩ := Nat.find_spec hex
    exact ⟨_, Q, U, h, hk, rfl⟩
  obtain ⟨Q, U, hU, hUk, hUsize⟩ := Nat.find_spec hexSize
  have min_size {V R} (h : admissible R V) (hg : gap R V = k) :
      #U ≤ #V := by
    rw [hUsize]
    exact Nat.find_min' hexSize ⟨R, V, h, hg, rfl⟩
  obtain ⟨u, hu⟩ := hU.2.1
  let M : Finset G := {u⁻¹} * U
  have hMcard : #M = #U := card_singleton_mul _ _
  have htranslate (g : G) {V : Finset G} (h : admissible Q V) :
      admissible Q ({g} * V) := by
    have hc : #(({g} * V) * Q) = #(V * Q) := by rw [mul_assoc, card_singleton_mul]
    refine ⟨h.1, (singleton_nonempty g).mul h.2.1, ?_⟩
    intro heq
    apply h.2.2
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [heq, card_univ] at hc
    simpa [card_univ] using hc.le
  have hM : admissible Q M := htranslate _ hU
  have hMk : gap Q M = k := by
    rw [← hUk]
    simp [gap, M, mul_assoc]
  have h1M : 1 ∈ M := mem_mul.mpr ⟨_, mem_singleton_self _, u, hu, inv_mul_cancel u⟩
  have hGapM : #(M * Q) = #M + k := by simpa [hMk] using (add_gap hM).symm
  let E := (univ : Finset G) \ (M * Q)
  have hE : admissible Q⁻¹ E := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hM.1 with h | h
      · exact Or.inr (congrArg Inv.inv h)
      · exact Or.inl (by simp [h])
    · exact sdiff_nonempty.mpr (fun h => hM.2.2 (Subset.antisymm (subset_univ _) h))
    · intro h
      have hs := exterior_mul_inv_subset M Q
      change E * Q⁻¹ ⊆ univ \ M at hs
      have := hs (show (1 : G) ∈ E * Q⁻¹ by rw [h]; exact mem_univ _)
      exact (mem_sdiff.mp this).2 h1M
  have hEcount : #E + #(M * Q) = n :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have hMc : #((univ : Finset G) \ M) + #M = n :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have hEk : gap Q⁻¹ E = k := by
    have h := card_le_card (exterior_mul_inv_subset M Q)
    change #(E * Q⁻¹) ≤ #((univ : Finset G) \ M) at h
    have h' := add_gap hE
    have hmin := min_gap hE
    omega
  have hspace : 2 * #M + k ≤ n := by
    have hm := min_size hE hEk
    omega
  have overlap_translate (g : G) (hi : (M ∩ ({g} * M)).Nonempty) : {g} * M = M := by
    let V : Finset G := {g} * M
    have hvc : #V = #M := card_singleton_mul _ _
    have hpvc : #(V * Q) = #(M * Q) := by simp [V, mul_assoc]
    have his : (M ∩ V) * Q ⊆ (M * Q) ∩ (V * Q) :=
      subset_inter (mul_subset_mul_right inter_subset_left)
        (mul_subset_mul_right inter_subset_right)
    have hiad : admissible Q (M ∩ V) := by
      refine ⟨hM.1, hi, fun heq => hM.2.2 ?_⟩
      exact Subset.antisymm (subset_univ _) (heq ▸ mul_subset_mul_right inter_subset_left)
    have hki := min_gap hiad
    have hgi := add_gap hiad
    have hip : 0 < #(M ∩ V) := hi.card_pos
    have hic := card_le_card his
    have huc := card_union_add_card_inter (M * Q) (V * Q)
    have huad : admissible Q (M ∪ V) := by
      refine ⟨hM.1, hM.2.1.mono subset_union_left, ?_⟩
      intro heq
      rw [union_mul] at heq
      rw [heq, card_univ] at huc
      change Fintype.card G + #((M * Q) ∩ (V * Q)) =
        #(M * Q) + #(V * Q) at huc
      change n + _ = _ at huc
      omega
    have hku := min_gap huad
    have hgu := add_gap huad
    rw [union_mul] at hgu
    have huc' := card_union_add_card_inter M V
    have hieq : gap Q (M ∩ V) = k := by omega
    have hmic := min_size hiad hieq
    have hmi : M ∩ V = M := eq_of_subset_of_card_le inter_subset_left (hMcard.trans_le hmic)
    exact (eq_of_subset_of_card_le (hmi ▸ inter_subset_right) hvc.le).symm
  have mul_mem_M {g x : G} (hg : g ∈ M) (hx : x ∈ M) : g * x ∈ M := by
    have hgm : {g} * M = M := overlap_translate g
      ⟨g, mem_inter.mpr ⟨hg, mem_mul.mpr ⟨g, mem_singleton_self _, 1, h1M, mul_one g⟩⟩⟩
    exact hgm ▸ mem_mul.mpr ⟨g, mem_singleton_self _, x, hx, rfl⟩
  let K : Subgroup G :=
    { carrier := (M : Set G)
      one_mem' := h1M
      mul_mem' := fun hx hy => mul_mem_M hx hy
      inv_mem' := by
        intro g hg
        have hgm : {g} * M = M := overlap_translate g
          ⟨g, mem_inter.mpr ⟨hg, mem_mul.mpr ⟨g, mem_singleton_self _, 1, h1M, mul_one g⟩⟩⟩
        have hm : (1 : G) ∈ ({g} : Finset G) * M := hgm.symm ▸ h1M
        obtain ⟨a, ha, b, hb, hab⟩ := mem_mul.mp hm
        rw [mem_singleton.mp ha] at hab
        exact ((mul_eq_one_iff_eq_inv').mp hab) ▸ hb }
  have hgenQ : Subgroup.closure (Q : Set G) = ⊤ := by
    rcases hM.1 with h | h
    · simpa [h] using hgen
    · simpa [h, Subgroup.closure_inv] using hgen
  have hqnot : ¬ Q ⊆ M := by
    intro hsub
    have htop : (⊤ : Subgroup G) ≤ K := by
      rw [← hgenQ]
      exact (Subgroup.closure_le (K := K)).mpr hsub
    apply hM.2.2
    apply eq_of_subset_of_card_le (subset_univ _)
    have hMtop : M = univ := eq_univ_of_forall fun x => htop (Subgroup.mem_top x)
    rw [← hMtop]
    exact card_le_card (subset_mul_of_one_mem (one_mem hM))
  obtain ⟨q, hq, hqn⟩ := not_subset.mp hqnot
  have hdis : Disjoint M (M * {q}) := by
    rw [disjoint_left]
    intro x hx hxr
    obtain ⟨y, hy, z, hz, hxyz⟩ := mem_mul.mp hxr
    rw [mem_singleton.mp hz] at hxyz
    have he : y⁻¹ * x = q := by rw [← hxyz]; simp
    exact hqn (he ▸ K.mul_mem (K.inv_mem hy) hx)
  have htwo : 2 * #M ≤ #(M * Q) := by
    have hc := card_le_card (union_subset (subset_mul_of_one_mem (one_mem hM))
      (mul_subset_mul_left (singleton_subset_iff.mpr hq) : M * {q} ⊆ M * Q))
    rw [card_union_of_disjoint hdis, card_mul_singleton] at hc
    omega
  have hqle : #Q ≤ #(M * Q) := card_le_card_mul_left hM.2.1
  have hqp : #Q = #P := by rcases hM.1 with h | h <;> simp [h]
  have haF : admissible P F := ⟨Or.inl rfl, hF, hproper⟩
  have := add_gap haF
  have := min_gap haF
  omega

private theorem map_subgroup_mul (K : Subgroup G) [DecidableEq K] (A B : Finset K) :
    (A * B).map (Function.Embedding.subtype _) =
      A.map (Function.Embedding.subtype _) * B.map (Function.Embedding.subtype _) := by
  simp only [map_eq_image]
  exact image_mul K.subtype

set_option maxHeartbeats 1000000 in
-- The coset argument elaborates both subtype multiplication and quotient fibers.
/-- The complementary product either fills its occupied cosets or has an
occupied coset with the generating-set expansion bound. -/
private theorem majority_saturation [Fintype G] (A B : Finset G)
    (hA : #(A * B) < 2 * #A) (hB : Fintype.card G < 2 * #B) :
    A * B = univ := by
  classical
  by_contra hproper
  let C := (univ : Finset G) \ (A * B)
  have hC : C.Nonempty :=
    sdiff_nonempty.mpr fun h => hproper (Subset.antisymm (subset_univ _) h)
  obtain ⟨c, hc⟩ := hC
  let P : Finset G := A⁻¹ * {c}
  let Q : Finset G := {c⁻¹} * C
  let W := P * Q
  have hPC : #P = #A := by simp [P]
  have hQC : #Q = #C := card_singleton_mul _ _
  have hCcount : #C + #(A * B) = Fintype.card G :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have hP : P.Nonempty := card_pos.mp (by omega)
  have hQ : 1 ∈ Q := mem_mul.mpr ⟨_, mem_singleton_self _, c, hc, inv_mul_cancel c⟩
  have hW : W = A⁻¹ * C := by
    dsimp [W, P, Q]
    rw [mul_assoc A⁻¹, ← mul_assoc ({c} : Finset G), singleton_mul_singleton]
    simp [singleton_one]
  have hWdis : Disjoint W B := by
    rw [hW, disjoint_left]
    intro b hb hbB
    obtain ⟨a, ha, z, hz, hab⟩ := mem_mul.mp hb
    have he : a⁻¹ * b = z := by rw [← hab]; simp
    exact (mem_sdiff.mp hz).2 (he ▸ mem_mul.mpr ⟨a⁻¹, mem_inv'.mp ha, b, hbB, rfl⟩)
  have hWsmall : 2 * #W < Fintype.card G := by
    have h := card_le_card (subset_univ (W ∪ B))
    rw [card_union_of_disjoint hWdis, card_univ] at h
    omega
  let K := Subgroup.closure (Q : Set G)
  let QK := Q.subtype (· ∈ K)
  have hQKmap : QK.map (Function.Embedding.subtype _) = Q :=
    subtype_map_of_mem fun _ hq => Subgroup.subset_closure hq
  have hQKcard : #QK = #Q := by rw [← hQKmap, card_map]
  have hQKone : 1 ∈ QK := by simpa [QK] using hQ
  have hQKgen : Subgroup.closure (QK : Set K) = ⊤ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    congr 1
    simpa [coe_map, Function.Embedding.subtype_apply] using
      congrArg (fun U : Finset G => (U : Set G)) hQKmap
  let key : G → Quotient (QuotientGroup.leftRel K) := Quotient.mk _
  have key_eq {x y : G} : key x = key y ↔ x⁻¹ * y ∈ K :=
    Quotient.eq.trans QuotientGroup.leftRel_apply
  have key_mul {x q : G} (hq : q ∈ Q) : key (x * q) = key x := by
    symm
    apply key_eq.mpr
    simpa using (Subgroup.subset_closure (k := (Q : Set G)) hq)
  have hPsubW : P ⊆ W := subset_mul_of_one_mem hQ
  have keys : W.image key = P.image key := by
    refine Subset.antisymm ?_ (image_subset_image hPsubW)
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_mul.mp hx
    rw [key_mul hq]
    exact mem_image_of_mem _ hp
  have full_fiber (p : G) (hp : p ∈ P) :
      ∀ x, key x = key p → x ∈ W := by
    let shift : K ↪ G :=
      (Function.Embedding.subtype (· ∈ K)).trans (Equiv.mulLeft p).toEmbedding
    let F : Finset K := univ.filter fun k => shift k ∈ P
    have shift_apply (k : K) : shift k = p * k := rfl
    have hF : F.Nonempty := ⟨1, by simpa [F, shift_apply] using hp⟩
    have fiber_eq (S : Finset G) :
        (univ.filter (fun k : K => shift k ∈ S)).map shift =
          {x ∈ S | key x = key p} := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hx
        refine mem_filter.mpr ⟨(mem_filter.mp hk).2, ?_⟩
        rw [eq_comm, key_eq, shift_apply]
        exact (show p⁻¹ * (p * k.val) ∈ K by simpa only [inv_mul_cancel_left] using k.property)
      · intro hx
        obtain ⟨hxS, hxkey⟩ := mem_filter.mp hx
        let k : K := ⟨p⁻¹ * x, key_eq.mp hxkey.symm⟩
        have he : shift k = x := by simp [k, shift_apply]
        exact mem_map.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hxS⟩, he⟩
    have hmapW : (F * QK).map shift = {x ∈ W | key x = key p} := by
      have hs : (F * QK).map shift = (F.map shift) * Q := by
        rw [← hQKmap]
        ext x
        simp only [mem_map, mem_mul, shift_apply, Function.Embedding.subtype_apply]
        constructor
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, mul_assoc _ _ _⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨_, ⟨a, ha, b, hb, rfl⟩, (mul_assoc _ _ _).symm⟩
      rw [hs, show F.map shift = _ from fiber_eq P]
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hx
        exact mem_filter.mpr ⟨mem_mul.mpr ⟨a, (mem_filter.mp ha).1, b, hb, rfl⟩,
          (key_mul hb).trans (mem_filter.mp ha).2⟩
      · intro hx
        obtain ⟨hxW, hxkey⟩ := mem_filter.mp hx
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hxW
        exact mem_mul.mpr ⟨a, mem_filter.mpr ⟨ha, (key_mul hb).symm.trans hxkey⟩, b, hb, rfl⟩
    have hfill : F * QK = univ := by
      by_contra h
      have hexp := generating_expansion QK F hQKone hQKgen hF h
      rw [hQKcard, hQC] at hexp
      have hd : #({x ∈ P | key x ≠ key p}) ≤ #({x ∈ W | key x ≠ key p}) :=
        card_le_card (filter_subset_filter _ hPsubW)
      have ha := card_filter_add_card_filter_not (s := P) (fun x => key x = key p)
      have hb := card_filter_add_card_filter_not (s := W) (fun x => key x = key p)
      rw [← fiber_eq P, card_map] at ha
      rw [← hmapW, card_map] at hb
      change #F + #({x ∈ P | key x ≠ key p}) = #P at ha
      change #(F * QK) + #({x ∈ W | key x ≠ key p}) = #W at hb
      omega
    intro x hx
    let k : K := ⟨p⁻¹ * x, key_eq.mp hx.symm⟩
    have he : shift k = x := by simp [shift_apply, k]
    have hm : x ∈ (F * QK).map shift := mem_map.mpr ⟨k, hfill.symm ▸ mem_univ _, he⟩
    exact (mem_filter.mp (hmapW ▸ hm)).1
  have hcard_fiber (z) (hz : z ∈ W.image key) :
      #({x ∈ W | key x = z}) = Fintype.card K := by
    rw [keys] at hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have he : {x ∈ W | key x = key p} =
        (univ : Finset K).map ((Function.Embedding.subtype (· ∈ K)).trans
          (Equiv.mulLeft p).toEmbedding) := by
      ext x
      constructor
      · intro hx
        have hk := (mem_filter.mp hx).2
        refine mem_map.mpr ⟨⟨p⁻¹ * x, key_eq.mp hk.symm⟩, mem_univ _, ?_⟩
        change p * (p⁻¹ * x) = x
        simp
      · intro hx
        obtain ⟨k, _, rfl⟩ := mem_map.mp hx
        change p * k.val ∈ {x ∈ W | key x = key p}
        have hk : key (p * k.val) = key p := by
          rw [eq_comm, key_eq]
          exact (show p⁻¹ * (p * k.val) ∈ K by simpa only [inv_mul_cancel_left] using k.property)
        exact mem_filter.mpr ⟨full_fiber p hp _ hk, hk⟩
    rw [he, card_map, card_univ]
  have hKdvdW : Fintype.card K ∣ #W := by
    calc
      Fintype.card K ∣ (W.image key).card * Fintype.card K := Nat.dvd_mul_left _ _
      _ = #W := by
        rw [card_eq_sum_card_fiberwise (f := key) (t := W.image key)
          (fun x hx => mem_image_of_mem _ hx)]
        rw [sum_congr rfl hcard_fiber]
        simp
  have hKdvdG : Fintype.card K ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using K.card_subgroup_dvd_card
  have hcK : #C ≤ Fintype.card K := by
    have hc := card_le_card (subset_univ QK)
    rw [hQKcard, hQC, card_univ] at hc
    exact hc
  have haW : #A ≤ #W := hPC ▸ card_le_card hPsubW
  have hpos : 0 < Fintype.card G - 2 * #W := by omega
  have hdvd := Nat.dvd_sub hKdvdG (dvd_mul_of_dvd_right hKdvdW 2)
  have := Nat.le_of_dvd hpos hdvd
  omega

set_option maxHeartbeats 600000 in
-- The sum over difference fibers includes pointwise finset operations.
/-- The two difference sets coincide by row and column intersections. Strict
majority overlaps make their common finite carrier closed under multiplication. -/
private theorem majority_subgroup (X Y : Finset G)
    (hX : #(X * Y) < 2 * #X) (hY : 2 * #(X * Y) < 3 * #Y) :
    ∃ H : Subgroup G, (H : Set G) = (X⁻¹ * X : Finset G) ∧
      (H : Set G) = (Y * Y⁻¹ : Finset G) ∧ #(Y * Y⁻¹) < 2 * #Y := by
  have hnY : Y.Nonempty := card_pos.mp (by omega)
  have row_sub {x} (hx : x ∈ X) : {x} * Y ⊆ X * Y :=
    mul_subset_mul_right (singleton_subset_iff.mpr hx)
  have col_sub {y} (hy : y ∈ Y) : X * {y} ⊆ X * Y :=
    mul_subset_mul_left (singleton_subset_iff.mpr hy)
  have hdiff : X⁻¹ * X = Y * Y⁻¹ := by
    apply Subset.antisymm
    · intro d hd
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hd
      have h := inter_bound (row_sub (mem_inv'.mp ha)) (row_sub hb)
      rw [card_singleton_mul, card_singleton_mul] at h
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #((({a⁻¹} : Finset G) * Y) ∩ ({b} * Y)) by omega)
      obtain ⟨a', ha', u, hu, hzu⟩ := mem_mul.mp (mem_inter.mp hz).1
      obtain ⟨b', hb', v, hv, hzv⟩ := mem_mul.mp (mem_inter.mp hz).2
      rw [mem_singleton.mp ha'] at hzu
      rw [mem_singleton.mp hb'] at hzv
      refine mem_mul.mpr ⟨u, hu, v⁻¹, mem_inv'.mpr (by simpa using hv), ?_⟩
      calc
        u * v⁻¹ = a * (a⁻¹ * u) * v⁻¹ := by group
        _ = a * b := by rw [hzu, ← hzv]; group
    · intro d hd
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hd
      have h := inter_bound (col_sub hu) (col_sub (mem_inv'.mp hv))
      rw [card_mul_singleton, card_mul_singleton] at h
      obtain ⟨z, hz⟩ := card_pos.mp
        (show 0 < #((X * ({u} : Finset G)) ∩ (X * {v⁻¹})) by omega)
      obtain ⟨a, ha, u', hu', hzu⟩ := mem_mul.mp (mem_inter.mp hz).1
      obtain ⟨b, hb, v', hv', hzv⟩ := mem_mul.mp (mem_inter.mp hz).2
      rw [mem_singleton.mp hu'] at hzu
      rw [mem_singleton.mp hv'] at hzv
      refine mem_mul.mpr ⟨a⁻¹, mem_inv'.mpr (by simpa using ha), b, hb, ?_⟩
      calc
        a⁻¹ * b = a⁻¹ * (b * v⁻¹) * v := by group
        _ = u * v := by rw [hzv, ← hzu]; group
  let D := Y * Y⁻¹
  have hmajor {d} (hd : d ∈ D) : #Y < 2 * #(Y ∩ ({d} * Y)) := by
    rw [show D = X⁻¹ * X from hdiff.symm] at hd
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hd
    have h := inter_bound (row_sub (mem_inv'.mp ha)) (row_sub hb)
    have he : ({a⁻¹} : Finset G) * (Y ∩ ({a * b} * Y)) =
        ({a⁻¹} * Y) ∩ ({b} * Y) := by
      rw [singleton_mul_inter, ← mul_assoc, singleton_mul_singleton, inv_mul_cancel_left]
    rw [← he, card_singleton_mul, card_singleton_mul, card_singleton_mul] at h
    omega
  have h1D : 1 ∈ D := by
    obtain ⟨y, hy⟩ := hnY
    exact mem_mul.mpr ⟨y, hy, y⁻¹, mem_inv'.mpr (by simpa using hy), mul_inv_cancel y⟩
  have hmulD {d e} (hd : d ∈ D) (he : e ∈ D) : d * e ∈ D := by
    let V : Finset G := {d} * Y
    let U := Y ∩ V
    let T := V ∩ (({d * e} : Finset G) * Y)
    have hT : T = {d} * (Y ∩ ({e} * Y)) := by
      simp only [T, V, singleton_mul_inter, ← mul_assoc, singleton_mul_singleton]
    have hc := inter_bound (U := U) (V := T) (S := V) inter_subset_right inter_subset_left
    have hl : #Y < 2 * #U := hmajor hd
    have hr : #Y < 2 * #T := by rw [hT, card_singleton_mul]; exact hmajor he
    have hv : #V = #Y := card_singleton_mul _ _
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #(U ∩ T) by omega)
    have hzY : z ∈ Y := (mem_inter.mp (mem_inter.mp hz).1).1
    have hzd : z ∈ ({d * e} : Finset G) * Y := (mem_inter.mp (mem_inter.mp hz).2).2
    obtain ⟨q, hq, v, hvY, hqv⟩ := mem_mul.mp hzd
    rw [mem_singleton.mp hq] at hqv
    refine mem_mul.mpr ⟨z, hzY, v⁻¹, mem_inv'.mpr (by simpa using hvY), ?_⟩
    rw [← hqv, mul_inv_cancel_right]
  let H : Subgroup G :=
    { carrier := (D : Set G)
      one_mem' := h1D
      mul_mem' := fun hx hy => hmulD hx hy
      inv_mem' := by
        intro d hd
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hd
        rw [mul_inv_rev]
        exact mem_mul.mpr ⟨v⁻¹, mem_inv'.mp hv, u⁻¹, mem_inv'.mpr (by simpa using hu), rfl⟩ }
  refine ⟨H, ?_, rfl, ?_⟩
  · change (D : Set G) = _
    rw [hdiff]
  let f : G × G → G := fun uv => uv.1 * uv.2⁻¹
  have hs : #(Y ×ˢ Y) = ∑ d ∈ D, #({uv ∈ Y ×ˢ Y | f uv = d}) :=
    card_eq_sum_card_fiberwise fun uv huv =>
      mem_mul.mpr ⟨uv.1, (mem_product.mp huv).1, uv.2⁻¹,
        mem_inv'.mpr (by simpa using (mem_product.mp huv).2), rfl⟩
  have hfiber (d : G) : #(Y ∩ ({d} * Y)) = #({uv ∈ Y ×ˢ Y | f uv = d}) := by
    have he : {d} * Y = d • Y := by
      rw [Finset.singleton_mul, Finset.smul_finset_def]
    rw [he, card_inter_smul, ← card_mul_inv_eq_convolution_inv]
  have hstrict : (∑ _d ∈ D, #Y) < ∑ d ∈ D, 2 * #({uv ∈ Y ×ˢ Y | f uv = d}) := by
    apply sum_lt_sum
    · intro d hd
      rw [← hfiber]
      exact (hmajor hd).le
    · exact ⟨1, h1D, by rw [← hfiber]; exact hmajor h1D⟩
  rw [← mul_sum, ← hs, card_product, sum_const, Nat.nsmul_eq_mul, ← Nat.mul_assoc] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

set_option maxHeartbeats 3000000 in
-- The transports use the finite subtype of a subgroup of an arbitrary group.
/-- Evans–Mammoliti–Wanless Conjecture 4.1. Here the number of distinct symbols
is the cardinality of the pointwise product. The ambient group can be infinite. -/
theorem conjecture_4_1 (X Y : Finset G)
    (hrows : #(X * Y) < 2 * #X) (hcolumns : 2 * #(X * Y) < 3 * #Y) :
    ∃ R C : Finset G, X ⊆ R ∧ Y ⊆ C ∧ #R = #(X * Y) ∧ #C = #(X * Y) ∧
      IsCayleySubsquare R C (X * Y) := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #Y by omega)
  obtain ⟨H, hX, hY, hdensity⟩ := majority_subgroup X Y hrows hcolumns
  let D := Y * Y⁻¹
  have memD {z : G} : z ∈ D ↔ z ∈ H := by
    change z ∈ (D : Set G) ↔ z ∈ (H : Set G)
    rw [hY]
  have hfinite : (H : Set G).Finite := hY ▸ D.finite_toSet
  let : Fintype H := hfinite.fintype
  let A' : Finset G := {x⁻¹} * X
  let B' : Finset G := Y * {y⁻¹}
  have hA' : (A' : Set G) ⊆ H := by
    rw [hX]
    exact mul_subset_mul_right (singleton_subset_iff.mpr (mem_inv'.mpr (by simpa using hx)))
  have hB' : (B' : Set G) ⊆ H := by
    rw [hY]
    exact mul_subset_mul_left (singleton_subset_iff.mpr (mem_inv'.mpr (by simpa using hy)))
  let A := A'.subtype (· ∈ H)
  let B := B'.subtype (· ∈ H)
  let emb : H ↪ G := Function.Embedding.subtype _
  have hAmap : A.map emb = A' := subtype_map_of_mem fun _ hz => hA' hz
  have hBmap : B.map emb = B' := subtype_map_of_mem fun _ hz => hB' hz
  have hABmap : (A * B).map emb = A' * B' := by
    rw [map_subgroup_mul, hAmap, hBmap]
  have hAcard : #A = #X := by rw [← card_map emb, hAmap, card_singleton_mul]
  have hBcard : #B = #Y := by rw [← card_map emb, hBmap, card_mul_singleton]
  have hnorm : A' * B' = {x⁻¹} * (X * Y) * {y⁻¹} := by
    simp only [A', B', mul_assoc]
  have hABcard : #(A * B) = #(X * Y) := by
    rw [← card_map emb, hABmap, hnorm, card_mul_singleton, card_singleton_mul]
  have hD : (univ : Finset H).map emb = D := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, _, rfl⟩ := mem_map.mp hz
      exact memD.mpr t.property
    · intro hz
      exact mem_map.mpr ⟨⟨z, memD.mp hz⟩, mem_univ _, rfl⟩
  have hHcard : Fintype.card H = #D := by rw [← card_univ, ← card_map emb, hD]
  have hAB : A * B = univ := majority_saturation A B
    (by rwa [hABcard, hAcard]) (by rwa [hHcard, hBcard])
  have hDprod : D = A' * B' := hD.symm.trans (hAB ▸ hABmap)
  have hDcard : #D = #(X * Y) := by rw [← hHcard, ← card_univ, ← hAB, hABcard]
  have hsymbol : ({x} : Finset G) * D * {y} = X * Y := by
    rw [hDprod, hnorm]
    calc
      {x} * ({x⁻¹} * (X * Y) * {y⁻¹}) * {y} =
          ({x} * {x⁻¹}) * (X * Y) * ({y⁻¹} * {y}) := by simp only [mul_assoc]
      _ = X * Y := by simp [singleton_mul_singleton, singleton_one]
  have contains_left : X ⊆ ({x} : Finset G) * D := by
    intro z hz
    exact mem_mul.mpr ⟨x, mem_singleton_self _, x⁻¹ * z,
      memD.mpr (hA' (mem_mul.mpr ⟨x⁻¹, mem_singleton_self _, z, hz, rfl⟩)), by simp⟩
  have contains_right : Y ⊆ D * ({y} : Finset G) := by
    intro z hz
    exact mem_mul.mpr ⟨z * y⁻¹, memD.mpr (hB' (mem_mul.mpr ⟨z, hz, y⁻¹, mem_singleton_self _, rfl⟩)),
      y, mem_singleton_self _, by simp⟩
  have left_perm {g : G} (hg : g ∈ H) : {g} * D = D := by
    apply eq_of_subset_of_card_le _ (card_singleton_mul g D).ge
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
    rw [mem_singleton.mp ha]
    exact memD.mpr (H.mul_mem hg (memD.mp hb))
  have right_perm {g : G} (hg : g ∈ H) : D * {g} = D := by
    apply eq_of_subset_of_card_le _ (card_mul_singleton D g).ge
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
    rw [mem_singleton.mp hb]
    exact memD.mpr (H.mul_mem (memD.mp ha) hg)
  refine ⟨{x} * D, D * {y}, contains_left, contains_right, ?_, ?_, ?_, ?_⟩
  · rwa [card_singleton_mul]
  · rwa [card_mul_singleton]
  · intro r hr
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hr
    rw [mem_singleton.mp ha, ← singleton_mul_singleton, ← mul_assoc, mul_assoc ({x} : Finset G),
      left_perm (memD.mp hb), hsymbol]
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hc
    rw [mem_singleton.mp hb, ← singleton_mul_singleton, ← mul_assoc, mul_assoc ({x} : Finset G) D,
      right_perm (memD.mp ha), hsymbol]

end EvansMammolitiWanless
