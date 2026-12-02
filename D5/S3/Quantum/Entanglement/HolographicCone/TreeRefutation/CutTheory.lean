/- GID: D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/CutTheory
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/CutTheory
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Canonical minimum cuts, active bulk components and path extension in forests. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

/-! Canonical minimum cuts and the path-extension argument for forests. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

section Cuts
variable {N : ℕ} {G : GraphModel N}
local notation "V" => Fin G.numVerts
local notation "P" => Finset (Fin (N + 1))

private theorem entropy_le {X : P} {A : Finset V} (h : cutFeasible G X A) :
    entropy G X ≤ cutCost G A :=
  Finset.inf'_le _ (mem_feasible.mpr h)

private theorem exists_min (X : P) :
    ∃ A : Finset V, cutFeasible G X A ∧ cutCost G A = entropy G X := by
  obtain ⟨A, hA, he⟩ := Finset.exists_mem_eq_inf' (feasible_nonempty G X) (cutCost G)
  exact ⟨A, mem_feasible.mp hA, he.symm⟩

private theorem cut_nonneg (A : Finset V) : 0 ≤ cutCost G A :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => G.nonneg u v

private theorem entropy_nonneg (X : P) : 0 ≤ entropy G X := by
  obtain ⟨A, _, hA⟩ := exists_min (G := G) X
  rw [← hA]
  exact cut_nonneg A

private theorem cut_empty : cutCost G (∅ : Finset V) = 0 := by simp [cutCost]

private def bit (A : Finset V) (u : V) : Bool := decide (u ∈ A)

private def gap (a b : Bool) : ℝ := if a = b then 0 else 1

private def gapNat (a b : Bool) : ℕ := if a = b then 0 else 1

private theorem gapNat_cast (a b : Bool) : (gapNat a b : ℝ) = gap a b := by
  by_cases h : a = b <;> simp [gapNat, gap, h]

private theorem cut_double (A : Finset V) :
    ∑ u : V, ∑ v : V, G.w u v * gap (bit (G := G) A u) (bit (G := G) A v) =
      2 * cutCost G A := by
  classical
  have h (u v : V) :
      G.w u v * gap (bit (G := G) A u) (bit (G := G) A v) =
      (if u ∈ A then if v ∈ Aᶜ then G.w u v else 0 else 0) +
      (if v ∈ A then if u ∈ Aᶜ then G.w u v else 0 else 0) := by
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [bit, gap, hu, hv]
  simp_rw [h, Finset.sum_add_distrib]
  have hf : (∑ u : V, ∑ v : V, if u ∈ A then if v ∈ Aᶜ then G.w u v else 0 else 0) =
      cutCost G A := by
    calc
      _ = ∑ u : V, if u ∈ A then (∑ v : V, if v ∈ Aᶜ then G.w u v else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> simp
      _ = _ := by
        unfold cutCost
        rw [← Finset.sum_filter]
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hg : (∑ u : V, ∑ v : V, if v ∈ A then if u ∈ Aᶜ then G.w u v else 0 else 0) =
      cutCost G A := by
    rw [Finset.sum_comm]
    rw [← hf]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [G.symm v u]
  rw [hf, hg]
  exact (two_mul _).symm

private theorem cut_compl (A : Finset V) : cutCost G Aᶜ = cutCost G A := by
  unfold cutCost
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => G.symm v u

private theorem feasible_compl {X : P} {A : Finset V} (h : cutFeasible G X A) :
    cutFeasible G Xᶜ Aᶜ := by
  intro v p hp
  simpa using not_congr (h v p hp)

private theorem entropy_compl (X : P) : entropy G Xᶜ = entropy G X := by
  have le (Y : P) : entropy G Yᶜ ≤ entropy G Y := by
    obtain ⟨A, hA, eA⟩ := exists_min (G := G) Y
    simpa only [cut_compl, eA] using entropy_le (feasible_compl hA)
  exact le_antisymm (le X) (by simpa using le Xᶜ)

private theorem entropy_empty : entropy G (∅ : P) = 0 :=
  le_antisymm (by simpa [cut_empty] using
    (entropy_le (G := G) (X := ∅) (A := ∅) (by simp [cutFeasible]))) (entropy_nonneg ∅)

private theorem feasible_inter {X Y : P} {A B : Finset V}
    (hA : cutFeasible G X A) (hB : cutFeasible G Y B) :
    cutFeasible G (X ∩ Y) (A ∩ B) := by
  intro v p hp
  simp [hA v p hp, hB v p hp]

private theorem feasible_union {X Y : P} {A B : Finset V}
    (hA : cutFeasible G X A) (hB : cutFeasible G Y B) :
    cutFeasible G (X ∪ Y) (A ∪ B) := by
  intro v p hp
  simp [hA v p hp, hB v p hp]

private theorem feasible_sdiff {X Y : P} {A B : Finset V}
    (hA : cutFeasible G X A) (hB : cutFeasible G Y B) :
    cutFeasible G (X \ Y) (A \ B) := by
  intro v p hp
  simp [hA v p hp, hB v p hp]

end Cuts

section CanonicalCuts
variable {N : ℕ} {G : GraphModel N}
local notation "V" => Fin G.numVerts
local notation "P" => Finset (Fin (N + 1))

private def costs (As : List (Finset V)) : ℝ := (As.map (cutCost G)).sum

private def cutDistance (As : List (Finset V)) (u v : V) : ℝ :=
  (As.map fun A => gap (bit (G := G) A u) (bit (G := G) A v)).sum

private theorem costs_double (As : List (Finset V)) :
    ∑ u : V, ∑ v : V, G.w u v * cutDistance (G := G) As u v = 2 * costs (G := G) As := by
  induction As with
  | nil => simp [cutDistance, costs]
  | cons A As ih =>
    simp only [cutDistance, costs, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [cut_double]
    exact congrArg (fun x => 2 * cutCost G A + x) ih

private theorem compare_cuts (As Bs : List (Finset V))
    (h : ∀ u v, cutDistance (G := G) Bs u v ≤ cutDistance (G := G) As u v) :
    costs (G := G) Bs ≤ costs (G := G) As ∧
      (costs (G := G) Bs = costs (G := G) As → ∀ u v, (support G).Adj u v →
        cutDistance (G := G) Bs u v = cutDistance (G := G) As u v) := by
  have hw (u v : V) := mul_le_mul_of_nonneg_left (h u v) (G.nonneg u v)
  constructor
  · have e := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun u _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ => hw u v
    rw [costs_double, costs_double] at e
    linarith
  · intro he u v huv
    by_contra hn
    have hs := lt_of_le_of_ne (h u v) hn
    have hstrict := mul_lt_mul_of_pos_left hs (show 0 < G.w u v from huv)
    have hv := Finset.sum_lt_sum (s := (Finset.univ : Finset V)) (fun j _ => hw u j)
      ⟨v, Finset.mem_univ _, hstrict⟩
    have hu := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
      (fun i _ => Finset.sum_le_sum fun j _ => hw i j)
      ⟨u, Finset.mem_univ _, hv⟩
    rw [costs_double, costs_double, he] at hu
    exact (lt_irrefl _) hu

@[simp] private theorem bit_inter (A B : Finset V) (u : V) :
    bit (G := G) (A ∩ B) u = (bit (G := G) A u && bit (G := G) B u) := by
  simp [bit, Bool.decide_and]

@[simp] private theorem bit_union (A B : Finset V) (u : V) :
    bit (G := G) (A ∪ B) u = (bit (G := G) A u || bit (G := G) B u) := by
  simp [bit, Bool.decide_or]

@[simp] private theorem bit_sdiff (A B : Finset V) (u : V) :
    bit (G := G) (A \ B) u = (bit (G := G) A u && !bit (G := G) B u) := by
  simp [bit, Bool.decide_and]


private theorem submod_contract :
    ∀ a b c d : Bool,
      gapNat (a && b) (c && d) + gapNat (a || b) (c || d) ≤ gapNat a c + gapNat b d := by
  decide +kernel

private theorem posimod_contract :
    ∀ a b c d : Bool,
      gapNat (a && !b) (c && !d) + gapNat (b && !a) (d && !c) ≤ gapNat a c + gapNat b d := by
  decide +kernel

private theorem compare_submod (A B : Finset V) :
    cutCost G (A ∩ B) + cutCost G (A ∪ B) ≤ cutCost G A + cutCost G B ∧
      (cutCost G (A ∩ B) + cutCost G (A ∪ B) = cutCost G A + cutCost G B →
        ∀ u v, (support G).Adj u v →
          ¬ (u ∈ A ∧ u ∉ B ∧ v ∉ A ∧ v ∈ B)) := by
  have h := compare_cuts (G := G) [A,B] [A ∩ B,A ∪ B] (by
    intro u v
    simp only [cutDistance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, bit_inter, bit_union]
    simp only [← gapNat_cast, ← Nat.cast_add, Nat.cast_le]
    apply submod_contract)
  simp only [costs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  refine ⟨h.1, fun he u v huv hab => ?_⟩
  have hd := h.2 he u v huv
  norm_num [cutDistance, bit, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, gap] at hd

private theorem compare_posimod (A B : Finset V) :
    cutCost G (A \ B) + cutCost G (B \ A) ≤ cutCost G A + cutCost G B ∧
      (cutCost G (A \ B) + cutCost G (B \ A) = cutCost G A + cutCost G B →
        ∀ u v, (support G).Adj u v →
          ¬ (u ∈ A ∧ u ∈ B ∧ v ∉ A ∧ v ∉ B)) := by
  have h := compare_cuts (G := G) [A,B] [A \ B,B \ A] (by
    intro u v
    simp only [cutDistance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, bit_sdiff]
    simp only [← gapNat_cast, ← Nat.cast_add, Nat.cast_le]
    apply posimod_contract)
  simp only [costs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  refine ⟨h.1, fun he u v huv hab => ?_⟩
  have hd := h.2 he u v huv
  norm_num [cutDistance, bit, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, gap] at hd

private theorem entropy_subadd (X Y : P) :
    entropy G (X ∪ Y) ≤ entropy G X + entropy G Y := by
  obtain ⟨A, hA, eA⟩ := exists_min (G := G) X
  obtain ⟨B, hB, eB⟩ := exists_min (G := G) Y
  have hAB := entropy_le (feasible_union hA hB)
  have hc := (compare_submod (G := G) A B).1
  rw [eA, eB] at hc
  linarith [cut_nonneg (G := G) (A ∩ B)]

private def Optimal (X : P) (A : Finset V) : Prop :=
  cutFeasible G X A ∧ cutCost G A = entropy G X

private theorem optimal_inter_union {X Y : P} {A B : Finset V}
    (hA : Optimal (G := G) X A) (hB : Optimal (G := G) Y B)
    (ht : entropy G (X ∩ Y) + entropy G (X ∪ Y) = entropy G X + entropy G Y) :
    Optimal (G := G) (X ∩ Y) (A ∩ B) ∧ Optimal (G := G) (X ∪ Y) (A ∪ B) := by
  have hi := feasible_inter hA.1 hB.1
  have hu := feasible_union hA.1 hB.1
  have hb := (compare_submod (G := G) A B).1
  rw [hA.2, hB.2] at hb
  exact ⟨⟨hi, by linarith [entropy_le hi, entropy_le hu]⟩,
    ⟨hu, by linarith [entropy_le hi, entropy_le hu]⟩⟩

private theorem exists_canonical (X : P) :
    ∃ A : Finset V, Optimal (G := G) X A ∧ ∀ B, Optimal (G := G) X B → A ⊆ B := by
  classical
  let opts := Finset.univ.filter (Optimal (G := G) X)
  have hm (A : Finset V) : A ∈ opts ↔ Optimal (G := G) X A := by simp [opts]
  have hne : opts.Nonempty := by
    obtain ⟨A, hA, eA⟩ := exists_min (G := G) X
    exact ⟨A, (hm A).mpr ⟨hA, eA⟩⟩
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image opts Finset.card hne
  refine ⟨A, (hm A).mp hA, fun B hB => ?_⟩
  have hi : Optimal (G := G) X (A ∩ B) := by
    simpa using (optimal_inter_union ((hm A).mp hA) hB (by simp)).1
  have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin (A ∩ B) ((hm _).mpr hi))
  rw [← he]
  exact Finset.inter_subset_right

private noncomputable def side (G : GraphModel N) (X : P) : Finset (Fin G.numVerts) :=
  (exists_canonical (G := G) X).choose

private theorem side_opt (X : P) : Optimal (G := G) X (side G X) :=
  (exists_canonical (G := G) X).choose_spec.1

private theorem side_min {X : P} {A : Finset V} (h : Optimal (G := G) X A) : side G X ⊆ A :=
  (exists_canonical (G := G) X).choose_spec.2 A h

private theorem side_mono {X Y : P} (h : X ⊆ Y) : side G X ⊆ side G Y := by
  have hXY := Finset.inter_eq_left.mpr h
  have hYX := Finset.union_eq_right.mpr h
  have hi := (optimal_inter_union (side_opt (G := G) X) (side_opt Y) (by rw [hXY, hYX])).1
  rw [hXY] at hi
  exact (side_min hi).trans Finset.inter_subset_right

private theorem side_disjoint {X Y : P} (h : Disjoint X Y) :
    Disjoint (side G X) (side G Y) := by
  have hX := feasible_sdiff (side_opt (G := G) X).1 (side_opt Y).1
  have hY := feasible_sdiff (side_opt (G := G) Y).1 (side_opt X).1
  rw [Finset.sdiff_eq_self_of_disjoint h] at hX
  rw [Finset.sdiff_eq_self_of_disjoint h.symm] at hY
  have hb := (compare_posimod (G := G) (side G X) (side G Y)).1
  rw [(side_opt X).2, (side_opt Y).2] at hb
  have hs := side_min (G := G) (X := X) ⟨hX, by linarith [entropy_le hX, entropy_le hY]⟩
  exact Finset.disjoint_left.mpr fun v hv hw => (Finset.mem_sdiff.mp (hs hv)).2 hw

end CanonicalCuts

section TightRelations
variable {N : ℕ} {G : GraphModel N}
local notation "V" => Fin G.numVerts
local notation "P" => Finset (Fin (N + 1))

private theorem tight_submod {X Y : P}
    (ht : entropy G (X ∩ Y) + entropy G (X ∪ Y) = entropy G X + entropy G Y) :
    side G (X ∪ Y) = side G X ∪ side G Y ∧
    ∀ u v, (support G).Adj u v →
      ¬ (u ∈ side G X ∧ u ∉ side G Y ∧ v ∉ side G X ∧ v ∈ side G Y) := by
  obtain ⟨hi, hu⟩ := optimal_inter_union (side_opt (G := G) X) (side_opt Y) ht
  refine ⟨Finset.Subset.antisymm (side_min hu) ?_, ?_⟩
  · exact Finset.union_subset (side_mono Finset.subset_union_left)
      (side_mono Finset.subset_union_right)
  · apply (compare_submod _ _).2
    rw [hi.2, hu.2, (side_opt X).2, (side_opt Y).2, ht]

private theorem tight_posimod {X Y : P}
    (ht : entropy G (X \ Y) + entropy G (Y \ X) = entropy G X + entropy G Y) :
    ∀ u v, (support G).Adj u v →
      ¬ (u ∈ side G X ∧ u ∈ side G Y ∧ v ∉ side G X ∧ v ∉ side G Y) := by
  have hX := entropy_le (feasible_sdiff (side_opt (G := G) X).1 (side_opt Y).1)
  have hY := entropy_le (feasible_sdiff (side_opt (G := G) Y).1 (side_opt X).1)
  have h := compare_posimod (G := G) (side G X) (side G Y)
  have hb := h.1
  rw [(side_opt X).2, (side_opt Y).2] at hb
  apply h.2
  rw [(side_opt X).2, (side_opt Y).2]
  linarith

private def tripleDistance (a b c d e f : Bool) : ℝ := gap a d + gap b e + gap c f

private def mmiDistance (a b c d e f : Bool) : ℝ :=
  gap (a && b && !c) (d && e && !f) +
  gap (a && c && !b) (d && f && !e) +
  gap (b && c && !a) (e && f && !d) +
  gap (a || b || c) (d || e || f)


private theorem mmi_contract_nat :
    ∀ a b c d e f : Bool,
      gapNat (a && b && !c) (d && e && !f) +
      gapNat (a && c && !b) (d && f && !e) +
      gapNat (b && c && !a) (e && f && !d) +
      gapNat (a || b || c) (d || e || f) ≤ gapNat a d + gapNat b e + gapNat c f := by
  decide +kernel

private theorem mmi_contract (a b c d e f : Bool) :
    mmiDistance a b c d e f ≤ tripleDistance a b c d e f := by
  simp only [mmiDistance, tripleDistance, ← gapNat_cast, ← Nat.cast_add, Nat.cast_le]
  exact mmi_contract_nat a b c d e f

private theorem tight_mmi {X Y Z : P}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (ht : entropy G X + entropy G Y + entropy G Z + entropy G (X ∪ Y ∪ Z) =
      entropy G (X ∪ Y) + entropy G (X ∪ Z) + entropy G (Y ∪ Z)) :
    side G (X ∪ Y ∪ Z) = side G (X ∪ Y) ∪ side G (X ∪ Z) ∪ side G (Y ∪ Z) ∧
    Disjoint (side G X) (side G (Y ∪ Z)) ∧
    Disjoint (side G Y) (side G (X ∪ Z)) ∧
    Disjoint (side G Z) (side G (X ∪ Y)) := by
  let A := side G (X ∪ Y)
  let B := side G (X ∪ Z)
  let C := side G (Y ∪ Z)
  let U := (A ∩ B) \ C
  let W := (A ∩ C) \ B
  let H := (B ∩ C) \ A
  let J := A ∪ B ∪ C
  have hlabel (v : V) (p : Fin (N + 1)) (hp : G.label v = some p) :
      (v ∈ A ↔ p ∈ X ∪ Y) ∧ (v ∈ B ↔ p ∈ X ∪ Z) ∧ (v ∈ C ↔ p ∈ Y ∪ Z) :=
    ⟨(side_opt _).1 v p hp, (side_opt _).1 v p hp, (side_opt _).1 v p hp⟩
  have hpair (p : Fin (N + 1)) :
      (¬ (p ∈ X ∧ p ∈ Y)) ∧ (¬ (p ∈ X ∧ p ∈ Z)) ∧ (¬ (p ∈ Y ∧ p ∈ Z)) :=
    ⟨fun h => Finset.disjoint_left.mp hXY h.1 h.2,
      fun h => Finset.disjoint_left.mp hXZ h.1 h.2,
      fun h => Finset.disjoint_left.mp hYZ h.1 h.2⟩
  have hU : cutFeasible G X U := by
    intro v p hp
    have hh := hpair p
    simp only [U, Finset.mem_sdiff, Finset.mem_inter, (hlabel v p hp).1,
      (hlabel v p hp).2.1, (hlabel v p hp).2.2, Finset.mem_union]
    tauto
  have hW : cutFeasible G Y W := by
    intro v p hp
    have hh := hpair p
    simp only [W, Finset.mem_sdiff, Finset.mem_inter, (hlabel v p hp).1,
      (hlabel v p hp).2.1, (hlabel v p hp).2.2, Finset.mem_union]
    tauto
  have hH : cutFeasible G Z H := by
    intro v p hp
    have hh := hpair p
    simp only [H, Finset.mem_sdiff, Finset.mem_inter, (hlabel v p hp).1,
      (hlabel v p hp).2.1, (hlabel v p hp).2.2, Finset.mem_union]
    tauto
  have hJ : cutFeasible G (X ∪ Y ∪ Z) J := by
    intro v p hp
    simp only [J, Finset.mem_union, (hlabel v p hp).1, (hlabel v p hp).2.1,
      (hlabel v p hp).2.2]
    tauto
  have hd (u v : V) :
      cutDistance (G := G) [U,W,H,J] u v = mmiDistance
        (bit (G := G) A u) (bit (G := G) B u) (bit (G := G) C u)
        (bit (G := G) A v) (bit (G := G) B v) (bit (G := G) C v) := by
    simp only [cutDistance,U,W,H,J,bit_sdiff,bit_inter,bit_union,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,mmiDistance]
    ac_rfl
  have hi (u v : V) :
      cutDistance (G := G) [A,B,C] u v = tripleDistance
        (bit (G := G) A u) (bit (G := G) B u) (bit (G := G) C u)
        (bit (G := G) A v) (bit (G := G) B v) (bit (G := G) C v) := by
    simp only [cutDistance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,tripleDistance]
    ac_rfl
  have hc := compare_cuts (G := G) [A,B,C] [U,W,H,J]
    (fun u v => by rw [hd, hi]; apply mmi_contract)
  have hs := hc.1
  have hA : cutCost G A = entropy G (X ∪ Y) := (side_opt _).2
  have hB : cutCost G B = entropy G (X ∪ Z) := (side_opt _).2
  have hC : cutCost G C = entropy G (Y ∪ Z) := (side_opt _).2
  simp only [costs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hA,hB,hC] at hs
  have eU : cutCost G U = entropy G X := by
    linarith [entropy_le hU, entropy_le hW, entropy_le hH, entropy_le hJ]
  have eW : cutCost G W = entropy G Y := by
    linarith [entropy_le hU, entropy_le hW, entropy_le hH, entropy_le hJ]
  have eH : cutCost G H = entropy G Z := by
    linarith [entropy_le hU, entropy_le hW, entropy_le hH, entropy_le hJ]
  have eJ : cutCost G J = entropy G (X ∪ Y ∪ Z) := by
    linarith [entropy_le hU, entropy_le hW, entropy_le hH, entropy_le hJ]
  have mU := side_min (G := G) (X := X) ⟨hU,eU⟩
  have mW := side_min (G := G) (X := Y) ⟨hW,eW⟩
  have mH := side_min (G := G) (X := Z) ⟨hH,eH⟩
  refine ⟨Finset.Subset.antisymm (side_min ⟨hJ,eJ⟩) ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset (Finset.union_subset
      (side_mono (by intro p hp; exact Finset.mem_union_left _ hp))
      (side_mono (by intro p hp; simp only [Finset.mem_union] at *; tauto)))
      (side_mono (by intro p hp; simp only [Finset.mem_union] at *; tauto))
  · exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (mU h)).2 h'
  · exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (mW h)).2 h'
  · exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (mH h)).2 h'

end TightRelations

section NormalizedCuts
variable {N : ℕ} {G : GraphModel N}
local notation "V" => Fin G.numVerts
local notation "P" => Finset (Fin (N + 1))

private def cross (A B : Finset V) : ℝ := ∑ u ∈ A, ∑ v ∈ B, G.w u v

private theorem cross_symm (A B : Finset V) : cross (G := G) A B = cross (G := G) B A := by
  unfold cross
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => G.symm v u

private theorem cross_union_left {A B C : Finset V} (h : Disjoint A B) :
    cross (G := G) (A ∪ B) C = cross (G := G) A C + cross (G := G) B C :=
  Finset.sum_union h

private theorem cross_union_right {A B C : Finset V} (h : Disjoint B C) :
    cross (G := G) A (B ∪ C) = cross (G := G) A B + cross (G := G) A C := by
  rw [cross_symm A, cross_union_left h, cross_symm B, cross_symm C]

private theorem cross_zero {A B : Finset V}
    (h : ∀ u ∈ A, ∀ v ∈ B, ¬ (support G).Adj u v) : cross (G := G) A B = 0 :=
  Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv =>
    le_antisymm (le_of_not_gt (h u hu v hv)) (G.nonneg u v)

private theorem no_cross {A B : Finset V} (h : cross (G := G) A B = 0)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) : ¬ (support G).Adj u v := by
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => G.nonneg i j)).mp h u hu
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => G.nonneg u j)).mp h₁ v hv
  exact fun hp => (ne_of_gt hp) h₂

private theorem disjoint_cut {A B : Finset V} (h : Disjoint A B) :
    cutCost G (A ∪ B) + 2 * cross (G := G) A B = cutCost G A + cutCost G B := by
  have hA : Aᶜ = (A ∪ B)ᶜ ∪ B := by
    ext v
    have hAB : ¬ (v ∈ A ∧ v ∈ B) := fun hh => Finset.disjoint_left.mp h hh.1 hh.2
    simp only [Finset.mem_compl, Finset.mem_union]
    tauto
  have hB : Bᶜ = (A ∪ B)ᶜ ∪ A := by
    ext v
    have hAB : ¬ (v ∈ A ∧ v ∈ B) := fun hh => Finset.disjoint_left.mp h hh.1 hh.2
    simp only [Finset.mem_compl, Finset.mem_union]
    tauto
  have h₁ : Disjoint (A ∪ B)ᶜ B :=
    Finset.disjoint_left.mpr fun v hv h' => (Finset.mem_compl.mp hv) (Finset.mem_union_right _ h')
  have h₂ : Disjoint (A ∪ B)ᶜ A :=
    Finset.disjoint_left.mpr fun v hv h' => (Finset.mem_compl.mp hv) (Finset.mem_union_left _ h')
  change cross (G := G) (A ∪ B) (A ∪ B)ᶜ + 2 * cross (G := G) A B =
    cross (G := G) A Aᶜ + cross (G := G) B Bᶜ
  conv_rhs => rw [hA, hB]
  rw [cross_union_left h, cross_union_right h₁, cross_union_right h₂, cross_symm B A]
  linarith

private theorem side_empty : side G (∅ : P) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hv =>
    Finset.notMem_empty _ (side_min ⟨by simp [cutFeasible], by rw [cut_empty, entropy_empty]⟩ hv)

private theorem full_cut : cutCost G (side G (Finset.univ : P)) = 0 := by
  rw [(side_opt _).2, ← Finset.compl_empty, entropy_compl, entropy_empty]

private noncomputable def terminalRegion (G : GraphModel N) (X : P) : Finset (Fin G.numVerts) :=
  X.biUnion fun p => side G {p}

private theorem terminal_subset {X : P} {p : Fin (N + 1)} (hp : p ∈ X) :
    side G {p} ⊆ side G X := side_mono (Finset.singleton_subset_iff.mpr hp)

private theorem region_subset (X : P) : terminalRegion G X ⊆ side G X := by
  intro v hv
  obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hv
  exact terminal_subset hp h

private theorem region_mono {X Y : P} (hXY : X ⊆ Y) : terminalRegion G X ⊆ terminalRegion G Y := by
  intro v hv
  obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨p, hXY hp, h⟩

private theorem region_feasible (X : P) : cutFeasible G X (terminalRegion G X) := by
  intro v p hp
  have hv : v ∈ side G {p} := ((side_opt _).1 v p hp).mpr (Finset.mem_singleton_self p)
  exact ⟨fun h => ((side_opt X).1 v p hp).mp (region_subset X h),
    fun h => Finset.mem_biUnion.mpr ⟨p,h,hv⟩⟩

private abbrev PairAdd (G : GraphModel N) : Prop :=
  ∀ p q : Fin (N + 1), p ≠ q → entropy G {p} + entropy G {q} = entropy G ({p} ∪ {q})

private theorem no_terminal_edge (hpair : PairAdd G) {p q : Fin (N + 1)} (hpq : p ≠ q)
    {u v : V} (hu : u ∈ side G {p}) (hv : v ∈ side G {q}) : ¬ (support G).Adj u v := by
  have hd : Disjoint (side G {p}) (side G {q}) :=
    side_disjoint (Finset.disjoint_singleton.mpr hpq)
  have he := disjoint_cut (G := G) hd
  have h := entropy_le (feasible_union (side_opt (G := G) {p}).1 (side_opt {q}).1)
  rw [(side_opt {p}).2, (side_opt {q}).2, hpair p q hpq] at he
  have hn : 0 ≤ cross (G := G) (side G {p}) (side G {q}) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => G.nonneg i j
  exact no_cross (by linarith) hu hv

private theorem region_cost (hpair : PairAdd G) (X : P) :
    cutCost G (terminalRegion G X) = ∑ p ∈ X, entropy G {p} := by
  classical
  induction X using Finset.induction_on with
  | empty => simp [terminalRegion, cutCost]
  | @insert p X hp ih =>
    have h₁ : Disjoint (side G {p}) (terminalRegion G X) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨q,hq,h'⟩ := Finset.mem_biUnion.mp hw
      have hne : p ≠ q := by
        rintro rfl
        exact hp hq
      exact Finset.disjoint_left.mp (side_disjoint (G := G) (Finset.disjoint_singleton.mpr hne))
        hv h'
    have h₂ : cross (G := G) (side G {p}) (terminalRegion G X) = 0 := by
      apply cross_zero
      intro u hu v hv
      obtain ⟨q,hq,h'⟩ := Finset.mem_biUnion.mp hv
      exact no_terminal_edge hpair (by rintro rfl; exact hp hq) hu h'
    have e := disjoint_cut (G := G) h₁
    rw [h₂, mul_zero, add_zero, ih, (side_opt {p}).2] at e
    simpa only [terminalRegion, Finset.biUnion_insert, Finset.sum_insert hp] using e

private noncomputable def bulk (G : GraphModel N) : Finset (Fin G.numVerts) :=
  side G Finset.univ \ terminalRegion G Finset.univ

private theorem active_bulk {X : P} {v : V} (hv : v ∈ side G X) :
    v ∈ bulk G ∨ v ∈ terminalRegion G X := by
  by_cases ht : v ∈ terminalRegion G Finset.univ
  · right
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ht
    by_cases hmp : p ∈ X
    · exact Finset.mem_biUnion.mpr ⟨p,hmp,hp⟩
    · have hd : Disjoint ({p} : P) X := by simpa
      exact False.elim (Finset.disjoint_left.mp (side_disjoint (G := G) hd) hp hv)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨side_mono (Finset.subset_univ X) hv, ht⟩)

private theorem terminal_bit {p : Fin (N + 1)} {v : V} (hv : v ∈ side G {p}) (X : P) :
    v ∈ side G X ↔ p ∈ X := by
  constructor
  · intro hu
    by_contra h
    have hd : Disjoint ({p} : P) X := by simpa
    exact Finset.disjoint_left.mp (side_disjoint (G := G) hd) hv hu
  · exact fun h => terminal_subset h hv

private theorem bulk_nonempty (hpair : PairAdd G) (p : Fin (N + 1)) (hp : 0 < entropy G {p}) :
    (bulk G).Nonempty := by
  by_contra he
  have hz : cutCost G (side G {p}) = 0 := by
    apply cross_zero
    intro u hu v hv
    have hv' : v ∉ side G {p} := Finset.mem_compl.mp hv
    by_cases hf : v ∈ side G (Finset.univ : P)
    · obtain h | h := active_bulk hf
      · exact he ⟨v,h⟩ |>.elim
      · obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp h
        exact no_terminal_edge hpair (by rintro rfl; exact hv' hq) hu hq
    · exact no_cross full_cut (terminal_subset (Finset.mem_univ p) hu) (Finset.mem_compl.mpr hf)
  exact (ne_of_gt hp) ((side_opt {p}).2 ▸ hz)

private noncomputable def cutGain (X : P) : ℝ := (∑ p ∈ X, entropy G {p}) - entropy G X

private theorem entropy_le_singleton_sum (X : P) :
    entropy G X ≤ ∑ p ∈ X, entropy G {p} := by
  induction X using Finset.induction_on with
  | empty => simp [entropy_empty]
  | @insert p X hp ih =>
    rw [Finset.sum_insert hp, ← Finset.singleton_union]
    have h := entropy_subadd (G := G) {p} X
    linarith

private theorem cutGain_mono {X Y : P} (h : X ⊆ Y) : cutGain (G := G) X ≤ cutGain (G := G) Y := by
  have hd : Disjoint X (Y \ X) := Finset.disjoint_sdiff
  have he : X ∪ (Y \ X) = Y := Finset.union_sdiff_of_subset h
  have hsa := entropy_subadd (G := G) X (Y \ X)
  have hs := Finset.sum_union (f := fun p => entropy G {p}) hd
  rw [he] at hsa hs
  unfold cutGain
  rw [hs]
  linarith [entropy_le_singleton_sum (G := G) (Y \ X)]

private theorem bulk_zero_gain (hpair : PairAdd G) {X : P} (h : cutGain (G := G) X = 0)
    {v : V} (hv : v ∈ bulk G) : v ∉ side G X := by
  have he : cutCost G (terminalRegion G X) = entropy G X := by
    rw [region_cost hpair]
    exact sub_eq_zero.mp h
  have hs := side_min (G := G) ⟨region_feasible X, he⟩
  exact fun h' => (Finset.mem_sdiff.mp hv).2 (region_mono (Finset.subset_univ X) (hs h'))

end NormalizedCuts

section Components
variable {N : ℕ} {G : GraphModel N}
local notation "V" => Fin G.numVerts
local notation "P" => Finset (Fin (N + 1))

private def BulkReach (X : P) (u v : V) : Prop :=
  ∃ w : (support G).Walk u v, ∀ z ∈ w.support, z ∈ bulk G ∧ z ∈ side G X

private noncomputable def component (G : GraphModel N) (X : P) (u : Fin G.numVerts) :
    Finset (Fin G.numVerts) := by
  classical
  exact Finset.univ.filter (BulkReach (G := G) X u)

private theorem mem_component {X : P} {u v : V} :
    v ∈ component G X u ↔ BulkReach (G := G) X u v := by
  classical
  simp [component]

private theorem component_active {X : P} {u v : V} (hv : v ∈ component G X u) :
    v ∈ bulk G ∧ v ∈ side G X := by
  obtain ⟨w, hw⟩ := mem_component.mp hv
  exact hw v w.end_mem_support

private theorem component_contains {X : P} {u : V} (hB : u ∈ bulk G) (hX : u ∈ side G X) :
    u ∈ component G X u := by
  apply mem_component.mpr
  refine ⟨.nil, ?_⟩
  simpa using And.intro hB hX

private theorem component_closed {X : P} {u a b : V} (ha : a ∈ component G X u)
    (hab : (support G).Adj a b) (hB : b ∈ bulk G) (hX : b ∈ side G X) :
    b ∈ component G X u := by
  obtain ⟨w, hw⟩ := mem_component.mp ha
  refine mem_component.mpr ⟨w.concat hab, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  exact hz.elim (hw z) (fun e => e.symm ▸ ⟨hB,hX⟩)

private noncomputable def touching (G : GraphModel N) (X : P) (H : Finset (Fin G.numVerts)) :
    P := by
  classical
  exact X.filter fun p => ∃ u ∈ H, ∃ v ∈ side G {p}, (support G).Adj u v

private theorem mem_touching {X : P} {H : Finset V} {p : Fin (N + 1)} :
    p ∈ touching G X H ↔ p ∈ X ∧ ∃ u ∈ H, ∃ v ∈ side G {p}, (support G).Adj u v := by
  classical
  exact Finset.mem_filter

private theorem touches_positive (hpair : PairAdd G) {X : P} {u : V}
    (hB : u ∈ bulk G) (hX : u ∈ side G X) :
    0 < cutGain (G := G) (touching G X (component G X u)) := by
  let H := component G X u
  let W := side G X
  let A := W \ H
  let L := touching G X H
  let R := terminalRegion G L
  have hH : H ⊆ W := fun v hv => (component_active hv).2
  have hA : cutFeasible G X A := by
    intro v p hp
    have hv : v ∈ side G {p} := ((side_opt _).1 v p hp).mpr (Finset.mem_singleton_self p)
    have hn : v ∉ H := fun hc =>
      (Finset.mem_sdiff.mp (component_active hc).1).2
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hv⟩)
    simp only [A, Finset.mem_sdiff, (side_opt X).1 v p hp, hn, not_false_eq_true, and_true, W]
  have hlt : cutCost G W < cutCost G A := by
    have hle := entropy_le hA
    rw [← (side_opt (G := G) X).2] at hle
    exact lt_of_le_of_ne hle (fun he => by
        have e : cutCost G A = entropy G X := he.symm.trans (side_opt X).2
        exact (Finset.mem_sdiff.mp (side_min ⟨hA,e⟩ hX)).2 (component_contains hB hX))
  have hL : L ⊆ X := fun _ hp => (mem_touching.mp hp).1
  have hRA : R ⊆ A := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨region_subset X (region_mono hL hv), fun hc => ?_⟩
    exact (Finset.mem_sdiff.mp (component_active hc).1).2 (region_mono (Finset.subset_univ L) hv)
  have hno : ∀ s ∈ H, ∀ t ∈ A \ R, ¬ (support G).Adj s t := by
    intro s hs t ht hadj
    obtain ⟨htA, htR⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨htW, htH⟩ := Finset.mem_sdiff.mp htA
    obtain hb | hr := active_bulk htW
    · exact htH (component_closed hs hadj hb htW)
    · obtain ⟨p,hp,hp'⟩ := Finset.mem_biUnion.mp hr
      exact htR (Finset.mem_biUnion.mpr ⟨p,mem_touching.mpr ⟨hp,s,hs,t,hp',hadj⟩,hp'⟩)
  have hc : cross (G := G) H A = cross (G := G) H R := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hRA]
    rw [cross_union_right Finset.disjoint_sdiff, cross_zero hno, add_zero]
  have hAH : Disjoint A H := Finset.sdiff_disjoint
  have hRH : Disjoint R H := hAH.mono_left hRA
  have ee := disjoint_cut (G := G) hAH
  have eA : A ∪ H = W := by rw [Finset.sdiff_union_of_subset hH]
  rw [eA, cross_symm A H, hc] at ee
  have ef := disjoint_cut (G := G) hRH
  rw [cross_symm R H] at ef
  have hF : cutFeasible G L (R ∪ H) := by
    intro v p hp
    have hv : v ∈ side G {p} := ((side_opt _).1 v p hp).mpr (Finset.mem_singleton_self p)
    have hn : v ∉ H := fun hh =>
      (Finset.mem_sdiff.mp (component_active hh).1).2
        (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ p,hv⟩)
    simp [R, hn, region_feasible L v p hp]
  have hle := entropy_le hF
  unfold cutGain
  have eR : cutCost G R = ∑ p ∈ L, entropy G {p} := region_cost hpair L
  change 0 < (∑ p ∈ L, entropy G {p}) - entropy G L
  rw [← eR]
  linarith

end Components

section PathExtension
variable {V : Type} {K : SimpleGraph V}

-- In a forest the edge entering the endpoint is the only route back
-- to any earlier vertex on the path.
private theorem append_away (hK : K.IsAcyclic) {a b c : V}
    (p : K.Walk a b) (q : K.Walk b c)
    (hp : p.IsPath) (hq : q.IsPath) (haway : p.Nil ∨ p.penultimate ∉ q.support) :
    (p.append q).IsPath := by
  classical
  refine (SimpleGraph.Walk.isPath_append p q).mpr ⟨hp, hq.tail, ?_⟩
  intro z hz hqz
  have hzq : z ∈ q.support := List.mem_of_mem_tail hqz
  have nz : z ≠ b := by
    intro eq
    subst z
    have hh := hq.support_nodup
    rw [← q.cons_tail_support, List.nodup_cons] at hh
    exact hh.1 hqz
  rcases haway with hnil | hn
  · have ha : a = b := by
      have he := p.end_mem_support
      rwa [SimpleGraph.Walk.nil_iff_support_eq.mp hnil, List.mem_singleton, eq_comm] at he
    have hz' : z = a := by simpa [SimpleGraph.Walk.nil_iff_support_eq.mp hnil] using hz
    exact nz (hz'.trans ha)
  · have hr : z ∈ p.reverse.support := by simpa using hz
    have he : p.reverse.takeUntil z hr = q.takeUntil z hzq :=
      Subtype.mk.inj ((hK.subsingleton_path b z).elim
        ⟨_, hp.reverse.takeUntil hr⟩ ⟨_, hq.takeUntil hzq⟩)
    have hs : (q.takeUntil z hzq).snd = p.penultimate := by
      rw [← he, SimpleGraph.Walk.snd_takeUntil nz, SimpleGraph.Walk.snd_reverse]
    apply hn
    rw [← hs]
    exact q.support_takeUntil_subset_support hzq ((q.takeUntil z hzq).getVert_mem_support 1)

-- Find the first edge where a touching label enters the coverage bound.
private theorem first_change (P A : V → Prop) {a b c : V} (p : K.Walk a b) (q : K.Walk b c)
    (hpq : (p.append q).IsPath) (hb : ¬ P b) (hc : P c)
    (ha : ∀ z ∈ q.support, A z) :
    ∃ u v, ∃ w : K.Walk a v, w.IsPath ∧ p.length < w.length ∧
      w.penultimate = u ∧ A u ∧ A v ∧ ¬ P u ∧ P v ∧ K.Adj u v := by
  induction q generalizing a with
  | nil => exact False.elim (hb hc)
  | @cons b c d e q ih =>
    have hpre : ((p.concat e).append q).IsPath := by
      rwa [SimpleGraph.Walk.concat_append]
    have hnext : A c := ha c (by simp)
    by_cases hPc : P c
    · exact ⟨b,c,p.concat e,hpre.of_append_left,by simp,by simp,
        ha b (by simp),hnext,hb,hPc,e⟩
    · obtain ⟨u,v,w,hw,hgt,he,hAu,hAv,hPu,hPv,hadj⟩ :=
        ih (p.concat e) hpre hPc hc (fun z hz => ha z (by simp [hz]))
      exact ⟨u,v,w,hw,lt_trans (by simp) hgt,he,hAu,hAv,hPu,hPv,hadj⟩

end PathExtension

end D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
