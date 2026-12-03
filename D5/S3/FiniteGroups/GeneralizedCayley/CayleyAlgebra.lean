/- GID: D5/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/CayleyAlgebra
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Generalized Cayley adjacency and right-coset capacities. -/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.Set.Card

namespace D5.S3.FiniteGroups.GeneralizedCayley

open Set Function

variable {G : Type*} [Group G]

def rightCoset (H : Subgroup G) (x : G) : Set G :=
  {y | ∃ h : G, h ∈ H ∧ h * x = y}

def leftCoset (H : Subgroup G) (x : G) : Set G :=
  {y | ∃ h : G, h ∈ H ∧ x * h = y}

def TAlpha (α : G ≃* G) : Set G := {g | α g = g⁻¹}
def iota (α : G ≃* G) (g : G) : G := α (g⁻¹)
def omega (α : G ≃* G) : Set G := {g | ∃ x : G, α (x⁻¹) * x = g}
def Omega (α : G ≃* G) : Set G := {g | g ∈ TAlpha α ∧ g ∉ omega α}
def inverseImage (S : Set G) : Set G := {g | g⁻¹ ∈ S}
def Admissible (α : G ≃* G) (S : Set G) : Prop :=
  Disjoint S (omega α) ∧ α '' S = inverseImage S
def generalizedCayleyGraph (α : G ≃* G) (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun g h => α (g⁻¹) * h ∈ S)
noncomputable def neighborCount (Γ : SimpleGraph G) (C : Set G) (v : G) : Nat :=
  {w : G | w ∈ C ∧ Γ.Adj v w}.ncard
def IsRegularSet (Γ : SimpleGraph G) (C : Set G) (a b : Nat) : Prop :=
  (∀ v, v ∈ C → neighborCount Γ C v = a) ∧
  (∀ v, v ∉ C → neighborCount Γ C v = b)
def IsPerfectCode (Γ : SimpleGraph G) (C : Set G) : Prop := IsRegularSet Γ C 0 1
def SubgroupRegularSet (α : G ≃* G) (H : Subgroup G) (a b : Nat) : Prop :=
  ∃ S : Set G, Admissible α S ∧ IsRegularSet (generalizedCayleyGraph α S) H a b
def SubgroupPerfectCode (α : G ≃* G) (H : Subgroup G) : Prop :=
  ∃ S : Set G, Admissible α S ∧ IsPerfectCode (generalizedCayleyGraph α S) H
def AlphaInvariant (α : G ≃* G) (H : Subgroup G) : Prop :=
  ∀ h : G, h ∈ H → α h ∈ H
def OmegaIsSubgroup (α : G ≃* G) : Prop :=
  ∃ K : Subgroup G, ∀ g : G, g ∈ K ↔ g ∈ omega α

variable {α : G ≃* G} (ha : Involutive α) {H : Subgroup G}

lemma iota_mul (x y : G) : iota α (x * y) = iota α y * iota α x := by
  simp [iota, mul_inv_rev]

include ha in
lemma iota_involutive : Involutive (iota α) := by
  intro x
  simpa [iota, ← map_inv] using ha x

include ha in
lemma omega_fixed {w : G} (hw : w ∈ omega α) : iota α w = w := by
  obtain ⟨u, rfl⟩ := hw
  change iota α (iota α u * u) = _
  rw [iota_mul, iota_involutive ha]
  rfl

lemma fixed_iff {x : G} : iota α x = x ↔ x ∈ TAlpha α := by
  change α (x⁻¹) = x ↔ α x = x⁻¹
  rw [map_inv, inv_eq_iff_eq_inv]

include ha in
lemma alpha_mem_iff (hH : AlphaInvariant α H) (x : G) : α x ∈ H ↔ x ∈ H :=
  ⟨fun hx => ha x ▸ hH _ hx, hH _⟩

include ha in
lemma iota_mem_iff (hH : AlphaInvariant α H) (x : G) : iota α x ∈ H ↔ x ∈ H := by
  simp [iota, alpha_mem_iff ha hH]

include ha in
lemma admissible_iff {S : Set G} :
    Admissible α S ↔ Disjoint S (omega α) ∧ (∀ x, iota α x ∈ S ↔ x ∈ S) := by
  have hi := iota_involutive ha
  unfold Admissible
  constructor
  · rintro ⟨hd, hs⟩
    refine ⟨hd, fun x => ?_⟩
    have hp (y : G) (hy : y ∈ S) : iota α y ∈ S := by
      have hy' : α y ∈ inverseImage S := hs ▸ mem_image_of_mem α hy
      simpa [inverseImage, iota] using hy'
    exact ⟨fun hx => hi x ▸ hp _ hx, hp _⟩
  · rintro ⟨hd, hs⟩
    refine ⟨hd, ?_⟩
    ext y
    change (∃ x ∈ S, α x = y) ↔ y⁻¹ ∈ S
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [iota] using (hs x).2 hx
    · intro hy
      refine ⟨α y, ?_, ha y⟩
      simpa [iota] using (hs (y⁻¹)).2 hy

include ha in
lemma graph_adj_iff {S : Set G} (hs : Admissible α S) (x y : G) :
    (generalizedCayleyGraph α S).Adj x y ↔ iota α x * y ∈ S := by
  have hinv := ((admissible_iff ha).1 hs).2
  have hsym : iota α (iota α y * x) = iota α x * y := by
    rw [iota_mul, iota_involutive ha]
  rw [generalizedCayleyGraph, SimpleGraph.fromRel_adj]
  change (x ≠ y ∧ (iota α x * y ∈ S ∨ iota α y * x ∈ S)) ↔ _
  rw [← (hinv (iota α y * x)), hsym, or_self]
  refine ⟨And.right, fun hy => ⟨?_, hy⟩⟩
  intro hxy
  subst y
  exact Set.disjoint_left.mp hs.1 hy ⟨x, rfl⟩

include ha in
theorem neighbor_count_rightCoset (hH : AlphaInvariant α H) {S : Set G}
    (hs : Admissible α S) (x : G) :
    neighborCount (generalizedCayleyGraph α S) H x = (S ∩ rightCoset H x).ncard := by
  let f : G → G := fun y => iota α (iota α x * y)
  have hf (y : G) : f y = iota α y * x := by
    change iota α (iota α x * y) = _
    rw [iota_mul, iota_involutive ha x]
  have hinj : Injective f := by
    intro y z heq
    rw [hf, hf] at heq
    exact (iota_involutive ha).injective (mul_right_cancel heq)
  unfold neighborCount
  rw [← hinj.injOn.ncard_image]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hadj⟩, rfl⟩
    exact ⟨(((admissible_iff ha).1 hs).2 _).2 ((graph_adj_iff ha hs x y).1 hadj),
      iota α y, (iota_mem_iff ha hH y).2 hy, hf y |>.symm⟩
  · rintro ⟨hz, u, hu, rfl⟩
    have hfu : f (iota α u) = u * x := by rw [hf, iota_involutive ha]
    refine ⟨iota α u, ⟨(iota_mem_iff ha hH u).2 hu, (graph_adj_iff ha hs x _).2 ?_⟩, hfu⟩
    apply (((admissible_iff ha).1 hs).2 _).1
    change f (iota α u) ∈ S
    rwa [hfu]

def twist (α : G ≃* G) (h x : G) : G := h⁻¹ * x * α h

include ha in
lemma twist_commutes (h x : G) : iota α (twist α h x) = twist α h (iota α x) := by
  simp [twist, iota, mul_inv_rev, map_mul, ← map_inv, ha (h⁻¹), mul_assoc]

lemma twist_inverse (h x : G) : twist α h⁻¹ (twist α h x) = x := by
  simp [twist, ← mul_assoc]

include ha in
lemma twist_omega (h x : G) : twist α h x ∈ omega α ↔ x ∈ omega α := by
  have forward (k : G) {y : G} (hy : y ∈ omega α) : twist α k y ∈ omega α := by
    obtain ⟨u, rfl⟩ := hy
    exact ⟨u * α k, by simp [twist, mul_inv_rev, ← map_inv, ha (k⁻¹), mul_assoc]⟩
  exact ⟨fun hx => twist_inverse (α := α) h x ▸ forward h⁻¹ hx, forward h⟩

lemma rightCoset_eq_of_mem {x y : G} (hy : y ∈ rightCoset H x) :
    rightCoset H y = rightCoset H x := by
  obtain ⟨h, hh, rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * h, H.mul_mem hk hh, mul_assoc _ _ _⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * h⁻¹, H.mul_mem hk (H.inv_mem hh), by simp [mul_assoc]⟩

lemma twist_rightCoset (h x : G) (hh : h ∈ H) :
    twist α h '' rightCoset H x = rightCoset H (x * α h) := by
  ext z
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨h⁻¹ * k, H.mul_mem (H.inv_mem hh) hk, by simp [twist, mul_assoc]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨h * k * x, ⟨h * k, H.mul_mem hh hk, rfl⟩, by simp [twist, mul_assoc]⟩

abbrev D (H : Subgroup G) (x : G) := DoubleCoset.doubleCoset x (H : Set G) H

include ha in
lemma iota_doubleCoset (hH : AlphaInvariant α H) (x : G) :
    iota α '' D H x = D H (iota α x) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hy
    exact DoubleCoset.mem_doubleCoset.2
      ⟨iota α k, (iota_mem_iff ha hH k).2 hk, iota α h, (iota_mem_iff ha hH h).2 hh,
        by rw [iota_mul, iota_mul, mul_assoc]⟩
  · intro hz
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hz
    refine ⟨iota α k * x * iota α h, DoubleCoset.mem_doubleCoset.2
      ⟨_, (iota_mem_iff ha hH k).2 hk, _, (iota_mem_iff ha hH h).2 hh, rfl⟩, ?_⟩
    simp only [iota_mul, iota_involutive ha h, iota_involutive ha k, mul_assoc]

include ha in
lemma twist_transitive_on_rows (hH : AlphaInvariant α H) {x y : G}
    (hy : y ∈ D H x) : ∃ h ∈ H, twist α h '' rightCoset H x = rightCoset H y := by
  obtain ⟨k, hk, l, hl, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hy
  refine ⟨α l, hH l hl, ?_⟩
  rw [twist_rightCoset _ _ (hH l hl), ha l]
  exact (rightCoset_eq_of_mem ⟨k, hk, (mul_assoc _ _ _).symm⟩).symm

lemma rightCoset_self (H : Subgroup G) (x : G) : x ∈ rightCoset H x :=
  ⟨1, H.one_mem, one_mul x⟩

lemma rightCoset_eq_image (H : Subgroup G) (x : G) :
    rightCoset H x = (fun h : G => h * x) '' (H : Set G) := rfl

lemma rightCoset_card (H : Subgroup G) (x : G) :
    (rightCoset H x).ncard = (H : Set G).ncard := by
  rw [rightCoset_eq_image]
  exact Set.InjOn.ncard_image (fun _ _ _ _ h => mul_right_cancel h)

lemma rightCoset_one (H : Subgroup G) : rightCoset H 1 = (H : Set G) := by
  ext y
  change (∃ h, h ∈ H ∧ h * 1 = y) ↔ y ∈ H
  simp

lemma mem_iff_coset_eq (H : Subgroup G) (x : G) :
    x ∈ H ↔ rightCoset H x = (H : Set G) := by
  rw [← rightCoset_one H]
  exact ⟨fun hx => rightCoset_eq_of_mem ⟨x, hx, mul_one _⟩,
    fun he => by
      have hh := rightCoset_self H x
      rw [he, rightCoset_one] at hh
      exact hh⟩

theorem capacity_of_intersects (K : Subgroup G) {x : G}
    (hint : (rightCoset H x ∩ (K : Set G)).Nonempty) :
    (rightCoset H x \ (K : Set G)).ncard = ((H : Set G) \ (K : Set G)).ncard := by
  obtain ⟨w, hw, hwK⟩ := hint
  rw [← rightCoset_eq_of_mem hw]
  have he : rightCoset H w \ (K : Set G) =
      (fun h : G => h * w) '' ((H : Set G) \ (K : Set G)) := by
    ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
      exact ⟨u, ⟨hu, fun huK => hnot (K.mul_mem huK hwK)⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hunot⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, fun h => hunot ?_⟩
      simpa using K.mul_mem h (K.inv_mem hwK)
  rw [he]
  exact Set.InjOn.ncard_image (fun _ _ _ _ h => mul_right_cancel h)

noncomputable def Lmin (α : G ≃* G) (H : Subgroup G) [Fintype G] : Nat := by
  classical
  let xs := Finset.univ.filter (fun x : G => x ∉ H)
  exact if h : xs.Nonempty then
    xs.inf' h (fun x => (rightCoset H x \ omega α).ncard)
  else 0

lemma le_Lmin_iff [Fintype G] (hproper : (H : Set G) ≠ univ) (b : ℕ) :
    b ≤ Lmin α H ↔ ∀ x ∉ H, b ≤ (rightCoset H x \ omega α).ncard := by
  classical
  have hn : (Finset.univ.filter (fun x : G => x ∉ H)).Nonempty := by
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hproper
    exact ⟨x, by simpa using hx⟩
  simp [Lmin, hn, Finset.le_inf'_iff]

theorem Lmin_eq_piecewise [Fintype G] (hproper : (H : Set G) ≠ univ)
    (hW : OmegaIsSubgroup α) [Decidable (omega α ⊆ (H : Set G))] :
    Lmin α H = if omega α ⊆ (H : Set G) then (H : Set G).ncard
      else ((H : Set G) \ omega α).ncard := by
  classical
  obtain ⟨K, hK⟩ := hW
  have hKW : (K : Set G) = omega α := Set.ext hK
  have cap (x : G) : (rightCoset H x \ omega α).ncard =
      if (rightCoset H x ∩ omega α).Nonempty then ((H : Set G) \ omega α).ncard
      else (H : Set G).ncard := by
    split
    · rw [← hKW] at *
      exact capacity_of_intersects K (by assumption)
    · rename_i he
      have hd : rightCoset H x \ omega α = rightCoset H x := by
        ext y
        exact ⟨And.left, fun hy => ⟨hy, fun hw => he ⟨y, hy, hw⟩⟩⟩
      rw [hd, rightCoset_card]
  split
  · rename_i hsub
    have he (x : G) (hx : x ∉ H) :
        (rightCoset H x \ omega α).ncard = (H : Set G).ncard := by
      rw [cap]
      split
      · rename_i h
        exfalso
        rcases h with ⟨w, hw, hwW⟩
        obtain ⟨u, hu, rfl⟩ := hw
        have hh : u⁻¹ * (u * x) ∈ H := H.mul_mem (H.inv_mem hu) (hsub hwW)
        exact hx (by simpa using hh)
      · rfl
    apply le_antisymm
    · obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hproper
      simpa [he x hx] using (le_Lmin_iff (α := α) hproper _).1 le_rfl x hx
    · exact (le_Lmin_iff hproper _).2 fun x hx => (he x hx).ge
  · rename_i hsub
    obtain ⟨w, hw, hwH⟩ := Set.not_subset.mp hsub
    have he : (rightCoset H w \ omega α).ncard = ((H : Set G) \ omega α).ncard := by
      rw [cap]
      exact ite_eq_left ⟨w, rightCoset_self H w, hw⟩
    apply le_antisymm
    · simpa [he] using (le_Lmin_iff (α := α) hproper _).1 le_rfl w hwH
    · apply (le_Lmin_iff hproper _).2
      intro x _
      rw [cap]
      split
      · exact le_rfl
      · exact Set.ncard_le_ncard Set.sdiff_subset

lemma iota_rightCoset (hH : AlphaInvariant α H) (x : G) (ha : Involutive α) :
    iota α '' rightCoset H x = leftCoset H (iota α x) := by
  ext z
  constructor
  · rintro ⟨y, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨iota α h, (iota_mem_iff ha hH h).2 hh, (iota_mul h x).symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨iota α h * x, ⟨iota α h, (iota_mem_iff ha hH h).2 hh, rfl⟩, by
      rw [iota_mul, iota_involutive ha h]⟩

theorem doubleCoset_cells (x r s : G) (hr : r ∈ D H x) (hs : s ∈ D H x) :
    (rightCoset H r ∩ leftCoset H s).Nonempty ∧
    (rightCoset H r ∩ leftCoset H s).ncard = (rightCoset H x ∩ leftCoset H x).ncard := by
  obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hr
  obtain ⟨w, hw, z, hz, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hs
  have hr' : rightCoset H (u * x * v) = rightCoset H (x * v) :=
    rightCoset_eq_of_mem ⟨u, hu, (mul_assoc _ _ _).symm⟩
  have hs' : leftCoset H (w * x * z) = leftCoset H (w * x) := by
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨z * h, H.mul_mem hz hh, (mul_assoc _ _ _).symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨z⁻¹ * h, H.mul_mem (H.inv_mem hz) hh, by simp [mul_assoc]⟩
  rw [hr', hs']
  let f : G → G := fun y => w * y * v
  have himage : f '' (rightCoset H x ∩ leftCoset H x) =
      rightCoset H (x * v) ∩ leftCoset H (w * x) := by
    ext y
    constructor
    · rintro ⟨a, ⟨⟨h, hh, hEq⟩, k, hk, kEq⟩, rfl⟩
      exact ⟨⟨w * h, H.mul_mem hw hh, by rw [← hEq]; simp [f, mul_assoc]⟩,
        ⟨k * v, H.mul_mem hk hv, by rw [← kEq]; simp [f, mul_assoc]⟩⟩
    · rintro ⟨⟨h, hh, hEq⟩, k, hk, kEq⟩
      refine ⟨w⁻¹ * y * v⁻¹, ⟨?_, ?_⟩, by simp [f, mul_assoc]⟩
      · exact ⟨w⁻¹ * h, H.mul_mem (H.inv_mem hw) hh, by rw [← hEq]; simp [mul_assoc]⟩
      · exact ⟨k * v⁻¹, H.mul_mem hk (H.inv_mem hv), by rw [← kEq]; simp [mul_assoc]⟩
  rw [← himage]
  exact ⟨⟨f x, x, ⟨rightCoset_self H x, 1, H.one_mem, mul_one x⟩, rfl⟩,
    Set.InjOn.ncard_image (fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h))⟩

end D5.S3.FiniteGroups.GeneralizedCayley
