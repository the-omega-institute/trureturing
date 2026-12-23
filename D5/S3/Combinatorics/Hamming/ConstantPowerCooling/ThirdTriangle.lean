/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two triangular factors in a decomposition of K7 force a third. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorIncidence

/-! Triangle forcing from Research 23, comment 7890849834. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

def factorData (V R G : Finset W) (r g b : W → Finset W) : Prop :=
  V.card = 7 ∧ R ⊆ V ∧ G ⊆ V ∧ G.card = 3 ∧
  (∀ x ∈ R, r x = R.erase x) ∧ (∀ x ∈ G, g x = G.erase x) ∧
  ∀ x ∈ V, (b x).card = 2 ∧ b x ⊆ V.erase x ∧ Disjoint (r x) (g x) ∧
    ∀ y ∈ V, y ≠ x → (x ∈ g y ↔ y ∈ g x) ∧ (x ∈ b y ↔ y ∈ b x) ∧
      (y ∈ r x ∨ y ∈ g x ∨ y ∈ b x)

def blueShape (V R G : Finset W) (b : W → Finset W) : Prop :=
  (R ∩ G).card = 1 ∧ (R \ G).card = 2 ∧ (G \ R).card = 2 ∧
  (∀ x ∈ R \ G, b x = G \ R) ∧ (∀ x ∈ G \ R, b x = R \ G) ∧
  let T := V \ ((R \ G) ∪ (G \ R))
  T.card = 3 ∧ R ∩ G ⊆ T ∧ ∀ x ∈ T, b x = T.erase x

theorem third_triangle (V R G : Finset W) (r g b : W → Finset W)
    (h : factorData V R G r g b) (nr : R.card = 3) : blueShape V R G b := by
  obtain ⟨nv,rv,gv,ng,red,green,f⟩ := h
  have small : (R ∩ G).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xr,xg⟩ := mem_inter.mp hx
    obtain ⟨yr,yg⟩ := mem_inter.mp hy
    by_contra ne
    have d := (f x (rv xr)).2.2.1
    rw [red x xr,green x xg] at d
    exact disjoint_left.mp d (mem_erase.mpr ⟨Ne.symm ne,yr⟩) (mem_erase.mpr ⟨Ne.symm ne,yg⟩)
  have cross (x) (hx : x ∈ R \ G) (y) (hy : y ∈ G \ R) : y ∈ b x ∧ x ∈ b y := by
    obtain ⟨xr,xg⟩ := mem_sdiff.mp hx
    obtain ⟨yg,yr⟩ := mem_sdiff.mp hy
    obtain ⟨gs,bs,c⟩ := (f x (rv xr)).2.2.2 y (gv yg) (fun e => yr (e.symm ▸ xr))
    have hit : y ∈ b x := by
      rcases c with a | a | a
      · rw [red x xr] at a
        exact (yr (mem_erase.mp a).2).elim
      · have z := gs.mpr a
        rw [green y yg] at z
        exact (xg (mem_erase.mp z).2).elim
      · exact a
    exact ⟨hit,bs.mpr hit⟩
  have a : (R \ G).card = 3 - (R ∩ G).card := by rw [card_sdiff,inter_comm,nr]
  have d : (G \ R).card = 3 - (R ∩ G).card := by rw [card_sdiff,ng]
  have center : (R ∩ G).card = 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R \ G).card by omega)
    have sub : G \ R ⊆ b x := fun y hy => (cross x hx y hy).1
    have le := card_le_card sub
    rw [(f x (rv (mem_sdiff.mp hx).1)).1] at le
    omega
  have left (x) (hx : x ∈ R \ G) : b x = G \ R := by
    symm
    apply eq_of_subset_of_card_le (fun y hy => (cross x hx y hy).1)
    rw [(f x (rv (mem_sdiff.mp hx).1)).1]
    omega
  have right (y) (hy : y ∈ G \ R) : b y = R \ G := by
    symm
    apply eq_of_subset_of_card_le (fun x hx => (cross x hx y hy).2)
    rw [(f y (gv (mem_sdiff.mp hy).1)).1]
    omega
  let U := (R \ G) ∪ (G \ R)
  have uv : U ⊆ V := union_subset (sdiff_subset.trans rv) (sdiff_subset.trans gv)
  have dis : Disjoint (R \ G) (G \ R) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have nt : (V \ U).card = 3 := by
    rw [card_sdiff_of_subset uv,nv]
    unfold U
    rw [card_union_of_disjoint dis]
    omega
  refine ⟨center,by omega,by omega,left,right,nt,?_,?_⟩
  · intro x hx
    obtain ⟨xr,xg⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨rv xr,fun h => (mem_union.mp h).elim
      (fun z => (mem_sdiff.mp z).2 xg) (fun z => (mem_sdiff.mp z).2 xr)⟩
  · intro x hx
    obtain ⟨xv,xu⟩ := mem_sdiff.mp hx
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨ne,yv⟩ := mem_erase.mp ((f x xv).2.1 hy)
      have z := ((f x xv).2.2.2 y yv ne).2.1.mpr hy
      refine mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨yv,fun h => xu ?_⟩⟩
      rcases mem_union.mp h with l | l
      · rw [left y l] at z
        exact mem_union_right _ z
      · rw [right y l] at z
        exact mem_union_left _ z
    · rw [card_erase_of_mem hx,nt,(f x xv).1]

end CPECCBridge.Biplane
