/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exterior rows through a core point carry three two-factors. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ThirdTriangle

/-! Exterior incidence from Research 23, comment 7892931836. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

abbrev RowSet (W : Type*) := Finset (Finset W)

def partners (L : RowSet W) (T B : Finset W) : RowSet W :=
  (L.erase B).filter fun C => ∃ y ∈ T ∩ B, y ∈ C

private theorem swap_partner {L : RowSet W} {B C : Finset W}
    (hb : B ∈ L) (hc : C ∈ L) (T : Finset W) :
    C ∈ partners L T B ↔ B ∈ partners L T C := by
  simp only [partners,mem_filter,mem_erase,hb,hc,mem_inter]
  constructor
  · rintro ⟨⟨ne,_⟩,y,⟨a,b⟩,c⟩
    exact ⟨⟨ne.symm,trivial⟩,y,⟨a,c⟩,b⟩
  · rintro ⟨⟨ne,_⟩,y,⟨a,b⟩,c⟩
    exact ⟨⟨ne.symm,trivial⟩,y,⟨a,c⟩,b⟩

private theorem partner_count {L : RowSet W} {B T : Finset W}
    (hb : B ∈ L) (two : (T ∩ B).card = 2)
    (col : ∀ y ∈ T, (L.filter fun C => y ∈ C).card = 2)
    (unique : ∀ C ∈ L.erase B, ∀ y ∈ T ∩ B, y ∈ C → ∀ z ∈ T ∩ B, z ∈ C → y = z) :
    (partners L T B).card = 2 := by
  have one (y) (hy : y ∈ T ∩ B) :
      ∃ C, ((L.filter fun C => y ∈ C).erase B) = {C} := by
    obtain ⟨yt,yb⟩ := mem_inter.mp hy
    apply card_eq_one.mp
    rw [card_erase_of_mem (mem_filter.mpr ⟨hb,yb⟩),col y yt]
  choose f hf using one
  have aux (y) (hy : y ∈ T ∩ B) (C) :
      C ∈ L.erase B ∧ y ∈ C ↔ C = f y hy := by
    rw [← mem_singleton,← hf y hy]
    simp only [mem_erase,mem_filter,and_assoc]
  rw [← two]
  symm
  apply card_bij f
  · intro y hy
    obtain ⟨h,c⟩ := (aux y hy _).mpr rfl
    exact mem_filter.mpr ⟨h,y,hy,c⟩
  · intro y hy z hz e
    obtain ⟨h,c⟩ := (aux y hy _).mpr rfl
    exact unique _ h y hy c z hz ((aux z hz _).mpr e).2
  · intro C hc
    obtain ⟨h,y,hy,c⟩ := mem_filter.mp hc
    exact ⟨y,hy,((aux y hy C).mp ⟨h,c⟩).symm⟩

def localFactors (L : RowSet W) (r g b : Finset W → RowSet W) : Prop :=
  (∀ B ∈ L, (r B).card = 2 ∧ (g B).card = 2 ∧ (b B).card = 2 ∧
    Disjoint (r B) (g B) ∧ Disjoint (r B ∪ g B) (b B) ∧
    r B ∪ g B ∪ b B = L.erase B) ∧
  ∀ U ⊆ L, U.card = 3 → (∀ B ∈ U, r B = U.erase B) →
    ∀ V ⊆ L, V.card = 3 → (∀ B ∈ V, g B = V.erase B) → blueShape L U V b

def exteriorColors (D : Finset W) (R K : RowSet W) : Prop :=
  ∀ x ∈ D,
    let L := (R \ K).filter fun B => x ∈ B
    let M := K.filter fun A => x ∉ A
    L.card = 7 ∧ M.card = 3 ∧
    ∀ A ∈ M, ∀ E ∈ M, ∀ F ∈ M, A ≠ E → A ≠ F → E ≠ F →
      localFactors L (partners L (A \ D)) (partners L (E \ D)) (partners L (F \ D))

private theorem assemble {L : RowSet W} {A E F : Finset W}
    (nl : L.card = 7)
    (h : ∀ B ∈ L, (partners L A B).card = 2 ∧ (partners L E B).card = 2 ∧
      (partners L F B).card = 2 ∧ Disjoint (partners L A B) (partners L E B) ∧
      Disjoint (partners L A B ∪ partners L E B) (partners L F B)) :
    localFactors L (partners L A) (partners L E) (partners L F) := by
  have cover (B) (hb : B ∈ L) :
      partners L A B ∪ partners L E B ∪ partners L F B = L.erase B := by
    obtain ⟨a,e,f,d,t⟩ := h B hb
    apply eq_of_subset_of_card_le
    · exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    · rw [card_union_of_disjoint t,card_union_of_disjoint d,a,e,f,card_erase_of_mem hb,nl]
  constructor
  · intro B hb
    obtain ⟨a,e,f,d,t⟩ := h B hb
    exact ⟨a,e,f,d,t,cover B hb⟩
  · intro U ul nu ru V vl nv gv
    apply third_triangle L U V (partners L A) (partners L E) (partners L F) _ nu
    refine ⟨nl,ul,vl,nv,ru,gv,?_⟩
    intro B hb
    obtain ⟨_,_,f,d,_⟩ := h B hb
    refine ⟨f,filter_subset _ _,d,?_⟩
    intro C hc ne
    refine ⟨swap_partner hc hb E,swap_partner hc hb F,?_⟩
    have z := mem_erase.mpr ⟨ne,hc⟩
    rw [← cover B hb,mem_union,mem_union,or_assoc] at z
    exact z

set_option maxHeartbeats 1200000 in
theorem exterior_factors (P : Finset W) (R : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (D : Finset W) (dp : D ⊆ P) (nd : D.card = 7)
    (H : Finset (Finset W)) (hr : H ⊆ R) (hit : ∀ A ∈ H, (D ∩ A).card = 4)
    (nh : H.card = 6) :
    ∃ K, H ⊆ K ∧ K ⊆ R ∧ K.card = 7 ∧ exteriorBlock P D R K ∧
      exteriorColors D R K := by
  obtain ⟨K,hk,kr,nk,h⟩ := exterior_incidence P R np nr sub size pair D dp nd H hr hit nh
  refine ⟨K,hk,kr,nk,h,?_⟩
  intro x dx L M
  obtain ⟨Y,yk⟩ := card_pos.mp (show 0 < K.card by omega)
  have nl : L.card = 7 := (h.2.2.2 x dx Y yk).1
  have nm : M.card = 3 := by
    have deg := (quotient_columns P R np nr sub size pair).1 x (dp dx)
    have e : L = (R.filter fun B => x ∈ B) \ (K.filter fun B => x ∈ B) := by
      ext B
      simp only [L,mem_filter,mem_sdiff]
      tauto
    have s := card_filter_add_card_filter_not (s := K) (fun B => x ∈ B)
    rw [e,card_sdiff_of_subset (filter_subset_filter _ kr),deg] at nl
    unfold M
    omega
  refine ⟨nl,nm,?_⟩
  intro A ha E he F hf ae af ef
  apply assemble nl
  intro B hb
  have row (C) (hc : C ∈ L) : C ∈ R ∧ x ∈ C := by
    obtain ⟨c,z⟩ := mem_filter.mp hc
    exact ⟨(mem_sdiff.mp c).1,z⟩
  have common (C) (hc : C ∈ L.erase B) :
      ((B ∩ C).erase x).card ≤ 1 := by
    obtain ⟨ne,cl⟩ := mem_erase.mp hc
    rw [card_erase_of_mem (mem_inter.mpr ⟨(row B hb).2,(row C cl).2⟩),
      pair B (row B hb).1 C (row C cl).1 ne.symm]
  have outside {U y} (m : y ∈ (U \ D) ∩ B) {C : Finset W} (c : y ∈ C) :
      y ∈ (B ∩ C).erase x := by
    obtain ⟨u,b⟩ := mem_inter.mp m
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp u).2 (e.symm ▸ dx),mem_inter.mpr ⟨b,c⟩⟩
  have count (U) (hu : U ∈ M) : (partners L (U \ D) B).card = 2 := by
    obtain ⟨uk,ux⟩ := mem_filter.mp hu
    have p := h.2.2.2 x dx U uk
    dsimp only at p
    rw [ite_eq_right ux] at p
    apply partner_count hb (p.2.2.1 B hb) p.2.2.2
    intro C hc y m c z n d
    exact card_le_one.mp (common C hc) y (outside m c) z (outside n d)
  have diff (U) (hu : U ∈ M) (V) (hv : V ∈ M) (ne : U ≠ V) :
      Disjoint (partners L (U \ D) B) (partners L (V \ D) B) := by
    apply disjoint_left.mpr
    intro C u v
    obtain ⟨hc,y,m,c⟩ := mem_filter.mp u
    obtain ⟨_,z,n,d⟩ := mem_filter.mp v
    have eq := card_le_one.mp (common C hc) y (outside m c) z (outside n d)
    subst z
    obtain ⟨yu,yd⟩ := mem_sdiff.mp (mem_inter.mp m).1
    have yv := (mem_sdiff.mp (mem_inter.mp n).1).1
    have py := sub B (row B hb).1 (mem_inter.mp m).2
    have s := h.2.2.1 y (mem_sdiff.mpr ⟨py,yd⟩)
    exact ne (card_le_one.mp s.le U (mem_filter.mpr ⟨(mem_filter.mp hu).1,yu⟩)
      V (mem_filter.mpr ⟨(mem_filter.mp hv).1,yv⟩))
  exact ⟨count A ha,count E he,count F hf,diff A ha E he ae,
    disjoint_union_left.mpr ⟨diff A ha F hf af,diff E he F hf ef⟩⟩

end CPECCBridge.Biplane
