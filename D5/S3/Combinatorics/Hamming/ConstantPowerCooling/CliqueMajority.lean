/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Tight maximum clique families admit majority and pairwise gluing. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ForcedCoreProduct

/-! Intersection and union counting for maximum cliques in cooling shadows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem mem_core {F : Finset (Finset V)} {x : V} :
    x ∈ commonCore F ↔ ∀ A ∈ F, x ∈ A := by
  simp [commonCore]

private theorem core_step (G : SimpleGraph V) (r : ℕ)
    (hfree : G.CliqueFree (r + 1)) (F : Finset (Finset V)) (h : F.Nonempty)
    (ho : ∀ B ∈ F, G.IsClique (B : Set V) ∧ B.card = r)
    (A : Finset V) (hA : G.IsClique (A : Set V)) (ha : A.card = r) :
    (commonCore F).card + (F.biUnion id).card ≤
      (commonCore (insert A F)).card + ((insert A F).biUnion id).card := by
  let S := commonCore F
  let U := F.biUnion id
  have cross : ∀ x ∈ S, ∀ y ∈ U, x ≠ y → G.Adj x y := by
    intro x hx y hy hne
    obtain ⟨B, hb, hyb⟩ := Finset.mem_biUnion.mp hy
    exact (ho B hb).1 (mem_core.mp hx B hb) hyb hne
  have hs : S ⊆ U := by
    obtain ⟨B, hb⟩ := h
    exact fun x hx => Finset.mem_biUnion.mpr ⟨B, hb, mem_core.mp hx B hb⟩
  let T := S ∪ (A ∩ U)
  have ht : G.IsClique (T : Set V) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx
    · exact cross x hx y ((Finset.mem_union.mp hy).elim
        (fun hys => hs hys) (fun hya => (Finset.mem_inter.mp hya).2)) hne
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact (cross y hy x (Finset.mem_inter.mp hx).2 hne.symm).symm
      · exact hA (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne
  have hbound : T.card ≤ r := by
    by_contra! hgt
    obtain ⟨B, hb, hcard⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ T.card from hgt)
    exact hfree B ⟨fun _ hx _ hy hne => ht (hb hx) (hb hy) hne, hcard⟩
  have he : S ∩ (A ∩ U) = commonCore (insert A F) := by
    ext x
    simp only [Finset.mem_inter, mem_core, Finset.forall_mem_insert]
    exact ⟨fun z => ⟨z.2.1, mem_core.mp z.1⟩, fun z =>
      ⟨mem_core.mpr z.2, z.1, hs (mem_core.mpr z.2)⟩⟩
  have h1 := Finset.card_union_add_card_inter S (A ∩ U)
  rw [he] at h1
  have h2 := Finset.card_union_add_card_inter A U
  rw [Finset.biUnion_insert]
  change (S ∪ (A ∩ U)).card ≤ r at hbound
  change S.card + U.card ≤ (commonCore (insert A F)).card + (A ∪ U).card
  omega

theorem tight_clique_subfamily (G : SimpleGraph V) (r : ℕ)
    (hfree : G.CliqueFree (r + 1)) (F : Finset (Finset V))
    (hc : ∀ A ∈ F, G.IsClique (A : Set V) ∧ A.card = r)
    (ht : (commonCore F).card + (F.biUnion id).card = 2 * r)
    (E : Finset (Finset V)) (he : E.Nonempty) (hs : E ⊆ F) :
    (commonCore E).card + (E.biUnion id).card = 2 * r := by
  have mono : ∀ D : Finset (Finset V), D ⊆ F →
      (commonCore E).card + (E.biUnion id).card ≤
      (commonCore (D ∪ E)).card + ((D ∪ E).biUnion id).card := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | @insert A D _ ih =>
      intro hd
      have d : D ⊆ F := fun _ h => hd (Finset.mem_insert_of_mem h)
      obtain ⟨ha, hn⟩ := hc A (hd (Finset.mem_insert_self _ _))
      rw [Finset.insert_union]
      exact (ih d).trans (core_step G r hfree (D ∪ E)
        (he.mono Finset.subset_union_right)
        (fun B hb => hc B (Finset.union_subset d hs hb)) A ha hn)
  have hu := mono F (by exact fun _ h => h)
  rw [Finset.union_eq_left.mpr hs, ht] at hu
  exact le_antisymm hu (maximum_clique_core_union G r hfree E he
    (fun A ha => hc A (hs ha)))

theorem tight_clique_majority (G : SimpleGraph V) (r : ℕ)
    (hfree : G.CliqueFree (r + 1)) (F : Finset (Finset V))
    (hc : ∀ A ∈ F, G.IsClique (A : Set V) ∧ A.card = r)
    (ht : (commonCore F).card + (F.biUnion id).card = 2 * r)
    (A B C : Finset V) (ha : A ∈ F) (hb : B ∈ F) (hc' : C ∈ F) :
    let M := (A ∩ B) ∪ (C ∩ (A ∪ B))
    G.IsClique (M : Set V) ∧ M.card = r ∧ M ⊆ F.biUnion id := by
  obtain ⟨a, na⟩ := hc A ha
  obtain ⟨b, nb⟩ := hc B hb
  obtain ⟨c, nc⟩ := hc C hc'
  have cross : ∀ x ∈ A ∩ B, ∀ y ∈ A ∪ B, x ≠ y → G.Adj x y := by
    intro x hx y hy hne
    exact (Finset.mem_union.mp hy).elim (fun h => a (Finset.mem_inter.mp hx).1 h hne)
      (fun h => b (Finset.mem_inter.mp hx).2 h hne)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx
    · exact cross x hx y ((Finset.mem_union.mp hy).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
        (fun h => (Finset.mem_inter.mp h).2)) hne
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (cross y hy x (Finset.mem_inter.mp hx).2 hne.symm).symm
    exact c (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne
  · have h := tight_clique_subfamily G r hfree F hc ht {C, A, B}
      (Finset.insert_nonempty _ _) (by
        intro X hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hc'
        · exact ha
        · exact hb)
    have e : commonCore {C, A, B} = (A ∩ B) ∩ (C ∩ (A ∪ B)) := by
      ext x
      simp [mem_core]
      tauto
    rw [e, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion] at h
    simp only [id_eq] at h
    have h₁ := Finset.card_union_add_card_inter A B
    have h₂ := Finset.card_union_add_card_inter C (A ∪ B)
    have h₃ := Finset.card_union_add_card_inter (A ∩ B) (C ∩ (A ∪ B))
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨A, ha, (Finset.mem_inter.mp hx).1⟩
    exact Finset.mem_biUnion.mpr ⟨C, hc', (Finset.mem_inter.mp hx).1⟩

theorem tight_clique_pairwise_gluing {W : Type*} (G : SimpleGraph V) (r : ℕ)
    (hfree : G.CliqueFree (r + 1)) (F : Finset (Finset V))
    (hc : ∀ A ∈ F, G.IsClique (A : Set V) ∧ A.card = r)
    (ht : (commonCore F).card + (F.biUnion id).card = 2 * r)
    (full : ∀ A : Finset V, G.IsClique (A : Set V) → A.card = r → A ⊆ F.biUnion id → A ∈ F)
    (ok : W → V → Prop) (R : Finset W)
    (hp : ∀ D ⊆ R, D.card ≤ 2 → ∃ A ∈ F, ∀ w ∈ D, ∀ v ∈ A, ok w v) :
    ∃ A ∈ F, ∀ w ∈ R, ∀ v ∈ A, ok w v := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : R.card ≤ 2
    · exact hp R (by exact fun _ hx => hx) h
    obtain ⟨a, b, c, ha, hb, hc', ab, ac, bc⟩ :=
      Finset.two_lt_card_iff.mp (lt_of_not_ge h)
    have drop (x : W) (hx : x ∈ R) :
        ∃ A ∈ F, ∀ w ∈ R, w ≠ x → ∀ v ∈ A, ok w v := by
      obtain ⟨A, hA, p⟩ := ih (R.erase x) (Finset.erase_ssubset hx)
        (fun D hd => hp D (hd.trans (Finset.erase_subset _ _)))
      exact ⟨A, hA, fun w hw hn => p w (Finset.mem_erase.mpr ⟨hn, hw⟩)⟩
    obtain ⟨A, hA, p⟩ := drop a ha
    obtain ⟨B, hB, q⟩ := drop b hb
    obtain ⟨C, hC, s⟩ := drop c hc'
    obtain ⟨m, n, u⟩ := tight_clique_majority G r hfree F hc ht A B C hA hB hC
    refine ⟨_, full _ m n u, ?_⟩
    intro w hw v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨va, vb⟩ := Finset.mem_inter.mp hv
      by_cases e : w = a
      · exact q w hw (fun f => ab (e.symm.trans f)) v vb
      exact p w hw e v va
    obtain ⟨vc, hab⟩ := Finset.mem_inter.mp hv
    by_cases e : w = c
    · subst w
      exact (Finset.mem_union.mp hab).elim (p c hw ac.symm v) (q c hw bc.symm v)
    exact s w hw e v vc

end CPECCBridge
