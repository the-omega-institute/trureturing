/- GID: D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Max]
   utility: none
   digest: Cover two-label edges on k vertices at common endpoints with floor(3k/2) marks. -/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

/-! The matching, saturation and repair argument is due to the earlier author of #47628. -/

namespace KaroEdgeCirclingBound

private abbrev Edge (k : ℕ) := Fin k × Fin k
private abbrev Mark (k : ℕ) := Edge k × Fin 3
private abbrev Slot (k : ℕ) := Fin k × Fin 3

variable {k : ℕ}

/-- Incidence with either endpoint of an edge. -/
def karoIncident (v : Fin k) (e : Fin k × Fin k) : Prop :=
  v = e.1 ∨ v = e.2

/-- Marks are legal, and each edge sees both its labels together at one endpoint. -/
def karoValid (E : Finset (Fin k × Fin k)) (missing : Fin k × Fin k → Fin 3)
    (C : Finset ((Fin k × Fin k) × Fin 3)) : Prop :=
  (∀ z ∈ C, z.1 ∈ E ∧ z.2 ≠ missing z.1) ∧
  (∀ e ∈ E, ∃ v : Fin k, karoIncident v e ∧
    ∀ c : Fin 3, c ≠ missing e →
      ∃ f ∈ E, karoIncident v f ∧ (f, c) ∈ C)

private def Seen (E : Finset (Edge k)) (C : Finset (Mark k)) (v : Fin k) (c : Fin 3) : Prop :=
  ∃ f ∈ E, karoIncident v f ∧ (f, c) ∈ C

private theorem seen_mono {E : Finset (Edge k)} {C D : Finset (Mark k)}
    (hCD : C ⊆ D) {v : Fin k} {c : Fin 3} (h : Seen E C v c) : Seen E D v c := by
  obtain ⟨f, hf, hv, hmark⟩ := h
  exact ⟨f, hf, hv, hCD hmark⟩

private def legalMarks (E : Finset (Edge k)) (missing : Edge k → Fin 3) : Finset (Mark k) :=
  (E.product Finset.univ).filter fun z => z.2 ≠ missing z.1

@[simp] private theorem mem_legalMarks {E : Finset (Edge k)} {missing : Edge k → Fin 3}
    {z : Mark k} : z ∈ legalMarks E missing ↔ z.1 ∈ E ∧ z.2 ≠ missing z.1 := by
  simp [legalMarks]

private def IsMatching (M : Finset (Edge k)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin k, karoIncident v e → karoIncident v f → e = f

/-- Two marks that fill the same vertex-label slot must be the same mark. -/
private def Separate (C : Finset (Mark k)) : Prop :=
  ∀ z ∈ C, ∀ w ∈ C, ∀ v : Fin k, z.2 = w.2 →
    karoIncident v z.1 → karoIncident v w.1 → z = w

private theorem maximal_matching (F : Finset (Edge k)) :
    ∃ M ⊆ F, IsMatching M ∧
      ∀ e ∈ F, ∃ f ∈ M, ∃ v : Fin k, karoIncident v e ∧ karoIncident v f := by
  classical
  let candidates := F.powerset.filter IsMatching
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates, IsMatching]⟩
  obtain ⟨M, hM, hmax⟩ := candidates.exists_max_image Finset.card hne
  have hM' : M ⊆ F ∧ IsMatching M := by simpa [candidates] using hM
  refine ⟨M, hM'.1, hM'.2, ?_⟩
  intro e he
  by_contra h
  have heM : e ∉ M := fun heM => h ⟨e, heM, e.1, Or.inl rfl, Or.inl rfl⟩
  have hmatch : IsMatching (insert e M) := by
    intro f hf g hg v hvf hvg
    rcases Finset.mem_insert.mp hf with hfe | hf
    · rcases Finset.mem_insert.mp hg with hge | hg
      · exact hfe.trans hge.symm
      · exact (h ⟨g, hg, v, hfe ▸ hvf, hvg⟩).elim
    · rcases Finset.mem_insert.mp hg with hge | hg
      · exact (h ⟨f, hf, v, hge ▸ hvg, hvf⟩).elim
      · exact hM'.2 f hf g hg v hvf hvg
  have hle := hmax (insert e M) (by
    simp [candidates, Finset.insert_subset he hM'.1, hmatch])
  rw [Finset.card_insert_of_notMem heM] at hle
  omega

/-- Mark both labels on the matching of edges whose missing label is `2`. -/
private theorem initial_marks (E : Finset (Edge k)) (missing : Edge k → Fin 3) :
    ∃ C ⊆ legalMarks E missing, Separate C ∧
      ∀ e ∈ E, missing e = 2 → ∃ v : Fin k, karoIncident v e ∧
        ∀ c : Fin 3, c ≠ missing e → Seen E C v c := by
  obtain ⟨M, hM, hmatch, hcover⟩ := maximal_matching (E.filter fun e => missing e = 2)
  have hedge (e) (he : e ∈ M) : e ∈ E ∧ missing e = 2 := Finset.mem_filter.mp (hM he)
  let C := M.product (Finset.univ.erase (2 : Fin 3))
  have hmem (e : Edge k) (c : Fin 3) : (e, c) ∈ C ↔ e ∈ M ∧ c ≠ 2 := by
    simp [C]
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro ⟨e, c⟩ hz
    obtain ⟨he, hc⟩ := (hmem e c).mp hz
    exact mem_legalMarks.mpr ⟨(hedge e he).1, (hedge e he).2.symm ▸ hc⟩
  · rintro ⟨e, c⟩ hz ⟨f, d⟩ hw v hcd hv hv'
    exact Prod.ext (hmatch e ((hmem e c).mp hz).1 f ((hmem f d).mp hw).1 v hv hv') hcd
  · intro e he hmissing
    obtain ⟨f, hf, v, hv, hvf⟩ := hcover e (Finset.mem_filter.mpr ⟨he, hmissing⟩)
    refine ⟨v, hv, fun c hc => ⟨f, (hedge f hf).1, hvf, (hmem f c).mpr ⟨hf, ?_⟩⟩⟩
    simpa only [hmissing] using hc

/-- At maximality, every legal edge-label pair has that label seen at some endpoint. -/
private theorem saturated_marks {E : Finset (Edge k)} {missing : Edge k → Fin 3}
    {C₀ : Finset (Mark k)} (hlegal₀ : C₀ ⊆ legalMarks E missing) (hsep₀ : Separate C₀) :
    ∃ C ⊆ legalMarks E missing, C₀ ⊆ C ∧ Separate C ∧
      ∀ e ∈ E, ∀ c : Fin 3, c ≠ missing e → ∃ v : Fin k, karoIncident v e ∧ Seen E C v c := by
  classical
  let candidates := (legalMarks E missing).powerset.filter fun C => C₀ ⊆ C ∧ Separate C
  have hne : candidates.Nonempty := ⟨C₀, by simp [candidates, hlegal₀, hsep₀]⟩
  obtain ⟨C, hC, hmax⟩ := candidates.exists_max_image Finset.card hne
  have hC' : C ⊆ legalMarks E missing ∧ C₀ ⊆ C ∧ Separate C := by
    simpa [candidates] using hC
  obtain ⟨hlegal, hsub, hsep⟩ := hC'
  refine ⟨C, hlegal, hsub, hsep, ?_⟩
  intro e he c hc
  by_contra h
  have hfresh (w : Mark k) (hw : w ∈ C) (v : Fin k) (hcolor : c = w.2)
      (hve : karoIncident v e) (hvw : karoIncident v w.1) : False := by
    have hwE := (mem_legalMarks.mp (hlegal hw)).1
    exact h ⟨v, hve, w.1, hwE, hvw, by simpa only [hcolor, Prod.mk.eta] using hw⟩
  have heC : (e, c) ∉ C := fun hmem => h ⟨e.1, Or.inl rfl, e, he, Or.inl rfl, hmem⟩
  have hsep' : Separate (insert (e, c) C) := by
    intro z hz w hw v hcolor hvz hvw
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · rfl
      · exact (hfresh w hw v hcolor hvz hvw).elim
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (hfresh z hz v hcolor.symm hvw hvz).elim
      · exact hsep z hz w hw v hcolor hvz hvw
  have hlegal' : insert (e, c) C ⊆ legalMarks E missing :=
    Finset.insert_subset (mem_legalMarks.mpr ⟨he, hc⟩) hlegal
  have hsub' : C₀ ⊆ insert (e, c) C := fun _ hx => Finset.mem_insert_of_mem (hsub hx)
  have hle := hmax (insert (e, c) C) (by simp [candidates, hlegal', hsub', hsep'])
  rw [Finset.card_insert_of_notMem heC] at hle
  omega

private def endpoint (e : Edge k) (b : Bool) : Fin k :=
  if b then e.2 else e.1

private theorem endpoint_incident (e : Edge k) (b : Bool) : karoIncident (endpoint e b) e := by
  cases b with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

private def markSlot (x : Mark k × Bool) : Slot k :=
  (endpoint x.1.1 x.2, x.1.2)

/-- Count the two distinct slots owned by each mark against the supply of unseen slots. -/
private theorem card_with_unseen {E : Finset (Edge k)} {C : Finset (Mark k)}
    (hord : ∀ e ∈ E, e.1 < e.2) (hE : ∀ z ∈ C, z.1 ∈ E) (hsep : Separate C)
    (U : Finset (Slot k)) (hunseen : ∀ s ∈ U, ¬ Seen E C s.1 s.2) :
    2 * C.card + U.card ≤ 3 * k := by
  classical
  let P := C.product (Finset.univ : Finset Bool)
  have hinj : Set.InjOn markSlot (↑P : Set (Mark k × Bool)) := by
    intro x hx y hy hxy
    have hxC := (Finset.mem_product.mp (Finset.mem_coe.mp hx)).1
    have hyC := (Finset.mem_product.mp (Finset.mem_coe.mp hy)).1
    have hv : endpoint x.1.1 x.2 = endpoint y.1.1 y.2 := congrArg Prod.fst hxy
    have hc : x.1.2 = y.1.2 := congrArg (fun s : Slot k => s.2) hxy
    have hmark : x.1 = y.1 := hsep x.1 hxC y.1 hyC _ hc
      (endpoint_incident x.1.1 x.2) (hv.symm ▸ endpoint_incident y.1.1 y.2)
    have hd := ne_of_lt (hord y.1.1 (hE y.1 hyC))
    rw [hmark] at hv
    refine Prod.ext hmark ?_
    cases hxB : x.2 <;> cases hyB : y.2
    · rfl
    · exact False.elim (hd (by simpa [endpoint, hxB, hyB] using hv))
    · exact False.elim (hd (by simpa [endpoint, hxB, hyB] using hv.symm))
    · rfl
  have hcard : (P.image markSlot).card = 2 * C.card := by
    rw [Finset.card_image_of_injOn hinj]
    simp [P, Finset.card_product, Nat.mul_comm]
  have hdisj : Disjoint (P.image markSlot) U := by
    apply Finset.disjoint_left.mpr
    intro s hs hu
    obtain ⟨⟨⟨e, c⟩, b⟩, hp, rfl⟩ := Finset.mem_image.mp hs
    have hc := (Finset.mem_product.mp hp).1
    exact hunseen _ hu ⟨e, hE (e, c) hc, endpoint_incident e b, hc⟩
  rw [← hcard, ← Finset.card_union_of_disjoint hdisj]
  simpa [Slot, Fintype.card_prod, Nat.mul_comm] using Finset.card_le_univ (P.image markSlot ∪ U)

/-- Pick one legal incident mark per slot. The image may use one mark for two slots. -/
private theorem fill_slots {E : Finset (Edge k)} {missing : Edge k → Fin 3}
    (C : Finset (Mark k)) (S : Finset (Slot k)) (hlegal : C ⊆ legalMarks E missing)
    (husable : ∀ s ∈ S, ∃ e ∈ E, karoIncident s.1 e ∧ s.2 ≠ missing e) :
    ∃ D ⊆ legalMarks E missing, C ⊆ D ∧ D.card ≤ C.card + S.card ∧
      ∀ s ∈ S, Seen E D s.1 s.2 := by
  classical
  have hw (s : S) : ∃ e ∈ E, karoIncident s.val.1 e ∧ s.val.2 ≠ missing e :=
    husable s.val s.property
  let mark (s : S) : Mark k := ((hw s).choose, s.val.2)
  let A := S.attach.image mark
  refine ⟨C ∪ A, ?_, Finset.subset_union_left, ?_, ?_⟩
  · apply Finset.union_subset hlegal
    intro z hz
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
    exact mem_legalMarks.mpr ⟨(hw s).choose_spec.1, (hw s).choose_spec.2.2⟩
  · have ha : A.card ≤ S.card := by
      simpa [A] using (Finset.card_image_le (s := S.attach) (f := mark))
    exact (Finset.card_union_le C A).trans (Nat.add_le_add_left ha _)
  · intro s hs
    let t : S := ⟨s, hs⟩
    exact ⟨(hw t).choose, (hw t).choose_spec.1, (hw t).choose_spec.2.1,
      Finset.mem_union_right C (Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩)⟩

private theorem other_colour {m : Fin 3} (hm : m ≠ 2) :
    ∃ c : Fin 3, c ≠ 2 ∧ c ≠ m ∧ ∀ d : Fin 3, d ≠ m → d = 2 ∨ d = c := by
  have h : m = 0 ∨ m = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨1, by decide, by decide, fun d hd => by omega⟩
  · exact ⟨0, by decide, by decide, fun d hd => by omega⟩

/-- Karo's edge circling bound, with the doubled inequality giving the floor. -/
theorem result (k : ℕ) (E : Finset (Fin k × Fin k))
    (hord : ∀ e ∈ E, e.1 < e.2) (missing : Fin k × Fin k → Fin 3) :
    ∃ C : Finset ((Fin k × Fin k) × Fin 3), karoValid E missing C ∧ 2 * C.card ≤ 3 * k := by
  classical
  obtain ⟨C₀, hlegal₀, hsep₀, hcover₀⟩ := initial_marks E missing
  obtain ⟨C, hlegal, hsub, hsep, hsat⟩ := saturated_marks hlegal₀ hsep₀
  let U := (Finset.univ : Finset (Slot k)).filter fun s =>
    (∃ e ∈ E, karoIncident s.1 e ∧ s.2 ≠ missing e) ∧ ¬ Seen E C s.1 s.2
  have hcount := card_with_unseen hord (fun z hz => (mem_legalMarks.mp (hlegal hz)).1) hsep U
    (fun _ hs => (Finset.mem_filter.mp hs).2.2)
  -- A repair class works if each remaining edge has at most one label outside the class.
  have finish (p : Fin 3 → Prop) [DecidablePred p]
      (hcost : 2 * C.card + 2 * (U.filter fun s => p s.2).card ≤ 3 * k)
      (hclass : ∀ e ∈ E, missing e ≠ 2 →
        ∃ c : Fin 3, c ≠ missing e ∧ ∀ d : Fin 3, d ≠ missing e → d = c ∨ p d) :
      ∃ D : Finset (Mark k), karoValid E missing D ∧ 2 * D.card ≤ 3 * k := by
    let S := U.filter fun s => p s.2
    obtain ⟨D, hlegalD, hCD, hcard, hfilled⟩ := fill_slots C S hlegal
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    refine ⟨D, ⟨fun z hz => mem_legalMarks.mp (hlegalD hz), ?_⟩, ?_⟩
    · intro e he
      by_cases hm : missing e = 2
      · obtain ⟨v, hv, hseen⟩ := hcover₀ e he hm
        exact ⟨v, hv, fun c hc => seen_mono (fun _ h => hCD (hsub h)) (hseen c hc)⟩
      · obtain ⟨c, hc, hlabels⟩ := hclass e he hm
        obtain ⟨v, hv, hseen⟩ := hsat e he c hc
        refine ⟨v, hv, fun d hd => ?_⟩
        rcases hlabels d hd with rfl | hp
        · exact seen_mono hCD hseen
        · by_cases haveSlot : Seen E C v d
          · exact seen_mono hCD haveSlot
          · have hU : (v, d) ∈ U := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨e, he, hv, hd⟩, haveSlot⟩
            exact hfilled (v, d) (Finset.mem_filter.mpr ⟨hU, hp⟩)
    · change 2 * C.card + 2 * S.card ≤ 3 * k at hcost
      omega
  let A := U.filter fun s => s.2 = 2
  let B := U.filter fun s => s.2 ≠ 2
  have hsplit : A.card + B.card = U.card := Finset.card_filter_add_card_filter_not _
  by_cases hab : A.card ≤ B.card
  · refine finish (· = 2) (show 2 * C.card + 2 * A.card ≤ 3 * k by omega) ?_
    intro e _ he
    obtain ⟨c, _, hc, hd⟩ := other_colour he
    exact ⟨c, hc, fun d h => (hd d h).symm⟩
  · refine finish (· ≠ 2) (show 2 * C.card + 2 * B.card ≤ 3 * k by omega) ?_
    intro e _ he
    exact ⟨2, Ne.symm he, fun d _ => em (d = 2)⟩

end KaroEdgeCirclingBound
