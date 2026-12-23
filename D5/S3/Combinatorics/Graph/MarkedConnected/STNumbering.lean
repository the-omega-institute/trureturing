/- GID: D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MarkedConnected/STNumbering
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: A finite graph that stays preconnected after any vertex deletion admits an st-order along any chosen edge. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Admission basis: escape witness. Ear insertion extends the order strictly while preserving both
adjacent-neighbor conditions. The cardinality induction in `exists_stOrder` uses this extension.
-/

namespace MarkedConnected

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- An st-order on the vertices in A, represented by distinct natural ranks. -/
structure STOrderOn (G : SimpleGraph V) (s t : V) (A : Set V) (r : V → ℕ) : Prop where
  inj : Set.InjOn r A
  source : s ∈ A
  sink : t ∈ A
  edge : G.Adj s t
  earlier : ∀ x ∈ A, x ≠ s → ∃ y ∈ A, r y < r x ∧ G.Adj y x
  later : ∀ x ∈ A, x ≠ t → ∃ y ∈ A, r x < r y ∧ G.Adj x y

private theorem reach_closed {W : Type*} {H : SimpleGraph W} {P : W → Prop}
    {u v : W} (h : H.Reachable u v) (hu : P u)
    (step : ∀ {x y}, P x → H.Adj x y → P y) : P v := by
  rw [H.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ adj ih => exact step ih adj

/-- The component of x outside A has a neighbour in A other than z. -/
private theorem component_attachment (A : Set V) {x z v : V} (hx : x ∈ Aᶜ)
    (hz : z ∈ A) (hv : v ∈ A) (hvz : v ≠ z)
    (hdel : (G.induce ({z}ᶜ : Set V)).Preconnected) :
    ∃ (u : ↥(Aᶜ : Set V)) (a : V), a ∈ A ∧ a ≠ z ∧ G.Adj u.val a ∧
      (G.induce Aᶜ).Reachable ⟨x, hx⟩ u := by
  classical
  by_contra! hnone
  let P (w : ↥({z}ᶜ : Set V)) : Prop :=
    ∃ hw : w.val ∈ Aᶜ, (G.induce Aᶜ).Reachable ⟨x, hx⟩ ⟨w.val, hw⟩
  have hxz : x ∈ ({z}ᶜ : Set V) := by
    intro he
    exact hx ((Set.mem_singleton_iff.mp he).symm ▸ hz)
  have hp : P (⟨v, hvz⟩ : ↥({z}ᶜ : Set V)) :=
    reach_closed (hdel ⟨x, hxz⟩ ⟨v, hvz⟩) ⟨hx, .rfl⟩ (by
      intro y w hy adj
      obtain ⟨hyA, hyR⟩ := hy
      by_cases hw : w.val ∈ A
      · exact False.elim (hnone ⟨y.val, hyA⟩ w.val hw w.property adj hyR)
      · exact ⟨hw, hyR.trans (SimpleGraph.Adj.reachable adj)⟩)
  exact hp.choose hv

/-- A simple path outside A has attachments at two different vertices of A. -/
private theorem component_ear (A : Set V) {s t x : V}
    (hs : s ∈ A) (ht : t ∈ A) (hst : s ≠ t) (hx : x ∈ Aᶜ)
    (hdel : ∀ z : V, (G.induce ({z}ᶜ : Set V)).Preconnected) :
    ∃ (a b : V) (u v : ↥(Aᶜ : Set V)) (p : (G.induce Aᶜ).Walk u v),
      a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ G.Adj a u.val ∧ G.Adj v.val b ∧ p.IsPath := by
  obtain ⟨u, a, ha, has, hau, hxu⟩ := component_attachment A hx hs ht hst.symm (hdel s)
  obtain ⟨v, b, hb, hba, hbv, hxv⟩ := component_attachment A hx ha hs has.symm (hdel a)
  obtain ⟨p, hp⟩ := (hxu.symm.trans hxv).exists_isPath
  exact ⟨a, b, u, v, p, ha, hb, hba.symm, hau.symm, hbv, hp⟩

private theorem extend_order_of_ear {s t a b : V} {A : Set V} {r : V → ℕ}
    (ord : STOrderOn G s t A r)
    (ha : a ∈ A) (hb : b ∈ A) (hab : r a < r b)
    {u v : ↥(Aᶜ : Set V)} (p : (G.induce Aᶜ).Walk u v) (hp : p.IsPath)
    (hau : G.Adj a u.val) (hvb : G.Adj v.val b) :
    ∃ (B : Set V) (r' : V → ℕ), A ⊂ B ∧ STOrderOn G s t B r' := by
  classical
  let path (i : Fin (p.length + 1)) : V := (p.getVert i).val
  have path_inj : Function.Injective path := by
    intro i j hij
    have he : p.getVert i = p.getVert j := Subtype.ext hij
    rw [p.getVert_eq_support_getElem (by omega : (i : ℕ) ≤ p.length),
        p.getVert_eq_support_getElem (by omega : (j : ℕ) ≤ p.length)] at he
    exact Fin.ext (List.Nodup.getElem_inj_iff hp.support_nodup |>.mp he)
  let step := p.length + 2
  let B := A ∪ Set.range path
  let r' (x : V) : ℕ := if h : x ∈ Set.range path then
    r a * step + ((Classical.choose h : Fin (p.length + 1)) : ℕ) + 1 else r x * step
  have path_out (i) : path i ∉ A := (p.getVert i).property
  have old_rank (x) (hx : x ∈ A) : r' x = r x * step := by
    have hn : x ∉ Set.range path := by
      rintro ⟨i, rfl⟩
      exact path_out i hx
    exact dite_eq_right hn
  have path_rank (i) : r' (path i) = r a * step + (i : ℕ) + 1 := by
    have h : path i ∈ Set.range path := ⟨i, rfl⟩
    have hi : Classical.choose h = i := path_inj (Classical.choose_spec h)
    unfold r'
    rw [dite_eq_left h, hi]
  have step_pos : 0 < step := by dsimp [step]; omega
  have between (i : Fin (p.length + 1)) :
      r a * step < r' (path i) ∧ r' (path i) < (r a + 1) * step := by
    rw [path_rank, Nat.add_mul, Nat.one_mul]
    have hi := i.isLt
    dsimp [step]
    omega
  have old_lt {x y} (hx : x ∈ A) (hy : y ∈ A) (h : r x < r y) : r' x < r' y := by
    rw [old_rank x hx, old_rank y hy]
    exact Nat.mul_lt_mul_of_pos_right h step_pos
  have a_lt (i) : r' a < r' (path i) := by
    rw [old_rank a ha]
    exact (between i).1
  have lt_b (i) : r' (path i) < r' b := by
    rw [old_rank b hb]
    exact (between i).2.trans_le (Nat.mul_le_mul_right _ hab)
  have path_lt {i j : Fin (p.length + 1)} (h : (i : ℕ) < j) :
      r' (path i) < r' (path j) := by rw [path_rank, path_rank]; omega
  have sep {x} (hx : x ∈ A) (i) : r' x ≠ r' (path i) := by
    rw [old_rank x hx]
    rcases le_or_gt (r x) (r a) with h | h
    · exact (((Nat.mul_le_mul_right step h).trans_lt (between i).1)).ne
    · exact ((between i).2.trans_le (Nat.mul_le_mul_right step h)).ne'
  have hzero : path ⟨0, by omega⟩ = u.val := by simp [path, SimpleGraph.Walk.getVert_zero]
  have hlast : path ⟨p.length, by omega⟩ = v.val := by
    simp [path, SimpleGraph.Walk.getVert_length]
  refine ⟨B, r', ?_, ⟨?_, Or.inl ord.source, Or.inl ord.sink, ord.edge, ?_, ?_⟩⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ h => Or.inl h, ?_⟩
    intro eq
    have hB : path ⟨0, by omega⟩ ∈ B := Or.inr ⟨⟨0, by omega⟩, rfl⟩
    rw [← eq] at hB
    exact path_out ⟨0, by omega⟩ hB
  · intro x hx y hy hxy
    rcases hx with hx | ⟨i, rfl⟩
    · rcases hy with hy | ⟨j, rfl⟩
      · rw [old_rank x hx, old_rank y hy] at hxy
        exact ord.inj hx hy (Nat.eq_of_mul_eq_mul_right step_pos hxy)
      · exact (sep hx j hxy).elim
    · rcases hy with hy | ⟨j, rfl⟩
      · exact (sep hy i hxy.symm).elim
      · rw [path_rank, path_rank] at hxy
        exact congrArg path (Fin.ext (by omega))
  · intro x hx hxs
    rcases hx with hx | ⟨i, rfl⟩
    · obtain ⟨y, hy, hyx, hadj⟩ := ord.earlier x hx hxs
      exact ⟨y, Or.inl hy, old_lt hy hx hyx, hadj⟩
    · by_cases h : (i : ℕ) = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h
        refine ⟨a, Or.inl ha, a_lt i, ?_⟩
        simpa only [hi, hzero] using hau
      · let j : Fin (p.length + 1) := ⟨(i : ℕ) - 1, by omega⟩
        have hj : (j : ℕ) + 1 = i := by dsimp [j]; omega
        refine ⟨path j, Or.inr ⟨j, rfl⟩, path_lt (by omega : (j : ℕ) < i), ?_⟩
        have hadj := p.adj_getVert_succ (by omega : (j : ℕ) < p.length)
        rw [hj] at hadj
        exact hadj
  · intro x hx hxt
    rcases hx with hx | ⟨i, rfl⟩
    · obtain ⟨y, hy, hxy, hadj⟩ := ord.later x hx hxt
      exact ⟨y, Or.inl hy, old_lt hx hy hxy, hadj⟩
    · by_cases h : (i : ℕ) = p.length
      · have hi : i = ⟨p.length, by omega⟩ := Fin.ext h
        refine ⟨b, Or.inl hb, lt_b i, ?_⟩
        simpa only [hi, hlast] using hvb
      · let j : Fin (p.length + 1) := ⟨(i : ℕ) + 1, by omega⟩
        exact ⟨path j, Or.inr ⟨j, rfl⟩, path_lt (Nat.lt_succ_self _),
          p.adj_getVert_succ (by omega : (i : ℕ) < p.length)⟩

/-- Starting with st and inserting ears yields an st-order of all vertices. -/
theorem exists_stOrder [Finite V] {s t : V} (hst : G.Adj s t)
    (hdel : ∀ z : V, (G.induce ({z}ᶜ : Set V)).Preconnected) :
    ∃ r : V → ℕ, STOrderOn G s t Set.univ r := by
  classical
  let := Fintype.ofFinite V
  have start : STOrderOn G s t ({s, t} : Set V) (fun x => if x = s then 0 else 1) := by
    refine ⟨?_, by simp, by simp, hst, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx' : x = s ∨ x = t := by simpa using hx
      have hy' : y = s ∨ y = t := by simpa using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · rfl
      · simp [hst.ne.symm] at hxy
      · simp [hst.ne.symm] at hxy
      · rfl
    · intro x hx hxs
      have hxt : x = t := ((show x = s ∨ x = t from by simpa using hx)).resolve_left hxs
      subst x
      exact ⟨s, by simp, by simp [hst.ne.symm], hst⟩
    · intro x hx hxt
      have hxs : x = s := ((show x = s ∨ x = t from by simpa using hx)).resolve_right hxt
      subst x
      exact ⟨t, by simp, by simp [hst.ne.symm], hst⟩
  have complete (n : ℕ) : ∀ (A : Set V) (r : V → ℕ),
      (Aᶜ : Set V).toFinset.card = n → STOrderOn G s t A r →
      ∃ R : V → ℕ, STOrderOn G s t Set.univ R := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A r hn ord
      by_cases hA : A = Set.univ
      · exact ⟨r, hA ▸ ord⟩
      obtain ⟨x, hx⟩ : (Aᶜ : Set V).Nonempty := by simpa [Set.nonempty_compl] using hA
      obtain ⟨a, b, u, v, p, ha, hb, hab, hau, hvb, hp⟩ :=
        component_ear A ord.source ord.sink hst.ne hx hdel
      have hr : r a ≠ r b := fun eq => hab (ord.inj ha hb eq)
      obtain ⟨B, R, hAB, hR⟩ : ∃ B R, A ⊂ B ∧ STOrderOn G s t B R := by
        rcases lt_or_gt_of_ne hr with h | h
        · exact extend_order_of_ear ord ha hb h p hp hau hvb
        · exact extend_order_of_ear ord hb ha h p.reverse hp.reverse hvb.symm hau.symm
      apply ih _ _ B R rfl hR
      rw [← hn]
      apply Finset.card_lt_card
      apply Set.toFinset_ssubset_toFinset.mpr
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.compl_subset_compl.mpr hAB.le, ?_⟩
      intro eq
      exact hAB.ne (by simpa using congrArg (fun C : Set V => Cᶜ) eq.symm)
  exact complete _ _ _ rfl start

end MarkedConnected
