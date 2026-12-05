/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction.support_iso_of_certified; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits.reaches_of_steps
   digest: Stable edge sets with no fixed edge can be classified by successive orbit extensions. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusNormalization

namespace AndresRezan.Census

open SimpleGraph

abbrev Labels (n : ℕ) := List (Fin n × Fin n)
abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

def edgesOf {n : ℕ} (l : Labels n) : Edges n :=
  (l.map fun (a, b) ↦ s(a, b)).toFinset

def relabel {n : ℕ} (f : Fin n → Fin n) (l : Labels n) : Labels n :=
  l.map fun (a, b) ↦ (f a, f b)

theorem edgesOf_relabel {n : ℕ} (f : Fin n → Fin n) (l : Labels n) :
    edgesOf (relabel f l) = (edgesOf l).image (Sym2.map f) := by
  ext e
  simp only [edgesOf, relabel, List.map_map, List.mem_toFinset, List.mem_map,
    Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨s(q.1, q.2), ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q, hq, rfl⟩

def orbit {n : ℕ} (f : Fin n → Fin n) (e : Sym2 (Fin n)) : Edges n := {e, e.map f}

def extend {n : ℕ} (f : Fin n → Fin n) (l : Labels n) (e : Fin n × Fin n) : Labels n :=
  e :: (f e.1, f e.2) :: l

theorem edgesOf_extend {n : ℕ} (f : Fin n → Fin n) (l : Labels n) (a b : Fin n) :
    edgesOf (extend f l (a, b)) = orbit f s(a, b) ∪ edgesOf l := by
  simp [edgesOf, extend, orbit]

private def orderedKey {n : ℕ} (a b : Fin n) : ℕ :=
  (min a.val b.val) * n + max a.val b.val

def bank (n k : ℕ) : Labels n :=
  ((List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ (a, b)).filter
    fun (a, b) ↦ decide (a < b ∧ orderedKey a b < orderedKey (act n k a) (act n k b))

private theorem orderedKey_swap {n : ℕ} (a b : Fin n) :
    orderedKey a b = orderedKey b a := by simp [orderedKey, min_comm, max_comm]

private theorem orderedKey_eq {n : ℕ} {a b c d : Fin n} (h : orderedKey a b = orderedKey c d) :
    s(a, b) = s(c, d) := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hmin : min a.val b.val = min c.val d.val := by
    have e := congrArg (· / n) h
    dsimp [orderedKey] at e
    rw [Nat.mul_comm (min a.val b.val), Nat.mul_comm (min c.val d.val),
      Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt (max_lt a.isLt b.isLt),
      Nat.div_eq_of_lt (max_lt c.isLt d.isLt), Nat.add_zero, Nat.add_zero] at e
    exact e
  have hmax : max a.val b.val = max c.val d.val := by
    simp only [orderedKey, hmin, Nat.add_left_cancel_iff] at h
    exact h
  apply Sym2.eq_iff.mpr
  by_cases hab : a.val ≤ b.val <;> by_cases hcd : c.val ≤ d.val
  · exact Or.inl ⟨Fin.ext (by simpa [min_eq_left hab, min_eq_left hcd] using hmin),
      Fin.ext (by simpa [max_eq_right hab, max_eq_right hcd] using hmax)⟩
  · exact Or.inr ⟨Fin.ext (by simpa [min_eq_left hab, min_eq_right (Nat.le_of_not_ge hcd)] using hmin),
      Fin.ext (by simpa [max_eq_right hab, max_eq_left (Nat.le_of_not_ge hcd)] using hmax)⟩
  · exact Or.inr ⟨Fin.ext (by simpa [max_eq_left (Nat.le_of_not_ge hab), max_eq_right hcd] using hmax),
      Fin.ext (by simpa [min_eq_right (Nat.le_of_not_ge hab), min_eq_left hcd] using hmin)⟩
  · exact Or.inl ⟨Fin.ext (by
        simpa [max_eq_left (Nat.le_of_not_ge hab), max_eq_left (Nat.le_of_not_ge hcd)] using hmax),
      Fin.ext (by
        simpa [min_eq_right (Nat.le_of_not_ge hab), min_eq_right (Nat.le_of_not_ge hcd)] using hmin)⟩

private theorem edge_twice {n : ℕ} {f : Fin n → Fin n} (hf : Function.Involutive f)
    (e : Sym2 (Fin n)) : (e.map f).map f = e := by
  induction e using Sym2.ind with
  | _ a b => rw [Sym2.map_mk, Sym2.map_mk, hf a, hf b]

private theorem orbit_mate {n : ℕ} {f : Fin n → Fin n} (hf : Function.Involutive f)
    (e : Sym2 (Fin n)) : orbit f (e.map f) = orbit f e := by
  simp only [orbit, edge_twice hf, Finset.pair_comm]

/-- Every nondiagonal moved edge has its two-element orbit represented by the bank. -/
theorem bank_covers {n k : ℕ} (hk : 2 * k ≤ n) (e : Sym2 (Fin n))
    (hd : ¬ e.IsDiag) (hm : e.map (act n k) ≠ e) :
    ∃ q ∈ bank n k, orbit (act n k) s(q.1, q.2) = orbit (act n k) e := by
  induction e using Sym2.ind with
  | _ a b =>
    let f := act n k
    have hi : Function.Involutive f := act_involutive hk
    have hne : a ≠ b := by simpa using hd
    have hkey : orderedKey a b ≠ orderedKey (f a) (f b) := fun h ↦
      hm ((orderedKey_eq h).symm)
    have ordered (v w : Fin n) (hne : v ≠ w)
        (h : orderedKey v w < orderedKey (f v) (f w)) :
        ∃ q ∈ bank n k, s(q.1, q.2) = s(v, w) := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨(v, w), by simp [bank, hl, h, f], rfl⟩
      · have h' : orderedKey w v < orderedKey (act n k w) (act n k v) := by
          rw [orderedKey_swap w v, orderedKey_swap (act n k w) (act n k v)]
          exact h
        exact ⟨(w, v), by simp [bank, hl, h'], Sym2.eq_swap⟩
    rcases lt_or_gt_of_ne hkey with hl | hl
    · obtain ⟨q, hq, h⟩ := ordered a b hne hl
      exact ⟨q, hq, h ▸ rfl⟩
    · obtain ⟨q, hq, h⟩ := ordered (f a) (f b) (hi.injective.ne hne)
        (by rwa [hi a, hi b])
      exact ⟨q, hq, (congrArg (orbit f) h).trans (orbit_mate hi s(a, b))⟩

def Commutes {n : ℕ} (f p : Fin n → Fin n) : Prop := ∀ v, p (f v) = f (p v)

theorem edge_comm {n : ℕ} {f p : Fin n → Fin n} (h : Commutes f p) (e : Sym2 (Fin n)) :
    (e.map f).map p = (e.map p).map f := by
  induction e using Sym2.ind with
  | _ a b => rw [Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, h a, h b]

def Reaches {n : ℕ} (f : Fin n → Fin n) (s : Edges n) (states : List (Labels n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), Commutes f p ∧
    ∃ l ∈ states, s.image (Sym2.map p) = edgesOf l

def StepCovers (n k : ℕ) (prev next : List (Labels n)) : Prop :=
  ∀ l ∈ prev, ∀ q ∈ bank n k, s(q.1, q.2) ∉ edgesOf l →
    Reaches (act n k) (edgesOf (extend (act n k) l q)) next

private theorem reaches_extend {n k : ℕ} (hk : 2 * k ≤ n)
    {prev next : List (Labels n)} (cover : StepCovers n k prev next)
    {s : Edges n} (hs : Reaches (act n k) s prev) {e : Sym2 (Fin n)}
    (hd : ¬ e.IsDiag) (hm : e.map (act n k) ≠ e)
    (hne : ∀ x ∈ orbit (act n k) e, x ∉ s) :
    Reaches (act n k) (orbit (act n k) e ∪ s) next := by
  obtain ⟨p, hp, l, hl, hpl⟩ := hs
  have hpinj := Sym2.map.injective p.injective
  have hecomm := edge_comm hp e
  have hdm : ¬ (e.map p).IsDiag := fun h ↦ hd ((Sym2.isDiag_map p.injective).mp h)
  have hmm : (e.map p).map (act n k) ≠ e.map p := fun h ↦ hm (hpinj (hecomm.trans h))
  obtain ⟨⟨a, b⟩, hq, hqeq⟩ := bank_covers hk (e.map p) hdm hmm
  have hImg : (orbit (act n k) e).image (Sym2.map p) = orbit (act n k) (e.map p) := by
    simp [orbit, hecomm]
  have hn : s(a, b) ∉ edgesOf l := by
    rw [← hpl]
    intro h
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
    apply hne x _ hx
    have hmem : s(a, b) ∈ ((orbit (act n k) e).image (Sym2.map p)) := by
      rw [hImg, ← hqeq]
      simp [orbit]
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hmem
    exact (hpinj (hxe.trans hye.symm)).symm ▸ hy
  obtain ⟨r, hr, dest, hdest, hrd⟩ := cover l hl (a, b) hq hn
  refine ⟨p.trans r, fun v ↦ by
    change r (p (act n k v)) = act n k (r (p v))
    rw [hp, hr], dest, hdest, ?_⟩
  have he : Sym2.map (⇑(p.trans r)) = (Sym2.map r) ∘ (Sym2.map p) :=
    @Sym2.map_comp (Fin n) (Fin n) (Fin n) r p
  rw [he, ← Finset.image_image, Finset.image_union, hImg, hpl, ← hqeq,
    ← edgesOf_extend]
  exact hrd

/-- A finite edge set closed under the fixed-point-free action can be reduced one orbit at a time. -/
theorem reaches_of_steps {n k : ℕ} (hk : 2 * k ≤ n) (states : ℕ → List (Labels n))
    (base : [] ∈ states 0)
    (step : ∀ j < 3, StepCovers n k (states j) (states (j + 1)))
    {m : ℕ} (hm : m ≤ 3) (s : Edges n) (hc : s.card = 2 * m)
    (hdiag : ∀ e ∈ s, ¬ e.IsDiag)
    (hclosed : ∀ e ∈ s, e.map (act n k) ∈ s)
    (hmove : ∀ e ∈ s, e.map (act n k) ≠ e) :
    Reaches (act n k) s (states m) := by
  induction m generalizing s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
    subst s
    exact ⟨Equiv.refl _, fun _ ↦ rfl, [], base, rfl⟩
  | succ m ih =>
    obtain ⟨e, he⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    let o := orbit (act n k) e
    have ho : o ⊆ s := by
      intro x hx
      simp only [o, orbit, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact he
      · exact hclosed e he
    have hoc : o.card = 2 := by
      simp [o, orbit, (hmove e he).symm]
    let t := s \ o
    have htc : t.card = 2 * m := by
      rw [Finset.card_sdiff_of_subset ho, hoc, hc]
      omega
    have hts : t ⊆ s := Finset.sdiff_subset
    have htclosed : ∀ x ∈ t, x.map (act n k) ∈ t := by
      intro x hx
      obtain ⟨hxs, hxo⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hclosed x hxs, fun h ↦ hxo ?_⟩
      have hxx := edge_twice (act_involutive hk) x
      simp only [o, orbit, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h
      · exact Or.inr (hxx.symm.trans (congrArg (Sym2.map (act n k)) h))
      · exact Or.inl (hxx.symm.trans
          ((congrArg (Sym2.map (act n k)) h).trans (edge_twice (act_involutive hk) e)))
    have ht := ih (by omega) t htc (fun x hx ↦ hdiag x (hts hx)) htclosed
      (fun x hx ↦ hmove x (hts hx))
    have hr := reaches_extend hk (step m (by omega)) ht (hdiag e he) (hmove e he)
      (fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx)
    rw [show o ∪ t = s from Finset.union_sdiff_of_subset ho] at hr
    exact hr

end AndresRezan.Census
