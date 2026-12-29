/- GID: D5/S3/Observer/Separation/TeachingSampleRounds
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/TeachingSampleRounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Teaching samples characterize bounded correction by complete rounds. -/

import D5.S3.Observer.Separation.BooleanBlockTeacher
import D5.S3.Observer.Separation.FixedBlockTeaching

/-! Finite-round correction toward a fixed nearest realization on a teaching sample. -/

namespace D5.S3.Observer.Separation.TeachingSampleRounds

open FixedBlockBoolean (Realized)
open FixedBlockTeaching (Teaches)
open BooleanBlockRowRadius (Tables rowDistance)
open BooleanBlockTeacher (ChangesToward Nearest flip pathCost progress shortest_correction
  rows rows_flip_same)

variable {I J : Type*} {X : I → Type*}

private abbrev Query (X : I → Type*) := ∀ i, X i

/-- Round boundaries start at zero. All queries lie in the sample, and each round visits
every sample point at least once. -/
def CompleteRounds (S : Finset (Query X)) (query : ℕ → Query X) (boundary : ℕ → ℕ) : Prop :=
  boundary 0 = 0 ∧ Monotone boundary ∧ (∀ n, query n ∈ S) ∧
    ∀ r x, x ∈ S → ∃ n, boundary r ≤ n ∧ n < boundary (r + 1) ∧ query n = x

/-- A run uses one fixed destination and performs any legal old-address flip on an error. -/
def LegalRun (t : Tables I X J) (query : ℕ → Query X) (state : ℕ → Tables I X J) : Prop := by
  classical
  exact ∀ n,
    if (state n).predict (query n) = t.predict (query n) then state (n + 1) = state n
    else ∃ m, ChangesToward (state n) t (query n) m ∧
      state (n + 1) = flip (state n) (query n) m

private def realized (s : Tables I X J) : Realized X (J → Bool) :=
  ⟨s.predict, s.hidden, s.output, rfl⟩

variable [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]

private theorem self_distance (s : Tables I X J) : rowDistance s s = 0 := by
  simp [rowDistance]

private theorem one_edit (s : Tables I X J) (x : Query X)
    (m : BooleanBlockTeacher.Move I J) : rowDistance s (flip s x m) = 1 := by
  have h : ChangesToward s (flip s x m) x m := by
    unfold ChangesToward
    rw [rows_flip_same]
    cases rows s (BooleanBlockTeacher.address s x m) <;> decide
  simpa only [self_distance, Nat.zero_add] using (progress h).symm

private theorem step_balance {t : Tables I X J} {q : ℕ → Query X}
    {r : ℕ → Tables I X J} (h : LegalRun t q r) (n : ℕ) :
    rowDistance (r n) (r (n + 1)) + rowDistance (r (n + 1)) t = rowDistance (r n) t := by
  specialize h n
  by_cases ok : (r n).predict (q n) = t.predict (q n)
  · rw [ite_eq_left ok] at h
    simp [h, self_distance]
  · rw [ite_eq_right ok] at h
    obtain ⟨m, hm, hr⟩ := h
    rw [hr, one_edit, Nat.add_comm]
    exact progress hm

private theorem balance {t : Tables I X J} {q : ℕ → Query X}
    {r : ℕ → Tables I X J} (h : LegalRun t q r) (n : ℕ) :
    pathCost r n + rowDistance (r n) t = rowDistance (r 0) t := by
  induction n with
  | zero => simp [pathCost]
  | succ n ih =>
      rw [pathCost, Finset.sum_range_succ, ← pathCost, Nat.add_assoc, step_balance h n, ih]

private theorem nonincreasing {t : Tables I X J} {q : ℕ → Query X}
    {r : ℕ → Tables I X J} (h : LegalRun t q r) {i k : ℕ} (hik : i ≤ k) :
    rowDistance (r k) t ≤ rowDistance (r i) t := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      have step := step_balance h n
      omega

private theorem constant_of_distance_eq {t : Tables I X J} {q : ℕ → Query X}
    {r : ℕ → Tables I X J} (h : LegalRun t q r) {i k : ℕ}
    (he : rowDistance (r k) t = rowDistance (r i) t) :
    ∀ n, i ≤ n → n ≤ k → r n = r i := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; rfl
  | succ n hin ih =>
      intro hnk
      have hr := h n
      by_cases ok : (r n).predict (q n) = t.predict (q n)
      · rw [ite_eq_left ok] at hr
        exact hr.trans (ih (by omega))
      · rw [ite_eq_right ok] at hr
        obtain ⟨m, hm, hn⟩ := hr
        have drop := progress hm
        rw [← hn] at drop
        have h₁ := nonincreasing h hin
        have h₂ := nonincreasing h hnk
        omega

private theorem idle_round_agrees {S : Finset (Query X)} {t : Tables I X J}
    {q : ℕ → Query X} {b : ℕ → ℕ} {r : ℕ → Tables I X J}
    (hS : CompleteRounds S q b) (h : LegalRun t q r) (j : ℕ)
    (he : rowDistance (r (b (j + 1))) t = rowDistance (r (b j)) t) :
    ∀ x ∈ S, (r (b j)).predict x = t.predict x := by
  have hconst := constant_of_distance_eq h he
  intro x hx
  obtain ⟨n, hi, hk, hq⟩ := hS.2.2.2 j x hx
  have h₀ := hconst n hi hk.le
  have h₁ := hconst (n + 1) (hi.trans (Nat.le_succ n)) hk
  by_contra hbad
  have he' : (r n).predict (q n) ≠ t.predict (q n) := by
    rwa [h₀, hq]
  have step := h n
  rw [ite_eq_right he'] at step
  obtain ⟨m, hm, hr⟩ := step
  have drop := progress hm
  rw [← hr, h₀, h₁] at drop
  omega

private theorem nearest_bound (s t : Tables I X J) (hnear : Nearest s t)
    (r : ℕ → Tables I X J) (h₀ : r 0 = s) (n : ℕ)
    (hn : (r n).predict = t.predict) : rowDistance s t ≤ pathCost r n := by
  obtain ⟨u, hu, lower, _⟩ := shortest_correction s (realized t)
  have hu' : u.predict = t.predict := hu
  exact (hnear u hu').trans (lower r n h₀ hn)

private theorem taught_rounds {S : Finset (Query X)} {f : Realized X (J → Bool)}
    (hs : Teaches (fun _ => True) f S)
    {s t : Tables I X J} (ht : t.predict = f.val) (hnear : Nearest s t)
    {q : ℕ → Query X} {b : ℕ → ℕ} (hr : CompleteRounds S q b)
    {r : ℕ → Tables I X J} (h₀ : r 0 = s) (h : LegalRun t q r) :
    (r (b (rowDistance s t))).predict = f.val ∧
      pathCost r (b (rowDistance s t)) = rowDistance s t := by
  let d := rowDistance s t
  let rem (j : ℕ) := rowDistance (r (b j)) t
  have idle {j : ℕ} (he : rem (j + 1) = rem j) : (r (b j)).predict = f.val := by
    have agree := idle_round_agrees hr h j he
    exact congrArg Subtype.val (hs (realized (r (b j))) trivial
      (fun x hx => (agree x hx).trans (congrFun ht x)))
  have zero_of_idle {j : ℕ} (he : rem (j + 1) = rem j) : rem j = 0 := by
    have lower := nearest_bound s t hnear r h₀ (b j) ((idle he).trans ht.symm)
    have hb := balance h (b j)
    rw [h₀] at hb
    change rowDistance (r (b j)) t = 0
    omega
  have bound (j : ℕ) : rem j ≤ d - j := by
    induction j with
    | zero => simp [rem, hr.1, h₀, d]
    | succ j ih =>
        have le : rem (j + 1) ≤ rem j := nonincreasing h (hr.2.1 (Nat.le_succ j))
        by_cases he : rem (j + 1) = rem j
        · rw [he, zero_of_idle he]
          exact Nat.zero_le _
        · omega
  have hz : rem d = 0 := by simpa using bound d
  have le : rem (d + 1) ≤ rem d := nonincreasing h (hr.2.1 (Nat.le_succ d))
  have eq : rem (d + 1) = rem d := by omega
  have cost := balance h (b d)
  rw [h₀] at cost
  change rowDistance (r (b d)) t = 0 at hz
  rw [hz, Nat.add_zero] at cost
  exact ⟨idle eq, cost⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] in
private theorem exists_rounds (S : Finset (Query X)) (hs : S.Nonempty) :
    ∃ q b, CompleteRounds S q b := by
  classical
  have hp := Finset.card_pos.mpr hs
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let q (n : ℕ) := (e.symm ⟨n % S.card, Nat.mod_lt _ hp⟩).val
  let b (j : ℕ) := j * S.card
  refine ⟨q, b, by simp [b], fun i j hij => Nat.mul_le_mul_right _ hij,
    fun n => (e.symm ⟨n % S.card, Nat.mod_lt _ hp⟩).property, ?_⟩
  intro j x hx
  let k := e ⟨x, hx⟩
  refine ⟨b j + k.val, Nat.le_add_right _ _, ?_, ?_⟩
  · simp only [b, Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left k.isLt _
  · have hmod : (b j + k.val) % S.card = k.val := by
      change (j * S.card + k.val) % S.card = k.val
      rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hfin : (⟨(b j + k.val) % S.card, Nat.mod_lt _ hp⟩ : Fin S.card) = k :=
      Fin.ext hmod
    change (e.symm ⟨(b j + k.val) % S.card, Nat.mod_lt _ hp⟩).val = x
    rw [hfin]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)

private theorem has_nearest (s : Tables I X J) (f : Realized X (J → Bool)) :
    ∃ t : Tables I X J, t.predict = f.val ∧ Nearest s t := by
  obtain ⟨t, ht, lower, _⟩ := shortest_correction s f
  refine ⟨t, ht, ?_⟩
  intro r hr
  let state (n : ℕ) := if n = 0 then s else r
  have hb := lower state 1 (by simp [state]) (by simpa [state] using hr.trans ht)
  simpa [pathCost, state] using hb

/-- Every legal run on complete sample rounds reaches the target by the round indexed by the
initial nearest row distance, with exactly that many edits, precisely for teaching samples.
It is equivalent even to asking only for eventual correctness of every such run. -/
theorem teaches_iff_round_correction (S : Finset (Query X)) (f : Realized X (J → Bool))
    (hS : S.Nonempty) :
    (Teaches (fun _ => True) f S ↔
      ∀ (s t : Tables I X J), t.predict = f.val → Nearest s t →
        ∀ q b, CompleteRounds S q b →
          ∀ r : ℕ → Tables I X J, r 0 = s → LegalRun t q r →
            (r (b (rowDistance s t))).predict = f.val ∧
              pathCost r (b (rowDistance s t)) = rowDistance s t) ∧
    (Teaches (fun _ => True) f S ↔
      ∀ (s t : Tables I X J), t.predict = f.val → Nearest s t →
        ∀ q b, CompleteRounds S q b →
          ∀ r : ℕ → Tables I X J, r 0 = s → LegalRun t q r →
            ∃ n, (r n).predict = f.val) := by
  have forward := fun ht s t hp hn q b hb r h₀ h =>
    taught_rounds (S := S) (f := f) ht (s := s) (t := t) hp hn
      (q := q) (b := b) hb (r := r) h₀ h
  have backward (hc : ∀ (s t : Tables I X J), t.predict = f.val → Nearest s t →
        ∀ q b, CompleteRounds S q b →
          ∀ r : ℕ → Tables I X J, r 0 = s → LegalRun t q r →
            ∃ n, (r n).predict = f.val) : Teaches (fun _ => True) f S := by
    rintro ⟨g, a, H, hg⟩ _ agree
    let s : Tables I X J := ⟨a, H⟩
    have hsg : s.predict = g := hg
    obtain ⟨t, ht, hn⟩ := has_nearest s f
    obtain ⟨q, b, hq⟩ := exists_rounds S hS
    let r : ℕ → Tables I X J := fun _ => s
    have legal : LegalRun t q r := by
      classical
      intro n
      have eq : s.predict (q n) = t.predict (q n) := by
        rw [hsg, ht]
        exact agree (q n) (hq.2.2.1 n)
      simp only [r, ite_eq_left eq]
    obtain ⟨_, hcorrect⟩ := hc s t ht hn q b hq r rfl legal
    exact Subtype.ext (hsg.symm.trans hcorrect)
  refine ⟨⟨forward, ?_⟩, ⟨?_, backward⟩⟩
  · intro h
    exact backward fun s t hp hn q b hb r h₀ hr =>
      ⟨_, (h s t hp hn q b hb r h₀ hr).1⟩
  · intro teach s t hp hn q b hb r h₀ hr
    exact ⟨_, (forward teach s t hp hn q b hb r h₀ hr).1⟩

end D5.S3.Observer.Separation.TeachingSampleRounds
