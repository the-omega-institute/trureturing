/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesAxiom
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesAxiom
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: none
   digest: Alternation reduces the full chirotope relation to increasing lists. -/

import D5.S3.Combinatorics.Matroids.Spikes.MoralesSigns

namespace Morales

/-- The chirotope test on a list of sign products. -/
def Balanced (terms : List ℤ) : Prop :=
  (∀ t ∈ terms, t = 0) ∨ (1 ∈ terms ∧ -1 ∈ terms)

theorem Balanced.perm {s t : List ℤ} (h : s.Perm t) : Balanced s ↔ Balanced t := by
  simp only [Balanced, h.mem_iff]

theorem Balanced.neg (s : List ℤ) : Balanced (s.map (- ·)) ↔ Balanced s := by
  have hm (t : ℤ) : t ∈ s.map (- ·) ↔ -t ∈ s := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx, he⟩
      simpa [← he] using hx
    · intro ht
      exact ⟨-t, ht, neg_neg t⟩
  simp only [Balanced, hm, neg_neg, and_comm]
  apply or_congr_left
  constructor <;> intro h t ht
  · simpa using h (-t) (by simpa using ht)
  · simpa using h (-t) ht

/-- The terms of expansion with deletion at index `i` and coefficient
`(-1)^i`, in index order. -/
def laplace (f : Endpoint → List Endpoint → ℤ) : List Endpoint → List ℤ
  | [] => []
  | b :: bs => f b bs :: laplace (fun e rest => -f e (b :: rest)) bs

theorem laplace_neg (f : Endpoint → List Endpoint → ℤ) (l : List Endpoint) :
    laplace (fun e r => -f e r) l = (laplace f l).map (- ·) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    simp only [laplace, List.map_cons, neg_neg]
    have hh := ih (fun e r => -f e (b :: r))
    simpa only [neg_neg] using congrArg (List.cons (-f b l)) hh

def AlternatingTail (f : Endpoint → List Endpoint → ℤ) : Prop :=
  ∀ e p a b r, f e (p ++ a :: b :: r) = -f e (p ++ b :: a :: r)

private theorem alternating_cons {f : Endpoint → List Endpoint → ℤ}
    (hf : AlternatingTail f) (b : Endpoint) : AlternatingTail (fun e r => -f e (b :: r)) := by
  intro e p a c r
  simpa only [List.cons_append, neg_neg] using (congrArg Neg.neg (hf e (b :: p) a c r))

theorem laplace_swap {f : Endpoint → List Endpoint → ℤ}
    (hf : AlternatingTail f) (p : List Endpoint) (a b : Endpoint) (r : List Endpoint) :
    (laplace f (p ++ a :: b :: r)).Perm ((laplace f (p ++ b :: a :: r)).map (- ·)) := by
  induction p generalizing f with
  | nil =>
    simp only [List.nil_append, laplace, neg_neg, List.map_cons, ← laplace_neg]
    have h : (fun e l => f e (a :: b :: l)) = (fun e l => -f e (b :: a :: l)) := by
      funext e l
      exact hf e [] a b l
    rw [h]
    exact List.Perm.swap _ _ _
  | cons c p ih =>
    simp only [List.cons_append, laplace, List.map_cons]
    rw [hf c p a b r]
    exact (ih (alternating_cons hf c)).cons _

theorem laplace_balanced_perm {f : Endpoint → List Endpoint → ℤ}
    (hf : AlternatingTail f) {l r : List Endpoint} (hp : l.Perm r) (p : List Endpoint) :
    Balanced (laplace f (p ++ l)) ↔ Balanced (laplace f (p ++ r)) := by
  induction hp generalizing p with
  | nil => rfl
  | cons c _ ih => simpa only [List.append_assoc, List.singleton_append] using ih (p ++ [c])
  | swap a b r =>
    exact (Balanced.perm (laplace_swap hf p b a r)).trans (Balanced.neg _)
  | trans _ _ hi hj => exact (hi p).trans (hj p)

private theorem balanced_self_neg {s : List ℤ} (h : s.Perm (s.map (- ·)))
    (hs : ∀ t ∈ s, t = -1 ∨ t = 0 ∨ t = 1) : Balanced s := by
  by_cases hz : ∀ t ∈ s, t = 0
  · exact .inl hz
  · push Not at hz
    obtain ⟨t, ht, hne⟩ := hz
    have hn : -t ∈ s := h.mem_iff.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rcases hs t ht with hneg | hzero | hpos
    · subst t
      exact .inr ⟨by simpa using hn, ht⟩
    · exact (hne hzero).elim
    · subst t
      exact .inr ⟨ht, by simpa using hn⟩

/-- The seven Grassmann–Plücker terms. `b` is appended to the five-tuple. -/
def fullTerms (a b : List Endpoint) : List ℤ :=
  laplace (fun e r => chiList (a ++ [e]) * chiList r) b

/-- Full rank-six chirotope sign axiom on arbitrary tuples, including repetitions. -/
def FullChirotope : Prop :=
  ∀ (a : Fin 5 → Endpoint) (b : Fin 7 → Endpoint),
    Balanced (fullTerms (List.ofFn a) (List.ofFn b))

theorem parity_range (n : ℕ) : parity n = -1 ∨ parity n = 1 := by
  unfold parity
  split <;> simp

theorem sign_range (x : ℤ) : sign x = -1 ∨ sign x = 0 ∨ sign x = 1 := by
  unfold sign
  split
  · exact .inr (.inr rfl)
  · split <;> simp

abbrev IsSign (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

private theorem isSign_mul {x y : ℤ} (hx : IsSign x) (hy : IsSign y) : IsSign (x * y) := by
  rcases hx with h | h | h <;> rcases hy with k | k | k <;> subst x <;> subst y <;> decide

private theorem isSign_neg {x : ℤ} (h : IsSign x) : IsSign (-x) := by
  rcases h with h | h | h <;> subst x <;> decide

theorem orderedSign_range (l : List Endpoint) : IsSign (orderedSign l) := by
  unfold orderedSign
  dsimp only
  split
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inr rfl)
      · exact sign_range _
  · split
    · split
      · apply isSign_mul
        · rcases parity_range _ with h | h
          · exact .inl h
          · exact .inr (.inr h)
        · unfold beta
          split <;> decide
      · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)

theorem chi_range (l : List Endpoint) : IsSign (chiList l) := by
  unfold chiList
  split
  · apply isSign_mul _ (orderedSign_range _)
    rcases parity_range _ with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · exact .inr (.inl rfl)

private theorem laplace_range (f : Endpoint → List Endpoint → ℤ)
    (hf : ∀ e r, IsSign (f e r)) (b : List Endpoint) :
    ∀ t ∈ laplace f b, IsSign t := by
  induction b generalizing f with
  | nil => simp [laplace]
  | cons x b ih =>
    intro t ht
    simp only [laplace, List.mem_cons] at ht
    rcases ht with h | h
    · exact h ▸ hf x b
    · exact ih _ (fun e r => isSign_neg (hf e (x :: r))) t h

theorem fullTerms_range (a b : List Endpoint) :
    ∀ t ∈ fullTerms a b, IsSign t :=
  laplace_range _ (fun _ _ => isSign_mul (chi_range _) (chi_range _)) b

private theorem full_alt (a : List Endpoint) :
    AlternatingTail (fun e r => chiList (a ++ [e]) * chiList r) := by
  intro e p x y r
  change chiList (a ++ [e]) * chiList (p ++ x :: y :: r) =
    -(chiList (a ++ [e]) * chiList (p ++ y :: x :: r))
  rw [chi_adjacent p x y r, mul_neg]

private theorem fullTerms_perm_right (a : List Endpoint) {b c : List Endpoint} (hp : b.Perm c) :
    Balanced (fullTerms a b) ↔ Balanced (fullTerms a c) :=
  laplace_balanced_perm (full_alt a) hp []

private theorem fullTerms_perm_left {a c : List Endpoint} (hp : a.Perm c) (b : List Endpoint) :
    Balanced (fullTerms a b) ↔ Balanced (fullTerms c b) := by
  suffices ∀ p, Balanced (fullTerms (p ++ a) b) ↔ Balanced (fullTerms (p ++ c) b) from this []
  intro p
  induction hp generalizing p with
  | nil => rfl
  | cons x _ ih => simpa only [List.append_assoc, List.singleton_append] using ih (p ++ [x])
  | swap x y r =>
    unfold fullTerms
    have h : (fun e s => chiList ((p ++ y :: x :: r) ++ [e]) * chiList s) =
        (fun e s => -(chiList ((p ++ x :: y :: r) ++ [e]) * chiList s)) := by
      funext e s
      simp only [List.append_assoc, List.cons_append]
      rw [chi_adjacent p y x (r ++ [e]), neg_mul]
    rw [h, laplace_neg, Balanced.neg]
  | trans _ _ hi hj => exact (hi p).trans (hj p)

private theorem duplicate_perm {b : List Endpoint} (h : ¬b.Nodup) :
    ∃ e r, b.Perm (e :: e :: r) := by
  induction b with
  | nil => exact (h List.nodup_nil).elim
  | cons e b ih =>
    by_cases hm : e ∈ b
    · exact ⟨e, b.erase e, (List.perm_cons_erase hm).cons e⟩
    · obtain ⟨x, r, hp⟩ := ih (fun hb => h (List.nodup_cons.mpr ⟨hm, hb⟩))
      refine ⟨x, e :: r, (hp.cons e).trans ?_⟩
      exact (List.Perm.swap x e (x :: r)).trans ((List.Perm.swap x e r).cons x)

private theorem full_repeated_left {a : List Endpoint} (h : ¬a.Nodup) (b : List Endpoint) :
    Balanced (fullTerms a b) := by
  have hh e : chiList (a ++ [e]) = 0 :=
    chi_repeated (fun hd => h hd.of_append_left)
  unfold fullTerms
  simp only [hh, zero_mul]
  apply Or.inl
  induction b with
  | nil => simp [laplace]
  | cons e b ih => simpa [laplace] using ih

private theorem full_repeated_right (a : List Endpoint) {b : List Endpoint} (h : ¬b.Nodup) :
    Balanced (fullTerms a b) := by
  obtain ⟨e, r, hp⟩ := duplicate_perm h
  apply (fullTerms_perm_right a hp).mpr
  unfold fullTerms
  exact balanced_self_neg (laplace_swap (full_alt a) [] e e r)
    (laplace_range _ (fun x s => isSign_mul (chi_range _) (chi_range _)) _)

theorem full_of_increasing
    (h : ∀ a ∈ choices 5, ∀ b ∈ choices 7, Balanced (fullTerms a b)) : FullChirotope := by
  intro a b
  let l := List.ofFn a
  let r := List.ofFn b
  change Balanced (fullTerms l r)
  by_cases hl : l.Nodup
  · by_cases hr : r.Nodup
    · apply (fullTerms_perm_left (sorted_perm l) r).mp
      apply (fullTerms_perm_right (sorted l) (sorted_perm r)).mp
      exact h _ (increasing_mem_choices (sorted_increasing hl)
        ((sorted_perm l).length_eq.trans List.length_ofFn))
        _ (increasing_mem_choices (sorted_increasing hr)
        ((sorted_perm r).length_eq.trans List.length_ofFn))
    · exact full_repeated_right l hr
  · exact full_repeated_left hl r

end Morales
