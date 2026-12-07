/- GID: D5/S1/Words/Forbidden/NyldonPrefix
   generality: I
   mirror-B: D5/B/S1/Words/Forbidden/NyldonPrefix
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: The binary prefix 1000100101 is forbidden but outside the family in CPS Proposition 9. -/

/-
admission_basis: escape-witness
proof_shape: result: content
escape_witness: first_factor_dichotomy and factorization_iff_nf
-/

import Mathlib.Data.List.Lex
import Mathlib.Order.Fin.Basic

/-! # A forbidden Nyldon prefix outside Proposition 9

Charlier, Philibert and Stipulanti, *Nyldon words* (arXiv:1804.09735v2),
Open Problem 11, asks whether Proposition 9 lists all forbidden prefixes.
The prefix 1000100101 has two possible first factors over arbitrary extensions.
-/

set_option autoImplicit false
set_option Elab.async false

namespace D5.S1.Words.Forbidden.NyldonPrefix

abbrev Word := List (Fin 2)
def lexLess : Word → Word → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true else if b < a then false else lexLess as bs

def push (w : Word) : List Word → List Word
  | [] => [w]
  | x :: xs => if lexLess x w then push (w ++ x) xs else w :: x :: xs

def nf : Word → List Word
  | [] => []
  | a :: as => push [a] (nf as)

private theorem push_preserves_prefix (w : Word) (fs : List Word) :
    ∃ s rs, push w fs = (w ++ s) :: rs := by
  induction fs generalizing w with
  | nil => exact ⟨[], [], by simp [push]⟩
  | cons x xs ih =>
    by_cases h : lexLess x w = true
    · obtain ⟨s, rs, e⟩ := ih (w ++ x)
      exact ⟨x ++ s, rs, by simpa [push, h, List.append_assoc] using e⟩
    · exact ⟨[], x :: xs, by simp [push, h]⟩

private theorem push_100 (s : Word) (rs : List Word) :
    push [1] (push [0] (push [0] ((1 :: s) :: rs))) =
      push [1,0,0] ((1 :: s) :: rs) := by
  simp [push, lexLess]

private theorem push_1000 (s : Word) (rs : List Word) :
    push [1] (push [0] (push [0] (push [0] ((1 :: s) :: rs)))) =
      push [1,0,0,0] ((1 :: s) :: rs) := by
  simp [push, lexLess]

private theorem first_101 (u : Word) :
    (∃ rs, nf ([1,0,1] ++ u) = [1,0] :: rs) ∨
    (∃ s rs, nf ([1,0,1] ++ u) = ([1,0,1] ++ s) :: rs) := by
  obtain ⟨s, rs, e⟩ := push_preserves_prefix [1] (nf u)
  have e' : nf (1 :: u) = (1 :: s) :: rs := e
  have h : nf ([1,0,1] ++ u) = push [1,0] ((1 :: s) :: rs) := by
    change push [1] (push [0] (nf (1 :: u))) = _
    rw [e']
    simp [push, lexLess]
  rw [h]
  by_cases hc : lexLess (1 :: s) [1,0] = true
  · right
    simp only [push, hc, ite_true]
    obtain ⟨t, ts, et⟩ := push_preserves_prefix ([1,0] ++ (1 :: s)) rs
    exact ⟨s ++ t, ts, by simpa [List.append_assoc] using et⟩
  · left
    exact ⟨(1 :: s) :: rs, by simp [push, hc]⟩

private theorem first_factor_dichotomy (u : Word) :
    (∃ rs, nf ([1,0,0,0,1,0,0,1,0,1] ++ u) = [1,0,0,0] :: rs) ∨
    (∃ rs, nf ([1,0,0,0,1,0,0,1,0,1] ++ u) = [1,0,0,0,1,0,0] :: rs) := by
  have h : nf ([1,0,0,0,1,0,0,1,0,1] ++ u) =
      push [1] (push [0] (push [0] (push [0]
        (push [1] (push [0] (push [0] (nf ([1,0,1] ++ u)))))))) := rfl
  rw [h]
  rcases first_101 u with ⟨rs, he⟩ | ⟨s, rs, he⟩
  · left
    rw [he]
    rw [push_100]
    have hm : push [1,0,0] ([1,0] :: rs) = push [1,0,0,1,0] rs := by
      simp [push, lexLess]
    rw [hm]
    obtain ⟨t, ts, et⟩ := push_preserves_prefix [1,0,0,1,0] rs
    rw [et]
    change (∃ rs, push [1] (push [0] (push [0] (push [0] ((1 :: (0 :: 0 :: 1 :: 0 :: t)) :: ts)))) = [1,0,0,0] :: rs)
    rw [push_1000]
    exact ⟨([1,0,0,1,0] ++ t) :: ts, by simp [push, lexLess]⟩
  · right
    rw [he]
    change (∃ ts, push [1] (push [0] (push [0] (push [0] (push [1] (push [0] (push [0] ((1 :: (0 :: 1 :: s)) :: rs))))))) = [1,0,0,0,1,0,0] :: ts)
    rw [push_100]
    have hm : push [1,0,0] ((1 :: 0 :: 1 :: s) :: rs) =
        [1,0,0] :: (1 :: 0 :: 1 :: s) :: rs := by simp [push, lexLess]
    rw [hm]
    rw [push_1000]
    exact ⟨(1 :: 0 :: 1 :: s) :: rs, by simp [push, lexLess]⟩

private theorem factorization_empty_extension : nf [1,0,0,0,1,0,0,1,0,1] =
    [[1,0,0,0,1,0,0], [1,0,1]] := by decide
private theorem factorization_zero_extension : nf [1,0,0,0,1,0,0,1,0,1,0] =
    [[1,0,0,0], [1,0,0,1,0,1,0]] := by decide

private theorem lexLess_iff (a b : Word) : lexLess a b = true ↔ a < b := by
  induction a generalizing b with
  | nil => cases b <;> simp [lexLess]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLess]
    | cons y ys =>
      change _ ↔ List.Lex (· < ·) (x :: xs) (y :: ys)
      rw [List.cons_lex_cons_iff]
      rcases lt_trichotomy x y with h | rfl | h
      · simp [lexLess, h]
      · simp [lexLess, ih]
      · simp [lexLess, h, not_lt_of_gt h, ne_of_gt h]

private theorem prefix_le (a b : Word) : a ≤ a ++ b := by
  cases b with
  | nil => simp
  | cons b bs =>
    apply le_of_lt
    simpa using (List.Lex.append_left ((· < ·) : Fin 2 → Fin 2 → Prop) (List.Lex.nil : List.Lex (· < ·) [] (b :: bs)) a)

private theorem push_flatten (w : Word) (fs : List Word) :
    (push w fs).flatten = w ++ fs.flatten := by
  induction fs generalizing w with
  | nil => simp [push]
  | cons x xs ih =>
    by_cases h : lexLess x w = true
    · simp [push, h, ih, List.append_assoc]
    · simp [push, h]

private theorem nf_flatten (w : Word) : (nf w).flatten = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [nf, push_flatten, ih]

private theorem push_partition (w : Word) (fs : List Word) :
    ∃ pre suffix : List Word, fs = pre ++ suffix ∧
      push w fs = (w ++ pre.flatten) :: suffix ∧
      push w pre = [w ++ pre.flatten] := by
  induction fs generalizing w with
  | nil => exact ⟨[], [], by simp [push]⟩
  | cons x xs ih =>
    by_cases h : lexLess x w = true
    · obtain ⟨p, s, e, e₁, e₂⟩ := ih (w ++ x)
      exact ⟨x :: p, s, by simp [e], by simpa [push, h, List.append_assoc] using e₁,
        by simpa [push, h, List.append_assoc] using e₂⟩
    · exact ⟨[], x :: xs, by simp [push, h]⟩

private theorem push_bound (w : Word) (fs : List Word) (b : Word)
    (h : ∀ x ∈ push w fs, x ≤ b) :
    w ≤ b ∧ ∀ x ∈ fs, x ≤ b := by
  induction fs generalizing w with
  | nil => simpa [push] using h
  | cons x xs ih =>
    by_cases hc : lexLess x w = true
    · rw [push, ite_eq_left hc] at h
      obtain ⟨hw, hxs⟩ := ih (w ++ x) h
      have hw' := le_trans (prefix_le w x) hw
      exact ⟨hw', fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_trans (le_of_lt ((lexLess_iff y w).mp hc)) hw'
        · exact hxs y hy⟩
    · simpa [push, hc] using h

private theorem push_append_of_bound (w b : Word) (fs gs : List Word)
    (h : ∀ x ∈ push w fs, x ≤ b) :
    push w (fs ++ b :: gs) = push w fs ++ b :: gs := by
  induction fs generalizing w with
  | nil =>
    have hw := (push_bound w [] b h).1
    have hc : lexLess b w ≠ true := fun hc => (not_lt_of_ge hw) ((lexLess_iff b w).mp hc)
    simp [push, hc]
  | cons x xs ih =>
    by_cases hc : lexLess x w = true
    · simp only [List.cons_append, push, hc, ite_true] at h ⊢
      exact ih (w ++ x) h
    · simp [push, hc]

private theorem nf_append_of_bound (u v b : Word) (gs : List Word)
    (hv : nf v = b :: gs) (h : ∀ x ∈ nf u, x ≤ b) :
    nf (u ++ v) = nf u ++ nf v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h' := (push_bound [a] (nf u) b h).2
    simp only [List.cons_append, nf]
    rw [ih h', hv, push_append_of_bound [a] b (nf u) gs h]

private theorem nf_flatten_of_singletons (fs : List Word)
    (hs : fs.Pairwise (· ≤ ·)) (hn : ∀ x ∈ fs, nf x = [x]) :
    nf fs.flatten = fs := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hn x (by simp)
    have hr := ih (List.pairwise_cons.mp hs).2 (fun y hy => hn y (by simp [hy]))
    simp only [List.flatten_cons]
    cases xs with
    | nil => simpa using hx
    | cons y ys =>
      have hxy : x ≤ y := (List.pairwise_cons.mp hs).1 y (by simp)
      rw [nf_append_of_bound x (y :: ys).flatten y ys hr (by simpa [hx]), hx, hr]
      rfl

private theorem push_sorted (w : Word) (fs : List Word)
    (hs : fs.Pairwise (· ≤ ·)) : (push w fs).Pairwise (· ≤ ·) := by
  induction fs generalizing w with
  | nil => simp [push]
  | cons x xs ih =>
    by_cases hc : lexLess x w = true
    · simp only [push, hc, ite_true]
      exact ih (w ++ x) (List.pairwise_cons.mp hs).2
    · have hw : w ≤ x := le_of_not_gt (fun h => hc ((lexLess_iff x w).mpr h))
      rw [push, ite_eq_right hc, List.pairwise_cons]
      exact ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hw
        · exact le_trans hw ((List.pairwise_cons.mp hs).1 y hy), hs⟩

/-- Each computed factor is nonempty, individually fixed by the algorithm, and
the factors are nondecreasing. The consumed prefix of the old factorization
recomputes on its own by the no-crossing lemma above. -/
private theorem nf_spec (w : Word) :
    (nf w).Pairwise (· ≤ ·) ∧ ∀ x ∈ nf w, x ≠ [] ∧ nf x = [x] := by
  induction w with
  | nil => simp [nf]
  | cons a w ih =>
    refine ⟨push_sorted [a] (nf w) ih.1, ?_⟩
    obtain ⟨p, s, e, hp, he⟩ := push_partition [a] (nf w)
    have hps : p.Pairwise (· ≤ ·) := by
      have hh := ih.1
      rw [e] at hh
      exact (List.pairwise_append.mp hh).1
    have hpn : ∀ x ∈ p, nf x = [x] := fun x hx =>
      (ih.2 x (by rw [e]; exact List.mem_append_left s hx)).2
    have hf := nf_flatten_of_singletons p hps hpn
    intro x hx
    change x ∈ push [a] (nf w) at hx
    rw [hp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨by simp, ?_⟩
      change push [a] (nf p.flatten) = _
      rw [hf, he]
    · exact ih.2 x (by rw [e]; exact List.mem_append_right p hx)

/-- CPS Definition 4, with recursion only on strictly shorter factors. -/
def Nyldon (w : Word) : Prop :=
  w ≠ [] ∧ ¬ ∃ fs : List Word, fs.flatten = w ∧ fs.Pairwise (· ≤ ·) ∧
    ∀ x ∈ fs, ∃ _ : x.length < w.length, Nyldon x
termination_by w.length

/-- A CPS factorization is nondecreasing and consists of Nyldon words. -/
def Factorization (w : Word) (fs : List Word) : Prop :=
  fs.flatten = w ∧ fs.Pairwise (· ≤ ·) ∧ ∀ x ∈ fs, Nyldon x

private theorem mem_length_le (x : Word) (fs : List Word) (hx : x ∈ fs) :
    x.length ≤ fs.flatten.length := by
  induction fs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · simp only [List.flatten_cons, List.length_append]
      have := ih hx
      omega

private theorem proper_lengths (fs : List Word) (h : 2 ≤ fs.length)
    (hn : ∀ x ∈ fs, x ≠ []) : ∀ x ∈ fs, x.length < fs.flatten.length := by
  cases fs with
  | nil => simp at h
  | cons a as =>
    cases as with
    | nil => simp at h
    | cons b bs =>
      have ha : 0 < a.length := List.length_pos_iff.mpr (hn a (by simp))
      have hb : 0 < b.length := List.length_pos_iff.mpr (hn b (by simp))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.flatten_cons, List.length_append]
        omega
      · have := mem_length_le x (b :: bs) hx
        simp only [List.flatten_cons, List.length_append] at *
        omega

private theorem nyldon_iff_singleton (w : Word) : Nyldon w ↔ nf w = [w] := by
  induction w using (measure (fun w : Word => w.length)).wf.induction with
  | h w ih =>
    rw [Nyldon]
    constructor
    · rintro ⟨hne, hno⟩
      have hf := nf_flatten w
      have hs := nf_spec w
      cases e : nf w with
      | nil => exact (hne (by simpa [e] using hf.symm)).elim
      | cons a as =>
        cases as with
        | nil => simpa [e] using hf
        | cons b bs =>
          exfalso
          apply hno
          refine ⟨a :: b :: bs, by simpa [e] using hf, by simpa [e] using hs.1, ?_⟩
          intro x hx
          have hn : ∀ y ∈ a :: b :: bs, y ≠ [] := fun y hy =>
            (hs.2 y (by simpa [e] using hy)).1
          have hl := proper_lengths (a :: b :: bs) (by simp) hn x hx
          have hlen : x.length < w.length := by
            rw [e] at hf
            exact hf ▸ hl
          exact ⟨hlen, (ih x hlen).mpr (hs.2 x (by simpa [e] using hx)).2⟩
    · intro h
      refine ⟨fun e => by subst w; contradiction, ?_⟩
      rintro ⟨fs, hf, hs, hn⟩
      have hsingle : ∀ x ∈ fs, nf x = [x] := by
        intro x hx
        obtain ⟨hl, hy⟩ := hn x hx
        exact (ih x hl).mp hy
      have he := nf_flatten_of_singletons fs hs hsingle
      rw [hf, h] at he
      obtain ⟨hh, _⟩ := hn w (by simp [← he])
      exact (Nat.lt_irrefl _ hh)

/-- Both directions of the algorithm-to-definition bridge, including uniqueness. -/
private theorem factorization_iff_nf (w : Word) (fs : List Word) :
    Factorization w fs ↔ nf w = fs := by
  constructor
  · rintro ⟨rfl, hs, hn⟩
    exact nf_flatten_of_singletons fs hs (fun x hx => (nyldon_iff_singleton x).mp (hn x hx))
  · rintro rfl
    exact ⟨nf_flatten w, (nf_spec w).1,
      fun x hx => (nyldon_iff_singleton x).mpr ((nf_spec w).2 x hx).2⟩

/-- A forbidden prefix has no finite extension that is Nyldon. -/
def ForbiddenPrefix (p : Word) : Prop := ∀ u : Word, ¬ Nyldon (p ++ u)

/-- The family in CPS Proposition 9, with its quantifiers over all extensions
and all nondecreasing Nyldon factorizations of the indicated suffix. -/
def FamilyF (p : Word) : Prop :=
  ∃ p₁ p₂ p₃ : Word, p = p₁ ++ p₂ ++ p₃ ∧ Nyldon p₁ ∧ p₁ ≤ p₂ ∧
    ∀ (u n : Word) (ns : List Word), Factorization (p₂ ++ p₃ ++ u) (n :: ns) →
      p₂.length ≤ n.length

private theorem family_constant_first (p : Word) (h : FamilyF p) :
    ∃ first : Word, ∀ u : Word, ∃ rs : List Word, nf (p ++ u) = first :: rs := by
  obtain ⟨p₁, p₂, p₃, rfl, h₁, h₁₂, hcut⟩ := h
  refine ⟨p₁, fun u => ?_⟩
  have hn := (nyldon_iff_singleton p₁).mp h₁
  have hf := nf_flatten (p₂ ++ p₃ ++ u)
  cases e : nf (p₂ ++ p₃ ++ u) with
  | nil =>
    have hv : p₂ ++ p₃ ++ u = [] := by
      rw [e] at hf
      exact hf.symm
    refine ⟨[], ?_⟩
    simpa only [List.append_assoc, hv, List.append_nil] using hn
  | cons n ns =>
    have hfac := (factorization_iff_nf (p₂ ++ p₃ ++ u) (n :: ns)).mpr e
    have hlen := hcut u n ns hfac
    have hp₂ : p₂ <+: p₂ ++ p₃ ++ u := by
      rw [List.append_assoc]
      exact List.prefix_append _ _
    have hnp : n <+: p₂ ++ p₃ ++ u := ⟨ns.flatten, hfac.1⟩
    obtain ⟨t, ht⟩ := List.prefix_of_prefix_length_le hp₂ hnp hlen
    have hle : p₁ ≤ n := le_trans h₁₂ (ht ▸ prefix_le p₂ t)
    refine ⟨n :: ns, ?_⟩
    rw [List.append_assoc, List.append_assoc,
      nf_append_of_bound p₁ (p₂ ++ (p₃ ++ u)) n ns (by simpa [List.append_assoc] using e)
        (by simpa [hn] using hle), hn]
    simpa [List.append_assoc] using congrArg (List.cons p₁) e

/-- The explicit binary witness answers the existence subquestion of Open Problem 11. -/
theorem result :
    ∃ p : Word, p = [1,0,0,0,1,0,0,1,0,1] ∧
      ForbiddenPrefix p ∧ ¬ FamilyF p := by
  refine ⟨[1,0,0,0,1,0,0,1,0,1], rfl, ?_, ?_⟩
  · intro u h
    have he := (nyldon_iff_singleton _).mp h
    rcases first_factor_dichotomy u with ⟨rs, hrs⟩ | ⟨rs, hrs⟩
    · rw [he] at hrs
      have hlen := congrArg List.length (List.cons.inj hrs).1
      simp at hlen
    · rw [he] at hrs
      have hlen := congrArg List.length (List.cons.inj hrs).1
      simp at hlen
  · intro h
    obtain ⟨first, hf⟩ := family_constant_first _ h
    obtain ⟨r₀, hr₀⟩ := hf []
    obtain ⟨r₁, hr₁⟩ := hf [0]
    rw [List.append_nil, factorization_empty_extension] at hr₀
    change nf [1,0,0,0,1,0,0,1,0,1,0] = first :: r₁ at hr₁
    rw [factorization_zero_extension] at hr₁
    have hne : ([1,0,0,0,1,0,0] : Word) ≠ [1,0,0,0] := by decide
    exact hne ((List.cons.inj hr₀).1.trans (List.cons.inj hr₁).1.symm)

#print axioms result
#print axioms factorization_iff_nf
#print axioms nyldon_iff_singleton
#print axioms first_factor_dichotomy
#print axioms factorization_empty_extension
#print axioms factorization_zero_extension

end D5.S1.Words.Forbidden.NyldonPrefix
