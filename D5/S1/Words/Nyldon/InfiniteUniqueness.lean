/- GID: D5/S1/Words/Nyldon/InfiniteUniqueness
   generality: G
   mirror-B: D5/B/S1/Words/Nyldon/InfiniteUniqueness
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Uniqueness of infinite nondecreasing factorizations into finite Nyldon words over finite ordered alphabets. -/

import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Prod

set_option autoImplicit false
set_option Elab.async false

namespace D5.S1.Words.Nyldon.InfiniteUniqueness

variable {α : Type*} [LinearOrder α]

/-- A finite nondecreasing factorization into words from N. -/
def Factors (N : List α → Prop) (fs : List (List α)) : Prop :=
  (∀ v ∈ fs, N v) ∧ fs.Pairwise (· ≤ ·)

/-- Finite-word properties used by the infinite uniqueness proof.
For Nyldon words these are CPS Definition 4, Proposition 5 and Theorem 13. -/
private structure FiniteTheory (N : List α → Prop) : Prop where
  nonempty : ∀ v, N v → v ≠ []
  existsFactors : ∀ v, ∃ fs, Factors N fs ∧ fs.flatten = v
  indecomposable : ∀ v fs, N v → Factors N fs → fs.flatten = v → fs = [v]
  suffix_lt : ∀ p s, p ≠ [] → N s → N (p ++ s) → s < p ++ s

private theorem Factors.cons {N : List α → Prop} {v : List α} {fs : List (List α)}
    (h : Factors N (v :: fs)) :
    N v ∧ Factors N fs ∧ (∀ u ∈ fs, v ≤ u) := by
  simp only [Factors, List.mem_cons, List.pairwise_cons] at h ⊢
  exact ⟨h.1 v (Or.inl rfl), ⟨fun u hu => h.1 u (Or.inr hu), h.2.2⟩, h.2.1⟩

private theorem factors_cons {N : List α → Prop} {v : List α} {fs : List (List α)}
    (hv : N v) (hf : Factors N fs) (h : ∀ u ∈ fs, v ≤ u) :
    Factors N (v :: fs) := by
  exact ⟨by simpa using And.intro hv hf.1, List.pairwise_cons.mpr ⟨h, hf.2⟩⟩

private theorem factors_append {N : List α → Prop} {fs gs : List (List α)}
    (hf : Factors N fs) (hg : Factors N gs)
    (h : ∀ u ∈ fs, ∀ v ∈ gs, u ≤ v) : Factors N (fs ++ gs) := by
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hf.1 v hv
    · exact hg.1 v hv
  · exact List.pairwise_append.mpr ⟨hf.2, hg.2, h⟩

/-- Every factor is bounded by a Nyldon suffix of the concatenation. -/
private theorem bounded_by_suffix {N : List α → Prop} {fs : List (List α)}
    (hf : Factors N fs) {v : List α} (hv : v ∈ fs) :
    ∃ p s, fs.flatten = p ++ s ∧ N s ∧ v ≤ s := by
  induction fs generalizing v with
  | nil => simp at hv
  | cons a as ih =>
    rcases as with _ | ⟨b, bs⟩
    · have e : v = a := by simpa using hv
      subst v
      exact ⟨[], a, by simp, hf.cons.1, le_rfl⟩
    · have h := hf.cons
      rcases List.mem_cons.mp hv with rfl | hv
      · obtain ⟨p, s, he, hn, hb⟩ := ih h.2.1 (v := b) (by simp)
        exact ⟨v ++ p, s, by simp [he, List.append_assoc], hn,
          (h.2.2 b (by simp)).trans hb⟩
      · obtain ⟨p, s, he, hn, hb⟩ := ih h.2.1 hv
        exact ⟨a ++ p, s, by simp [he, List.append_assoc], hn, hb⟩

/-- A finite block of an infinite word, specified by its start and length. -/
def block (w : ℕ → α) (p n : ℕ) : List α :=
  List.ofFn fun i : Fin n => w (p + i.val)

omit [LinearOrder α] in
@[simp] private theorem block_length (w : ℕ → α) (p n : ℕ) :
    (block w p n).length = n := by simp [block]

omit [LinearOrder α] in
private theorem block_add (w : ℕ → α) (p m n : ℕ) :
    block w p (m + n) = block w p m ++ block w (p+m) n := by
  unfold block
  rw [List.ofFn_add]
  congr 1
  congr 1
  funext i
  simp [Nat.add_assoc]

omit [LinearOrder α] in
private theorem block_prefix (w : ℕ → α) (p m n : ℕ) (h : m ≤ n) :
    block w p m <+: block w p n := by
  refine ⟨block w (p+m) (n-m), ?_⟩
  rw [← block_add, Nat.add_sub_of_le h]

/-- The cuts of a factorization, starting at an arbitrary position. -/
private structure Factorization (N : List α → Prop) (w : ℕ → α) (base : ℕ) where
  cut : ℕ → ℕ
  first : cut 0 = base
  increasing : StrictMono cut
  good : ∀ i, N (block w (cut i) (cut (i+1) - cut i))
  sorted : Monotone (fun i => block w (cut i) (cut (i+1) - cut i))

variable {N : List α → Prop} {w : ℕ → α} {base : ℕ}

private def Factorization.word (f : Factorization N w base) (i : ℕ) : List α :=
  block w (f.cut i) (f.cut (i+1) - f.cut i)

/-- The residual factors inside a single original factor. The strict upper
bound prevents a refinement from crossing the next original cut. -/
private structure At (f : Factorization N w base) (p : ℕ) where
  index : ℕ
  lower : f.cut index ≤ p
  upper : p < f.cut (index+1)
  head : List α
  tail : List (List α)
  valid : Factors N (head :: tail)
  concat : head ++ tail.flatten = block w p (f.cut (index+1) - p)

private def startAt (f : Factorization N w base) (i : ℕ) : At f (f.cut i) where
  index := i
  lower := le_rfl
  upper := f.increasing (Nat.lt_succ_self i)
  head := f.word i
  tail := []
  valid := factors_cons (f.good i) ⟨by simp, by simp⟩ (by simp)
  concat := by simp [Factorization.word]

private theorem At.head_length_le {f : Factorization N w base} {p : ℕ} (a : At f p) :
    a.head.length ≤ f.cut (a.index+1) - p := by
  have h := congrArg List.length a.concat
  simp only [List.length_append, block_length] at h
  omega

private theorem At.head_block {f : Factorization N w base} {p : ℕ} (a : At f p) :
    a.head = block w p a.head.length := by
  have h : a.head <+: block w p (f.cut (a.index+1)-p) := ⟨a.tail.flatten, a.concat⟩
  have k := block_prefix w p a.head.length _ a.head_length_le
  exact (List.prefix_of_prefix_length_le h k (by simp)).eq_of_length (by simp)

/-- At an original cut the residual consists of the original Nyldon word. -/
private theorem At.at_cut (T : FiniteTheory N) {f : Factorization N w base}
    {p : ℕ} (a : At f p) {i : ℕ} (h : p = f.cut i) : a.head = f.word i := by
  have hi : a.index = i := by
    rcases lt_trichotomy a.index i with hlt | heq | hgt
    · have := f.increasing.monotone (show a.index+1 ≤ i by omega)
      have := a.upper
      omega
    · exact heq
    · have := f.increasing hgt
      have := a.lower
      omega
  have he : (a.head :: a.tail).flatten = f.word i := by
    simpa [Factorization.word, hi, h] using a.concat
  have eq := T.indecomposable _ _ (f.good i) a.valid he
  exact (List.cons.inj eq).1

private theorem At.head_nonempty (T : FiniteTheory N) {f : Factorization N w base}
    {p : ℕ} (a : At f p) : a.head ≠ [] :=
  T.nonempty _ a.valid.cons.1

private theorem At.head_le_original (T : FiniteTheory N)
    {f : Factorization N w base} {p : ℕ} (a : At f p)
    (h : a.tail = []) : a.head ≤ f.word a.index := by
  have ha : a.head = block w p (f.cut (a.index+1)-p) := by
    simpa [h] using a.concat
  by_cases he : p = f.cut a.index
  · rw [a.at_cut T he]
  · have hp : f.cut a.index < p := by have := a.lower; omega
    have e : f.word a.index = block w (f.cut a.index) (p-f.cut a.index) ++ a.head := by
      have hpos : f.cut a.index + (p-f.cut a.index) = p := by omega
      have hlen : f.cut (a.index+1) - f.cut a.index =
          (p-f.cut a.index) + (f.cut (a.index+1)-p) := by
        have := a.upper
        omega
      unfold Factorization.word
      rw [hlen, block_add, hpos, ha]
    have hn : block w (f.cut a.index) (p-f.cut a.index) ≠ [] := by
      intro hn
      have := congrArg List.length hn
      simp at this
      omega
    have hlt := T.suffix_lt _ _ hn a.valid.cons.1 (e ▸ f.good a.index)
    exact le_of_lt (e.symm ▸ hlt)

/-- Delete a nonempty Nyldon prefix of the current head. Full deletion gives a
weak increase, strict partial deletion gives a strict decrease. -/
private theorem At.advance (T : FiniteTheory N) {f : Factorization N w base}
    {p : ℕ} (a : At f p) {d : List α} (hd : N d) (hp : d <+: a.head) :
    ∃ b : At f (p+d.length),
      (d = a.head → d ≤ b.head) ∧ (d ≠ a.head → b.head < d) := by
  obtain ⟨r, hr'⟩ := hp
  have hr := hr'.symm
  have hl : d.length ≤ f.cut (a.index+1) - p := by
    have := a.head_length_le
    rw [hr, List.length_append] at this
    omega
  have hrem : r ++ a.tail.flatten =
      block w (p+d.length) (f.cut (a.index+1) - (p+d.length)) := by
    have he := a.concat
    rw [hr, List.append_assoc] at he
    have hlen : f.cut (a.index+1)-p =
        d.length + (f.cut (a.index+1)-(p+d.length)) := by omega
    rw [hlen, block_add] at he
    have hdb : d = block w p d.length := by
      have h := a.head_block
      have hp' : d <+: block w p a.head.length := by
        rw [← h]
        exact ⟨r, hr.symm⟩
      exact (List.prefix_of_prefix_length_le hp'
        (block_prefix w p _ _ (by rw [hr, List.length_append]; omega)) (by simp)).eq_of_length (by simp)
    rw [← hdb] at he
    exact List.append_cancel_left he
  by_cases hr0 : r = []
  · have he : d = a.head := by simpa [hr0] using hr.symm
    subst r
    cases ht : a.tail with
    | nil =>
      have hpos : p+d.length = f.cut (a.index+1) := by
        have hh := congrArg List.length hrem
        simp [ht] at hh
        have := a.upper
        omega
      let b : At f (p+d.length) := hpos.symm ▸ startAt f (a.index+1)
      refine ⟨b, ?_, fun h => (h he).elim⟩
      intro _
      have hb : b.head = f.word (a.index+1) := b.at_cut T hpos
      calc
        d = a.head := he
        _ ≤ f.word a.index := a.head_le_original T ht
        _ ≤ f.word (a.index+1) := f.sorted (Nat.le_succ _)
        _ = b.head := hb.symm
    | cons u us =>
      have hv := a.valid.cons.2.1
      rw [ht] at hv
      have hu := T.nonempty _ hv.cons.1
      have hpos : p+d.length < f.cut (a.index+1) := by
        have hh := congrArg List.length hrem
        simp [ht, List.length_append] at hh
        have hlen : 0 < u.length := List.length_pos_iff.mpr hu
        omega
      let b : At f (p+d.length) :=
        ⟨a.index, by have := a.lower; omega, hpos, u, us, hv, by simpa [ht] using hrem⟩
      refine ⟨b, ?_, fun h => (h he).elim⟩
      intro _
      exact he.symm ▸ a.valid.cons.2.2 u (by simp [ht])
  · obtain ⟨fs, hfs, hf⟩ := T.existsFactors r
    cases fs with
    | nil => simp at hf; exact (hr0 hf).elim
    | cons u us =>
      have hult : u < d := by
        by_contra h
        have hdu : d ≤ u := le_of_not_gt h
        have hc : Factors N (d :: u :: us) :=
          factors_cons hd hfs (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hdu
            · exact hdu.trans (hfs.cons.2.2 v hv))
        have eq := T.indecomposable _ _ a.valid.cons.1 hc (by simp [hf, hr])
        simp at eq
      have hv : Factors N ((u :: us) ++ a.tail) := by
        apply factors_append hfs a.valid.cons.2.1
        intro x hx y hy
        obtain ⟨q, s, hq, hs, hxs⟩ := bounded_by_suffix hfs hx
        have e : a.head = (d ++ q) ++ s := by rw [hr, ← hf, hq, List.append_assoc]
        have hn : d ++ q ≠ [] := by
          simp [T.nonempty _ hd]
        have hlt := T.suffix_lt _ _ hn hs (e ▸ a.valid.cons.1)
        exact hxs.trans ((le_of_lt (e.symm ▸ hlt)).trans (a.valid.cons.2.2 y hy))
      have hpos : p+d.length < f.cut (a.index+1) := by
        have hh := congrArg List.length hrem
        simp only [List.length_append, block_length] at hh
        have hh' : 0 < r.length := List.length_pos_iff.mpr hr0
        omega
      let b : At f (p+d.length) :=
        ⟨a.index, by have := a.lower; omega, hpos, u, us ++ a.tail, hv, by
          calc
            u ++ (us ++ a.tail).flatten = (u :: us).flatten ++ a.tail.flatten := by simp [List.flatten_append, List.append_assoc]
            _ = _ := by rw [hf, hrem]⟩
      refine ⟨b, ?_, fun _ => hult⟩
      intro he
      have hh := congrArg List.length hr
      rw [← he, List.length_append] at hh
      have hh' : 0 < r.length := List.length_pos_iff.mpr hr0
      omega


private theorem At.prefix_of_length_le {f g : Factorization N w base} {p : ℕ}
    (a : At f p) (b : At g p) (h : a.head.length ≤ b.head.length) :
    a.head <+: b.head := by
  rw [a.head_block, b.head_block]
  exact block_prefix w p _ _ h

private theorem At.prefix_of_lt {f g : Factorization N w base} {p : ℕ}
    (a : At f p) (b : At g p) (h : a.head < b.head) :
    a.head <+: b.head := by
  apply a.prefix_of_length_le b
  by_contra hn
  have hh := (b.prefix_of_length_le a (by omega)).le
  exact hh h

private theorem At.end_le_cut {f : Factorization N w base} {p : ℕ}
    (a : At f p) {i : ℕ} (h : p < f.cut i) :
    f.cut (a.index+1) ≤ f.cut i := by
  apply f.increasing.monotone
  by_contra hn
  have hh := f.increasing.monotone (show i ≤ a.index by omega)
  have := a.lower
  omega

/-- Two different heads at a common offset, each confined to an original factor. -/
private structure Divergence (f g : Factorization N w base) where
  pos : ℕ
  left : At f pos
  right : At g pos
  different : left.head ≠ right.head

private def Divergence.smaller {f g : Factorization N w base}
    (a : Divergence f g) : List α := min a.left.head a.right.head

private theorem Divergence.smaller_prefixes {f g : Factorization N w base}
    (a : Divergence f g) :
    a.smaller <+: a.left.head ∧ a.smaller <+: a.right.head := by
  rcases lt_or_gt_of_ne a.different with h | h
  · simp only [Divergence.smaller, min_eq_left h.le]
    exact ⟨List.prefix_refl _, a.left.prefix_of_lt a.right h⟩
  · simp only [Divergence.smaller, min_eq_right h.le]
    exact ⟨a.right.prefix_of_lt a.left h, List.prefix_refl _⟩

private theorem Divergence.smaller_good {f g : Factorization N w base}
    (a : Divergence f g) : N a.smaller := by
  rcases le_total a.left.head a.right.head with h | h
  · simpa [Divergence.smaller, min_eq_left h] using a.left.valid.cons.1
  · simpa [Divergence.smaller, min_eq_right h] using a.right.valid.cons.1

private theorem Divergence.next_exists (T : FiniteTheory N)
    {f g : Factorization N w base} (a : Divergence f g) :
    ∃ b : Divergence f g, b.pos = a.pos + a.smaller.length ∧ b.smaller < a.smaller := by
  have h := a.smaller_prefixes
  obtain ⟨l, hl, hl'⟩ := a.left.advance T a.smaller_good h.1
  obtain ⟨r, hr, hr'⟩ := a.right.advance T a.smaller_good h.2
  rcases lt_or_gt_of_ne a.different with hlt | hgt
  · have he : a.smaller = a.left.head := min_eq_left hlt.le
    have hn : a.smaller ≠ a.right.head := he.trans_ne a.different
    have hll := hl he
    have hrr := hr' hn
    let b : Divergence f g :=
      ⟨a.pos + a.smaller.length, l, r, ne_of_gt (lt_of_lt_of_le hrr hll)⟩
    exact ⟨b, rfl, lt_of_le_of_lt (min_le_right _ _) hrr⟩
  · have he : a.smaller = a.right.head := min_eq_right hgt.le
    have hn : a.smaller ≠ a.left.head := he.trans_ne a.different.symm
    have hrr := hr he
    have hll := hl' hn
    let b : Divergence f g :=
      ⟨a.pos + a.smaller.length, l, r, ne_of_lt (lt_of_lt_of_le hll hrr)⟩
    exact ⟨b, rfl, lt_of_le_of_lt (min_le_left _ _) hll⟩

private noncomputable def Divergence.next (T : FiniteTheory N)
    {f g : Factorization N w base} (a : Divergence f g) : Divergence f g :=
  (a.next_exists T).choose

private theorem Divergence.next_pos (T : FiniteTheory N)
    {f g : Factorization N w base} (a : Divergence f g) :
    (a.next T).pos = a.pos + a.smaller.length :=
  (a.next_exists T).choose_spec.1

private theorem Divergence.next_lt (T : FiniteTheory N)
    {f g : Factorization N w base} (a : Divergence f g) :
    (a.next T).smaller < a.smaller :=
  (a.next_exists T).choose_spec.2

/-- No step crosses a later original boundary of either factorization. -/
private theorem Divergence.next_le_cut (T : FiniteTheory N)
    {f g : Factorization N w base} (a : Divergence f g) :
    (∀ i, a.pos < f.cut i → (a.next T).pos ≤ f.cut i) ∧
    (∀ i, a.pos < g.cut i → (a.next T).pos ≤ g.cut i) := by
  constructor
  · intro i h
    have hle := a.smaller_prefixes.1.length_le
    have hl := a.left.head_length_le
    have hh := a.left.end_le_cut h
    rw [a.next_pos T]
    omega
  · intro i h
    have hle := a.smaller_prefixes.2.length_le
    have hl := a.right.head_length_le
    have hh := a.right.end_le_cut h
    rw [a.next_pos T]
    omega

/-- An extension of a word shorter in lexicographic order stays shorter
when its length already covers the comparison word. -/
private theorem append_lt_of_length_le {d x : List α} (h : d < x)
    (hlen : x.length ≤ d.length) (s : List α) : d ++ s < x := by
  change List.Lex (· < ·) d x at h
  change List.Lex (· < ·) (d ++ s) x
  induction h with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons h ih =>
    exact List.Lex.cons (ih (by simpa using hlen))

private theorem short_of_prefix {d x y : List α} (hd : d < x)
    (hx : x ≤ y) (hp : d <+: y) : d.length < x.length := by
  by_contra hn
  obtain ⟨s, hs⟩ := hp
  have h := append_lt_of_length_le hd (by omega) s
  exact (not_lt_of_ge hx) (hs ▸ h)

/-- A strictly increasing sequence of positions that cannot cross a cut
without landing on it must visit every later cut. -/
private theorem hits_cut {p : ℕ → ℕ} (hp : StrictMono p) (c : ℕ)
    (hc : p 0 < c) (hn : ∀ n, p n < c → p (n+1) ≤ c) :
    ∃ n, p n = c := by
  have unbounded : ∀ n, n ≤ p n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have := hp (Nat.lt_succ_self n)
      simp only [Nat.succ_eq_add_one] at *
      omega
  by_contra h
  have all : ∀ n, p n < c := by
    intro n
    induction n with
    | zero => exact hc
    | succ n ih =>
      have := hn n ih
      have hne : p (n+1) ≠ c := fun e => h ⟨n+1, e⟩
      omega
  have := unbounded c
  have := all c
  omega

private theorem impossible_descent [Finite α] (T : FiniteTheory N)
    {f g : Factorization N w base} (a : Divergence f g)
    (i : ℕ) (hpos : a.pos = f.cut i) (hsmall : a.smaller = f.word i) : False := by
  let seq : ℕ → Divergence f g := Nat.rec a (fun _ b => b.next T)
  have seq_zero : seq 0 = a := rfl
  have seq_succ (n : ℕ) : seq (n+1) = (seq n).next T := rfl
  have positions : StrictMono (fun n => (seq n).pos) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [seq_succ, Divergence.next_pos]
    have hgood := (seq n).smaller_good
    have hn := List.length_pos_iff.mpr (T.nonempty _ hgood)
    omega
  have descent : StrictAnti (fun n => (seq n).smaller) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    rw [seq_succ]
    exact (seq n).next_lt T
  have hit (k : ℕ) : ∃ n, (seq n).pos = f.cut (i+1+k) := by
    apply hits_cut positions
    · rw [seq_zero, hpos]
      apply f.increasing
      omega
    · intro n hn
      rw [seq_succ]
      exact ((seq n).next_le_cut T).1 _ hn
  let index (k : ℕ) := (hit k).choose
  have index_pos (k : ℕ) : (seq (index k)).pos = f.cut (i+1+k) := (hit k).choose_spec
  have index_inj : Function.Injective index := by
    intro j k h
    have hh := index_pos j
    rw [h, index_pos] at hh
    have e := f.increasing.injective hh
    omega
  let d (k : ℕ) := (seq (index k)).smaller
  have d_inj : Function.Injective d := descent.injective.comp index_inj
  have short (k : ℕ) : (d k).length < a.smaller.length := by
    have hidx : 0 < index k := by
      by_contra hn
      have he : index k = 0 := by omega
      have hh := index_pos k
      rw [he, seq_zero, hpos] at hh
      have := f.increasing.injective hh
      omega
    have hlt : d k < a.smaller := by simpa [d, seq_zero] using descent hidx
    have hp := (seq (index k)).smaller_prefixes.1
    rw [(seq (index k)).left.at_cut T (index_pos k)] at hp
    apply short_of_prefix hlt _ hp
    rw [hsmall]
    exact f.sorted (by omega)
  let encode (k : ℕ) : Σ n : Fin a.smaller.length, Fin n.val → α :=
    ⟨⟨(d k).length, short k⟩, fun j => (d k)[j.val]⟩
  have enc_inj : Function.Injective encode := by
    intro j k h
    apply d_inj
    have hh := congrArg (fun z : Σ n : Fin a.smaller.length, Fin n.val → α =>
      List.ofFn z.2) h
    simpa [encode, List.ofFn_getElem] using hh
  exact (not_injective_infinite_finite encode) enc_inj

private theorem heads_equal_at_shared_cut [Finite α] (T : FiniteTheory N)
    (f g : Factorization N w base) (i j : ℕ) (h : f.cut i = g.cut j) :
    f.word i = g.word j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · let l := startAt f i
    let r : At g (f.cut i) := h.symm ▸ startAt g j
    have hl : l.head = f.word i := rfl
    have hr : r.head = g.word j := r.at_cut T h
    let a : Divergence f g := ⟨f.cut i, l, r, by rw [hl, hr]; exact hn⟩
    exact impossible_descent T a i rfl (by
      change min l.head r.head = f.word i
      rw [hl, hr, min_eq_left hlt.le])
  · let l := startAt g j
    let r : At f (g.cut j) := h ▸ startAt f i
    have hl : l.head = g.word j := rfl
    have hr : r.head = f.word i := r.at_cut T h.symm
    let a : Divergence g f := ⟨g.cut j, l, r, by rw [hl, hr]; exact Ne.symm hn⟩
    exact impossible_descent T a j rfl (by
      change min l.head r.head = g.word j
      rw [hl, hr, min_eq_left hgt.le])

/-- Infinite nondecreasing factorizations into nonempty finite words are unique
under the three finite Nyldon factorization laws and finite alphabet. -/
private theorem uniqueness [Finite α] (T : FiniteTheory N)
    (f g : Factorization N w base) : f.cut = g.cut := by
  funext i
  induction i with
  | zero => exact f.first.trans g.first.symm
  | succ i ih =>
    have hh := heads_equal_at_shared_cut T f g i i ih
    have he := congrArg List.length hh
    simp only [Factorization.word, block_length] at he
    have hf := f.increasing (Nat.lt_succ_self i)
    have hg := g.increasing (Nat.lt_succ_self i)
    simp only [Nat.succ_eq_add_one] at *
    omega


/-- CPS Definition 4. The recursive calls are restricted to strictly shorter
words, and the empty word is excluded. -/
def IsNyldon (v : List α) : Prop :=
  v ≠ [] ∧ ¬ ∃ fs : List (List α), fs.flatten = v ∧ fs.Pairwise (· ≤ ·) ∧
    ∀ x ∈ fs, ∃ _h : x.length < v.length, IsNyldon x
termination_by v.length
decreasing_by exact _h

private theorem nyldon_nonempty {v : List α} (hv : IsNyldon v) : v ≠ [] := by
  rw [IsNyldon] at hv
  exact hv.1

private theorem nyldon_existsFactors (v : List α) :
    ∃ fs, Factors IsNyldon fs ∧ fs.flatten = v := by
  classical
  by_cases he : v = []
  · exact ⟨[], ⟨by simp, by simp⟩, by simp [he]⟩
  by_cases hv : IsNyldon v
  · exact ⟨[v], factors_cons hv ⟨by simp, by simp⟩ (by simp), by simp⟩
  · rw [IsNyldon] at hv
    push Not at hv
    obtain ⟨fs, hf, hs, hn⟩ := hv he
    exact ⟨fs, ⟨fun u hu => (hn u hu).choose_spec, hs⟩, hf⟩

omit [LinearOrder α] in
private theorem length_le_flatten {fs : List (List α)} {v : List α} (hv : v ∈ fs) :
    v.length ≤ fs.flatten.length := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hv
  simp [List.flatten_append, List.length_append]
  omega

omit [LinearOrder α] in
private theorem length_lt_flatten_of_two {fs : List (List α)}
    (hn : ∀ v ∈ fs, v ≠ []) (hlen : 2 ≤ fs.length)
    {v : List α} (hv : v ∈ fs) : v.length < fs.flatten.length := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hv
  have hlen' : 1 ≤ as.length + bs.length := by
    simp at hlen
    omega
  have pos : 0 < as.flatten.length + bs.flatten.length := by
    cases as with
    | nil =>
      cases bs with
      | nil => simp at hlen'
      | cons b bs =>
        have hb := List.length_pos_iff.mpr (hn b (by simp))
        simp [List.length_append]
        omega
    | cons a as =>
      have ha := List.length_pos_iff.mpr (hn a (by simp))
      simp [List.length_append]
      omega
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  omega

private theorem nyldon_indecomposable (v : List α) (fs : List (List α))
    (hv : IsNyldon v) (hf : Factors IsNyldon fs) (he : fs.flatten = v) : fs = [v] := by
  cases fs with
  | nil => simp at he; exact (nyldon_nonempty hv he).elim
  | cons x xs =>
    cases xs with
    | nil => simpa using he
    | cons y ys =>
      exfalso
      rw [IsNyldon] at hv
      apply hv.2
      refine ⟨x :: y :: ys, he, hf.2, ?_⟩
      intro z hz
      have hl := length_lt_flatten_of_two (fun u hu => nyldon_nonempty (hf.1 u hu))
        (by simp : 2 ≤ (x :: y :: ys).length) hz
      rw [he] at hl
      exact ⟨hl, hf.1 z hz⟩


private theorem prefix_le {u v : List α} (h : u <+: v) : u ≤ v :=
  le_of_not_gt (fun hh => h.le hh)

private theorem suffix_le_of_bound {v : List α}
    (bound : ∀ q r, q ≠ [] → IsNyldon r → q ++ r = v → r < v)
    {q r : List α} (hr : IsNyldon r) (he : q ++ r = v) : r ≤ v := by
  by_cases hq : q = []
  · simpa [hq] using he.le
  · exact (bound q r hq hr he).le

/-- In a finite sorted factorization, a Nyldon suffix lies in the last factor
if the proper-suffix theorem is already known for every factor. -/
private theorem nyldon_suffix_inside_last {fs : List (List α)} {p s : List α}
    (hf : Factors IsNyldon fs) (he : fs.flatten = p ++ s) (hs : IsNyldon s)
    (bound : ∀ v ∈ fs, ∀ q r, q ≠ [] → IsNyldon r → q ++ r = v → r < v) :
    ∃ ps v q, fs = ps ++ [v] ∧ v = q ++ s := by
  induction fs generalizing p with
  | nil =>
    simp at he
    exact (nyldon_nonempty hs he.2).elim
  | cons a as ih =>
    have h : a ++ as.flatten = p ++ s := he
    have ha : a <+: a ++ as.flatten := List.prefix_append _ _
    have hp : p <+: a ++ as.flatten := ⟨s, h.symm⟩
    by_cases hlen : a.length ≤ p.length
    · obtain ⟨q, hq⟩ := List.prefix_of_prefix_length_le ha hp hlen
      have hh : as.flatten = q ++ s := by
        rw [← hq, List.append_assoc] at h
        exact List.append_cancel_left h
      obtain ⟨ps, v, t, heq, hv⟩ := ih hf.cons.2.1 hh
        (fun v hv => bound v (by simp [hv]))
      exact ⟨a :: ps, v, t, by simp [heq], hv⟩
    · have hlen' : p.length ≤ a.length := by omega
      obtain ⟨r, hr⟩ := List.prefix_of_prefix_length_le hp ha hlen'
      have hrne : r ≠ [] := by
        intro hr0
        have := congrArg List.length hr
        simp [hr0] at this
        omega
      have hrem : s = r ++ as.flatten := by
        rw [← hr, List.append_assoc] at h
        exact (List.append_cancel_left h).symm
      obtain ⟨rs, hrs, hrflat⟩ := nyldon_existsFactors r
      have hsorted : Factors IsNyldon (rs ++ as) := by
        apply factors_append hrs hf.cons.2.1
        intro x hx y hy
        obtain ⟨q, t, ht, hnt, hxt⟩ := bounded_by_suffix hrs hx
        have hq : (p ++ q) ++ t = a := by rw [List.append_assoc, ← ht, hrflat, hr]
        have hta := suffix_le_of_bound (bound a (by simp)) hnt hq
        exact hxt.trans (hta.trans (hf.cons.2.2 y hy))
      have hflat : (rs ++ as).flatten = s := by rw [List.flatten_append, hrflat, ← hrem]
      have hsingle := nyldon_indecomposable _ _ hs hsorted hflat
      have hrsne : rs ≠ [] := by
        intro hn
        simp [hn] at hrflat
        exact hrne hrflat
      have has : as = [] := by
        have hl := congrArg List.length hsingle
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        have hn := List.length_pos_iff.mpr hrsne
        exact List.length_eq_zero_iff.mp (by omega)
      exact ⟨[], a, p, by simp [has], by simpa [has, hrem] using hr.symm⟩

/-- CPS Theorem 13, by induction on word length and minimal prefix length
among counterexamples. -/
private theorem nyldon_suffix_lt (p s : List α)
    (hp : p ≠ []) (hs : IsNyldon s) (hw : IsNyldon (p ++ s)) : s < p ++ s := by
  classical
  let P (n : ℕ) := ∀ w : List α, w.length = n → IsNyldon w →
    ∀ p s, p ≠ [] → IsNyldon s → p ++ s = w → s < w
  have all (n : ℕ) : P n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen hw p s hp hs he
      by_contra hbad
      let Bad (m : ℕ) := ∃ u v : List α, u.length = m ∧ u ≠ [] ∧
        IsNyldon v ∧ u ++ v = w ∧ w ≤ v
      have hex : ∃ m, Bad m := ⟨p.length, p, s, rfl, hp, hs, he, le_of_not_gt hbad⟩
      obtain ⟨u, v, hu, hune, hv, huv, hbad'⟩ := Nat.find_spec hex
      have hmin (x y : List α) (hx : x ≠ []) (hy : IsNyldon y)
          (hxy : x ++ y = w) (hwy : w ≤ y) : u.length ≤ x.length := by
        rw [hu]
        exact Nat.find_min' hex ⟨x, y, rfl, hx, hy, hxy, hwy⟩
      obtain ⟨fs, hfs, hflat⟩ := nyldon_existsFactors u
      have hfsne : fs ≠ [] := by
        intro h
        simp [h] at hflat
        exact hune hflat
      obtain ⟨ps, t, rfl⟩ : ∃ ps t, fs = ps ++ [t] :=
        ⟨fs.dropLast, fs.getLast hfsne, (List.dropLast_append_getLast hfsne).symm⟩
      have ht : IsNyldon t := hfs.1 t (by simp)
      have hps : Factors IsNyldon ps := ⟨fun x hx => hfs.1 x (by simp [hx]),
        (List.pairwise_append.mp hfs.2).1⟩
      have hpt : ∀ x ∈ ps, x ≤ t := by
        intro x hx
        exact (List.pairwise_append.mp hfs.2).2.2 x hx t (by simp)
      have hu' : u = ps.flatten ++ t := by simpa using hflat.symm
      have hpre : t ≤ v → False := by
        intro htv
        have hfac : Factors IsNyldon ((ps ++ [t]) ++ [v]) := by
          apply factors_append hfs (factors_cons hv ⟨by simp, by simp⟩ (by simp))
          intro x hx y hy
          have hy' : y = v := by simpa using hy
          obtain hxp | hxt := List.mem_append.mp hx
          · exact hy'.symm ▸ (hpt x hxp).trans htv
          · have : x = t := by simpa using hxt
            simpa [this, hy'] using htv
        have hh : ((ps ++ [t]) ++ [v]).flatten = w := by
          rw [List.flatten_append, hflat]
          simpa using huv
        have eq := nyldon_indecomposable _ _ hw hfac hh
        have e := congrArg List.length eq
        simp at e
      have htv : v < t := lt_of_not_ge hpre
      have hpsne : ps ≠ [] := by
        intro h
        have hut : t = u := by simpa [h] using hflat
        have hup : u ≤ w := prefix_le ⟨v, huv⟩
        exact (not_lt_of_ge (hup.trans hbad')) (hut ▸ htv)
      have hpsflat : ps.flatten ≠ [] := by
        cases ps with
        | nil => exact (hpsne rfl).elim
        | cons a as =>
          have ha := nyldon_nonempty (hps.1 a (by simp))
          intro he
          have hh : a ++ as.flatten = [] := he
          exact ha (List.append_eq_nil_iff.mp hh).1
      have hwhole : w = ps.flatten ++ (t ++ v) := by
        rw [← huv, hu', List.append_assoc]
      have hshort : (t ++ v).length < n := by
        have hlen' := congrArg List.length hwhole
        simp only [List.length_append] at hlen'
        have hpos := List.length_pos_iff.mpr hpsflat
        simp only [List.length_append]
        omega
      obtain ⟨gs, hgs, hgflat⟩ := nyldon_existsFactors (t ++ v)
      have bounds : ∀ x ∈ gs, ∀ q r, q ≠ [] → IsNyldon r → q ++ r = x → r < x := by
        intro x hx q r hq hr he
        have hl := length_le_flatten hx
        rw [hgflat] at hl
        have hlt : x.length < n := by omega
        exact ih x.length hlt x rfl (hgs.1 x hx) q r hq hr he
      obtain ⟨ls, z, q, hgsplit, hz⟩ := nyldon_suffix_inside_last hgs hgflat hv bounds
      have hnz : IsNyldon z := hgs.1 z (by simp [hgsplit])
      by_cases hq : q = []
      · have hzv : z = v := by simpa [hq] using hz
        have hlt : ls.flatten = t := by
          rw [hgsplit, List.flatten_append, hzv] at hgflat
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hgflat
          exact List.append_cancel_right hgflat
        have hls : Factors IsNyldon ls := by
          rw [hgsplit] at hgs
          exact ⟨fun x hx => hgs.1 _ (by simp [hx]), (List.pairwise_append.mp hgs.2).1⟩
        have hls' := nyldon_indecomposable _ _ ht hls hlt
        rw [hgsplit, hls', hzv] at hgs
        exact (not_le_of_gt htv) (hgs.cons.2.2 _ (by simp))
      · have hvz := bounds z (by simp [hgsplit]) q v hq hv hz.symm
        have hnew : (ps.flatten ++ ls.flatten) ++ z = w := by
          rw [List.append_assoc, hwhole, ← hgflat, hgsplit, List.flatten_append]
          simp
        have hnewne : ps.flatten ++ ls.flatten ≠ [] := by simp [hpsflat]
        have hmin' := hmin _ _ hnewne hnz hnew (hbad'.trans hvz.le)
        have e1 := congrArg List.length huv
        have e2 := congrArg List.length hnew
        have e3 := congrArg List.length hz
        simp only [List.length_append] at e1 e2 e3 hmin'
        have hqpos := List.length_pos_iff.mpr hq
        omega
  exact all (p ++ s).length (p ++ s) rfl hw p s hp hs rfl

private theorem nyldonTheory : FiniteTheory (IsNyldon : List α → Prop) :=
  ⟨fun _ h => nyldon_nonempty h, nyldon_existsFactors, nyldon_indecomposable, nyldon_suffix_lt⟩

/-- Over a finite ordered alphabet, two type-(1) factorizations of any
infinite word at any common offset have identical boundaries. -/
private theorem nyldon_uniqueness [Finite α]
    {w : ℕ → α} {base : ℕ}
    (f g : Factorization IsNyldon w base) : f.cut = g.cut :=
  uniqueness nyldonTheory f g


/-- Cumulative letter positions of a sequence of finite words at an arbitrary
initial offset. -/
def cuts (base : ℕ) (f : ℕ → List α) : ℕ → ℕ
  | 0 => base
  | n+1 => cuts base f n + (f n).length

omit [LinearOrder α] in
private theorem cuts_ge_base (base : ℕ) (f : ℕ → List α) (n : ℕ) :
    base ≤ cuts base f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [cuts]; omega

/-- Type (1): an infinite nondecreasing sequence of finite Nyldon words.
Every finite concatenation is the corresponding prefix of the word at
the chosen offset. The Nyldon predicate excludes empty factors. -/
def TypeOne (w : ℕ → α) (base : ℕ) (f : ℕ → List α) : Prop :=
  (∀ i, IsNyldon (f i)) ∧
  (∀ i, f i ≤ f (i+1)) ∧
  (∀ n, (List.ofFn fun i : Fin n => f i.val).flatten =
    block w base (cuts base f n - base))

private theorem typeOne_letter_block {w : ℕ → α} {base : ℕ}
    {f : ℕ → List α} (hf : TypeOne w base f) (n : ℕ) :
    f n = block w (cuts base f n) (f n).length := by
  have h := hf.2.2 (n+1)
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append] at h
  simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h
  rw [hf.2.2 n, cuts] at h
  have hb := cuts_ge_base base f n
  have hl : cuts base f n + (f n).length - base =
      (cuts base f n - base) + (f n).length := by omega
  rw [hl, block_add, Nat.add_sub_of_le hb] at h
  exact List.append_cancel_left h

private def typeOneFactorization {w : ℕ → α} {base : ℕ}
    {f : ℕ → List α} (hf : TypeOne w base f) : Factorization IsNyldon w base where
  cut := cuts base f
  first := rfl
  increasing := strictMono_nat_of_lt_succ (fun i => by
    rw [cuts]
    have := List.length_pos_iff.mpr (nyldon_nonempty (hf.1 i))
    omega)
  good := fun i => by
    rw [cuts, Nat.add_sub_cancel_left, ← typeOne_letter_block hf i]
    exact hf.1 i
  sorted := by
    apply monotone_nat_of_le_succ
    intro i
    have hword (j : ℕ) : block w (cuts base f j)
        (cuts base f (j+1) - cuts base f j) = f j := by
      rw [cuts, Nat.add_sub_cancel_left, ← typeOne_letter_block hf j]
    rw [hword i, hword (i+1)]
    exact hf.2.1 i

/-- At most one infinite nondecreasing factorization into nonempty finite
Nyldon words exists over any finite totally ordered alphabet. -/
theorem typeOne_unique [Finite α] {w : ℕ → α} {base : ℕ}
    {f g : ℕ → List α} (hf : TypeOne w base f) (hg : TypeOne w base g) :
    f = g := by
  have h := nyldon_uniqueness (typeOneFactorization hf) (typeOneFactorization hg)
  change cuts base f = cuts base g at h
  funext i
  have h0 := congrFun h i
  have h1 := congrFun h (i+1)
  rw [cuts, cuts] at h1
  have hl : (f i).length = (g i).length := by omega
  rw [typeOne_letter_block hf i, typeOne_letter_block hg i, h0, hl]

end D5.S1.Words.Nyldon.InfiniteUniqueness
