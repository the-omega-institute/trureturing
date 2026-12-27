/- GID: D5/S1/Dynamics/Symbolic/SkewProductOrbits
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/SkewProductOrbits
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Orbits in a finite set driven by a bi-infinite sequence of maps: count, uniqueness. -/

import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic

/-!
# Orbits of a skew product over the full shift

A family of maps `g : B → A → A` on a finite set `A`, indexed by letters `c ∈ B`, and a
bi-infinite letter sequence `b : ℤ → B` define the orbits `y : ℤ → A` with
`y_{k+1} = g_{b_k}(y_k)` for all `k`.

* `exists_biinfinite`: a relation that can be continued forwards and backwards inside a family of
  sets has a bi-infinite path through every point.
* `ncard_orbits`: the orbits over `b` are finite in number, and their number is the largest size
  `max_k |E_k(b)|` of the sets `E_k(b) = ⋂_n g_{b_{k-1}} ∘ ⋯ ∘ g_{b_{k-n}}(A)`. It lies between
  the least image size `r` of a composite of the maps and `|A|`; it equals `r` iff words of image
  size `r` occur arbitrarily far in the past, and it equals `|A|` iff all maps `g_{b_k}` are
  bijective below some index.
* `forall_subsingleton_orbits_iff`: every sequence has at most one orbit iff every composite of
  `n` maps is constant, for any `n ≥ |A| - 1`; then `y_k` is a function of `b_{k-|A|+1}, …,
  b_{k-1}`.
-/

set_option autoImplicit false

namespace D5.S1.Dynamics.Symbolic.SkewProductOrbits

open Set

variable {A B : Type*}

/-- The composite `g_{uₙ} ∘ ⋯ ∘ g_{u₁}` attached to a word `u = [u₁, …, uₙ]`; the first letter
acts first. -/
def wordMap (g : B → A → A) (u : List B) (a : A) : A := u.foldl (fun x b => g b x) a

/-- The word `b_l, b_{l+1}, …, b_{l+n-1}`. -/
def block (b : ℤ → B) (l : ℤ) (n : ℕ) : List B := List.ofFn fun i : Fin n => b (l + (i : ℕ))

/-- The bi-infinite orbits `y_{k+1} = g_{b_k}(y_k)` over a letter sequence `b`. -/
def orbits (g : B → A → A) (b : ℤ → B) : Set (ℤ → A) := {y | ∀ k, y (k + 1) = g (b k) (y k)}

/-- `E_k(b)`: the intersection over `n` of the images of `g_{b_{k-1}} ∘ ⋯ ∘ g_{b_{k-n}}`. The
term `n = 0` is the whole alphabet and does not change the intersection. -/
def pastImage (g : B → A → A) (b : ℤ → B) (k : ℤ) : Set A :=
  ⋂ n : ℕ, range (wordMap g (block b (k - n) n))

/-- The least number of values of a composite of the maps `g_b`. -/
noncomputable def minRank (g : B → A → A) : ℕ :=
  sInf (range fun u : List B => (range (wordMap g u)).ncard)

variable {g : B → A → A} {b : ℤ → B}

@[simp] private theorem length_block (l : ℤ) (n : ℕ) : (block b l n).length = n := by
  simp [block]

private theorem wordMap_append (u v : List B) (a : A) :
    wordMap g (u ++ v) a = wordMap g v (wordMap g u a) := by simp [wordMap]

private theorem block_add (l : ℤ) (m n : ℕ) :
    block b l (m + n) = block b l m ++ block b (l + m) n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [block, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · rfl
    · congr 1; push_cast [Nat.cast_sub (not_lt.1 h)]; ring

private theorem wordMap_block_succ (l : ℤ) (n : ℕ) (a : A) :
    wordMap g (block b l (n + 1)) a = g (b (l + n)) (wordMap g (block b l n) a) := by
  rw [block_add, wordMap_append]
  simp [block, wordMap]

private theorem orbit_block {y : ℤ → A} (hy : y ∈ orbits g b) (l : ℤ) (n : ℕ) :
    y (l + n) = wordMap g (block b l n) (y l) := by
  induction n with
  | zero => simp [block, wordMap]
  | succ n ih =>
    rw [wordMap_block_succ, ← ih, ← hy (l + n)]
    congr 1; push_cast; ring

/-- **Bi-infinite paths.** If a relation `r k` can be continued from every point of `S k` to a point
of `S (k + 1)`, and back from every point of `S (k + 1)` to a point of `S k`, then every point of
`S k₀` lies on a bi-infinite path `y` with `y k ∈ S k` and `r k (y k) (y (k + 1))` for all `k`. -/
theorem exists_biinfinite {S : ℤ → Set A} {r : ℤ → A → A → Prop}
    (up : ∀ k, ∀ a ∈ S k, ∃ a' ∈ S (k + 1), r k a a')
    (down : ∀ k, ∀ a' ∈ S (k + 1), ∃ a ∈ S k, r k a a') (k₀ : ℤ) {a : A} (ha : a ∈ S k₀) :
    ∃ y : ℤ → A, y k₀ = a ∧ ∀ k, y k ∈ S k ∧ r k (y k) (y (k + 1)) := by
  choose! u hu hur using up
  choose! d hd hdr using down
  let p : ℕ → A := fun n => Nat.rec a (fun n x => u (k₀ + n) x) n
  let m : ℕ → A := fun n => Nat.rec a (fun n x => d (k₀ - n - 1) x) n
  have p_succ : ∀ n : ℕ, p (n + 1) = u (k₀ + n) (p n) := fun _ => rfl
  have m_succ : ∀ n : ℕ, m (n + 1) = d (k₀ - n - 1) (m n) := fun _ => rfl
  have hp : ∀ n : ℕ, p n ∈ S (k₀ + n) := by
    intro n
    induction n with
    | zero => simpa [p] using ha
    | succ n ih =>
      rw [p_succ]
      have := hu _ _ ih
      rwa [show k₀ + ((n + 1 : ℕ) : ℤ) = k₀ + n + 1 by push_cast; ring]
  have hm : ∀ n : ℕ, m n ∈ S (k₀ - n) := by
    intro n
    induction n with
    | zero => simpa [m] using ha
    | succ n ih =>
      rw [m_succ]
      rw [show k₀ - ((n + 1 : ℕ) : ℤ) = k₀ - n - 1 by push_cast; ring]
      exact hd _ _ (by simpa using ih)
  let y : ℤ → A := fun k => if k₀ ≤ k then p (k - k₀).toNat else m (k₀ - k).toNat
  have hyp : ∀ n : ℕ, y (k₀ + n) = p n := by
    intro n; simp [y]
  have hym : ∀ n : ℕ, y (k₀ - n) = m n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [y, p, m]
    · have : ¬ k₀ ≤ k₀ - n := by omega
      simp only [y, ite_eq_right this]
      congr 1; omega
  refine ⟨y, by simpa [p] using hyp 0, fun k => ?_⟩
  rcases le_or_gt k₀ k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.le.dest hk
    rw [hyp, show k₀ + (n : ℤ) + 1 = k₀ + ((n + 1 : ℕ) : ℤ) by push_cast; ring, hyp, p_succ]
    exact ⟨hp n, hur _ _ (hp n)⟩
  · obtain ⟨n, hn⟩ := Int.le.dest (show k + 1 ≤ k₀ by omega)
    obtain rfl : k = k₀ - ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [show k₀ - ((n + 1 : ℕ) : ℤ) + 1 = k₀ - (n : ℤ) by push_cast; ring, hym, hym]
    refine ⟨hm _, ?_⟩
    rw [m_succ, show k₀ - ((n + 1 : ℕ) : ℤ) = k₀ - n - 1 by push_cast; ring]
    exact hdr _ _ (by simpa using hm n)

private theorem range_block_anti (k : ℤ) :
    Antitone fun n : ℕ => range (wordMap g (block b (k - n) n)) := by
  apply antitone_nat_of_succ_le
  rintro n _ ⟨a, rfl⟩
  refine ⟨wordMap g (block b (k - ((n + 1 : ℕ) : ℤ)) 1) a, ?_⟩
  have := block_add (b := b) (k - ((n + 1 : ℕ) : ℤ)) 1 n
  rw [show k - ((n + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = k - n by push_cast; ring] at this
  rw [← wordMap_append, ← this, add_comm 1 n]

private theorem pastImage_subset (k : ℤ) (n : ℕ) :
    pastImage g b k ⊆ range (wordMap g (block b (k - n) n)) := iInter_subset _ n

private theorem exists_pastImage_eq [Finite A] (k : ℤ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, pastImage g b k = range (wordMap g (block b (k - n) n)) := by
  obtain ⟨n₀, h⟩ := WellFoundedLT.antitone_chain_condition (range_block_anti (g := g) (b := b) k)
  have key : pastImage g b k = range (wordMap g (block b (k - n₀) n₀)) := by
    refine (pastImage_subset k n₀).antisymm (subset_iInter fun n => ?_)
    rcases le_total n₀ n with hn | hn
    · exact (h n hn).le
    · exact range_block_anti k hn
  exact ⟨n₀, fun n hn => key.trans (h n hn)⟩

private theorem pastImage_succ [Finite A] (k : ℤ) :
    pastImage g b (k + 1) = g (b k) '' pastImage g b k := by
  obtain ⟨n₀, h₀⟩ := exists_pastImage_eq (g := g) (b := b) k
  obtain ⟨n₁, h₁⟩ := exists_pastImage_eq (g := g) (b := b) (k + 1)
  rw [h₀ (max n₀ n₁) (le_max_left _ _), h₁ (max n₀ n₁ + 1) (by omega), ← range_comp]
  congr 1
  funext a
  rw [show k + 1 - ((max n₀ n₁ + 1 : ℕ) : ℤ) = k - ((max n₀ n₁ : ℕ) : ℤ) by push_cast; ring,
    wordMap_block_succ, sub_add_cancel]
  rfl

private theorem pastImage_nonempty [Finite A] [Nonempty A] (k : ℤ) :
    (pastImage g b k).Nonempty := by
  obtain ⟨n₀, h₀⟩ := exists_pastImage_eq (g := g) (b := b) k
  rw [h₀ n₀ le_rfl]
  exact range_nonempty _

private theorem pastImage_eq_image_orbits [Finite A] (g : B → A → A) (b : ℤ → B) (k : ℤ) :
    pastImage g b k = (fun y => y k) '' orbits g b := by
  apply Subset.antisymm
  · intro a ha
    obtain ⟨y, hy, h⟩ := exists_biinfinite (S := pastImage g b) (r := fun k a a' => a' = g (b k) a)
      (fun k a ha => ⟨_, by rw [pastImage_succ]; exact mem_image_of_mem _ ha, rfl⟩)
      (fun k a' ha' => by
        rw [pastImage_succ] at ha'
        obtain ⟨a, ha, rfl⟩ := ha'
        exact ⟨a, ha, rfl⟩) k ha
    exact ⟨y, fun k => (h k).2, hy⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine mem_iInter.2 fun n => ⟨y (k - n), ?_⟩
    rw [← orbit_block hy, sub_add_cancel]

private theorem orbits_eq_of_le {y y' : ℤ → A} (hy : y ∈ orbits g b) (hy' : y' ∈ orbits g b)
    {k : ℤ} (h : y k = y' k) {j : ℤ} (hj : k ≤ j) : y j = y' j := by
  obtain ⟨n, rfl⟩ := Int.le.dest hj
  rw [orbit_block hy, orbit_block hy', h]

private theorem ncard_pastImage_anti [Finite A] (g : B → A → A) (b : ℤ → B) :
    Antitone fun k : ℤ => (pastImage g b k).ncard := by
  apply antitone_int_of_succ_le
  intro k
  simp only [pastImage_succ]
  exact ncard_image_le (toFinite _)

private theorem exists_max_pastImage [Finite A] (g : B → A → A) (b : ℤ → B) :
    ∃ k₀ : ℤ, (∀ k : ℤ, (pastImage g b k).ncard ≤ (pastImage g b k₀).ncard) ∧
      InjOn (fun y : ℤ → A => y k₀) (orbits g b) := by
  have anti := ncard_pastImage_anti g b
  have bdd : BddAbove (range fun k : ℤ => (pastImage g b k).ncard) :=
    ⟨(univ : Set A).ncard, by rintro _ ⟨k, rfl⟩; exact ncard_le_ncard (subset_univ _)⟩
  obtain ⟨k₀, hk₀⟩ := Nat.sSup_mem (range_nonempty _) bdd
  have hmax : ∀ k : ℤ, (pastImage g b k).ncard ≤ (pastImage g b k₀).ncard := by
    intro k
    have := le_csSup bdd (mem_range_self k)
    rw [← hk₀] at this
    exact this
  refine ⟨k₀, hmax, fun y hy y' hy' h => funext fun j => ?_⟩
  rcases le_total k₀ j with hj | hj
  · exact orbits_eq_of_le hy hy' h hj
  · obtain ⟨n, hn⟩ := Int.le.dest hj
    obtain rfl : j = k₀ - n := by omega
    clear hj hn
    induction n with
    | zero => simpa using h
    | succ n ih =>
      set k : ℤ := k₀ - ((n + 1 : ℕ) : ℤ) with hk
      have hk1 : k + 1 = k₀ - n := by rw [hk]; push_cast; ring
      have hinj : InjOn (g (b k)) (pastImage g b k) := by
        apply injOn_of_ncard_image_eq _ (toFinite _)
        rw [← pastImage_succ]
        exact (anti (by omega : k ≤ k + 1)).antisymm ((hmax k).trans (anti (by omega)))
      apply hinj
      · rw [pastImage_eq_image_orbits]; exact mem_image_of_mem _ hy
      · rw [pastImage_eq_image_orbits]; exact mem_image_of_mem _ hy'
      · rw [← hy k, ← hy' k, hk1]; exact ih

private theorem finite_orbits [Finite A] (g : B → A → A) (b : ℤ → B) : (orbits g b).Finite := by
  obtain ⟨k₀, -, h⟩ := exists_max_pastImage g b
  exact Finite.of_finite_image (toFinite _) h

private theorem isGreatest_ncard_orbits [Finite A] (g : B → A → A) (b : ℤ → B) :
    IsGreatest (range fun k : ℤ => (pastImage g b k).ncard) (orbits g b).ncard := by
  obtain ⟨k₀, hmax, h⟩ := exists_max_pastImage g b
  have : (pastImage g b k₀).ncard = (orbits g b).ncard := by
    rw [pastImage_eq_image_orbits, h.ncard_image]
  refine ⟨⟨k₀, this⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact this ▸ hmax k

private theorem orbits_nonempty [Finite A] [Nonempty A] (g : B → A → A) (b : ℤ → B) :
    (orbits g b).Nonempty := by
  have := pastImage_nonempty (g := g) (b := b) 0
  rw [pastImage_eq_image_orbits] at this
  exact this.of_image

private theorem ncard_orbits_le [Finite A] (g : B → A → A) (b : ℤ → B) :
    (orbits g b).ncard ≤ Nat.card A := by
  obtain ⟨k, hk⟩ := (isGreatest_ncard_orbits g b).1
  rw [← hk, ← ncard_univ]
  exact ncard_le_ncard (subset_univ _)

private theorem minRank_le_ncard_orbits [Finite A] (g : B → A → A) (b : ℤ → B) :
    minRank g ≤ (orbits g b).ncard := by
  obtain ⟨n₀, h₀⟩ := exists_pastImage_eq (g := g) (b := b) 0
  refine le_trans ?_ ((isGreatest_ncard_orbits g b).2 (mem_range_self 0))
  rw [h₀ n₀ le_rfl]
  exact Nat.sInf_le (mem_range_self _)

private theorem ncard_orbits_eq_minRank_iff [Finite A] (g : B → A → A) (b : ℤ → B) :
    (orbits g b).ncard = minRank g ↔ ∀ K : ℤ, ∃ l : ℤ, ∃ n : ℕ, l + n ≤ K ∧
      (range (wordMap g (block b l n))).ncard = minRank g := by
  constructor
  · intro h K
    obtain ⟨n₀, h₀⟩ := exists_pastImage_eq (g := g) (b := b) K
    refine ⟨K - n₀, n₀, by simp, le_antisymm ?_ (Nat.sInf_le (mem_range_self _))⟩
    rw [← h₀ n₀ le_rfl, ← h]
    exact (isGreatest_ncard_orbits g b).2 (mem_range_self K)
  · intro h
    refine le_antisymm ?_ (minRank_le_ncard_orbits g b)
    obtain ⟨k, hk⟩ := (isGreatest_ncard_orbits g b).1
    obtain ⟨l, n, hl, hr⟩ := h k
    obtain ⟨m, hm⟩ := Int.le.dest hl
    rw [← hk, ← hr]
    have h1 : k - ((n + m : ℕ) : ℤ) = l := by push_cast; omega
    have h2 := pastImage_subset (g := g) (b := b) k (n + m)
    have h3 : range (wordMap g (block b (k - ((n + m : ℕ) : ℤ)) (n + m))) =
        wordMap g (block b (l + n) m) '' range (wordMap g (block b l n)) := by
      rw [h1, block_add, ← range_comp]
      congr 1
      funext a
      exact wordMap_append _ _ _
    rw [h3] at h2
    exact (ncard_le_ncard h2).trans (ncard_image_le (toFinite _))

private theorem exists_minRank (g : B → A → A) :
    ∃ u : List B, (range (wordMap g u)).ncard = minRank g :=
  Nat.sInf_mem (range_nonempty _)

private theorem one_le_minRank [Finite A] [Nonempty A] (g : B → A → A) : 1 ≤ minRank g := by
  obtain ⟨u, hu⟩ := exists_minRank g
  rw [← hu]
  exact (ncard_pos (toFinite _)).2 (range_nonempty _)

private theorem ncard_orbits_eq_card_iff [Finite A] (g : B → A → A) (b : ℤ → B) :
    (orbits g b).ncard = Nat.card A ↔ ∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (g (b k)) := by
  have huniv : ∀ S : Set A, Nat.card A ≤ S.ncard → S = univ := fun S h =>
    eq_of_subset_of_ncard_le (subset_univ _) (by rwa [ncard_univ]) (toFinite _)
  constructor
  · intro h
    obtain ⟨k₁, hk₁⟩ := (isGreatest_ncard_orbits g b).1
    refine ⟨k₁, fun k hk => ?_⟩
    have hle : ∀ j ≤ k₁, pastImage g b j = univ := fun j hj =>
      huniv _ (by rw [← h, ← hk₁]; exact ncard_pastImage_anti g b hj)
    have hsurj : Function.Surjective (g (b k)) := by
      intro a
      have ha : a ∈ pastImage g b (k + 1) := (hle (k + 1) (by omega)).symm ▸ mem_univ a
      rw [pastImage_succ, hle k hk.le] at ha
      obtain ⟨x, -, hx⟩ := ha
      exact ⟨x, hx⟩
    exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  · rintro ⟨k₀, h⟩
    refine le_antisymm (ncard_orbits_le g b) ?_
    have h1 : ∀ n : ℕ, Function.Surjective (wordMap g (block b (k₀ - n) n)) := by
      intro n
      have h2 : ∀ m : ℕ, m ≤ n → Function.Surjective (wordMap g (block b (k₀ - n) m)) := by
        intro m
        induction m with
        | zero => intro _ a; exact ⟨a, by simp [block, wordMap]⟩
        | succ m ih =>
          intro hm a
          obtain ⟨c, rfl⟩ := (h (k₀ - n + m) (by omega)).2 a
          obtain ⟨d, rfl⟩ := ih (by omega) c
          exact ⟨d, wordMap_block_succ _ _ _⟩
      exact h2 n le_rfl
    have h3 : pastImage g b k₀ = univ := iInter_eq_univ.2 fun n => (h1 n).range_eq
    have h4 := (isGreatest_ncard_orbits g b).2 (mem_range_self k₀)
    simpa [h3] using h4

/-- **Number of orbits.** Over a letter sequence `b` there are finitely many orbits, and the set
`E_k(b)` consists of their values at time `k`. Their number is the largest size of a set `E_k(b)`.
The least image size `r` of a composite of the maps is at least one iff `A` is nonempty. The number
of orbits lies between `r` and `|A|`. It equals `r` iff for every `K` some word of image size `r`
occurs in `b` at positions below `K`. It equals `|A|` iff all maps `g_{b_k}` are bijective for `k`
below some index. -/
theorem ncard_orbits [Finite A] (g : B → A → A) (b : ℤ → B) :
    (orbits g b).Finite ∧
      (∀ k, pastImage g b k = (fun y => y k) '' orbits g b) ∧
      IsGreatest (range fun k : ℤ => (pastImage g b k).ncard) (orbits g b).ncard ∧
      (1 ≤ minRank g ↔ Nonempty A) ∧
      minRank g ≤ (orbits g b).ncard ∧ (orbits g b).ncard ≤ Nat.card A ∧
      ((orbits g b).ncard = minRank g ↔ ∀ K : ℤ, ∃ l : ℤ, ∃ n : ℕ, l + n ≤ K ∧
        (range (wordMap g (block b l n))).ncard = minRank g) ∧
      ((orbits g b).ncard = Nat.card A ↔
        ∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (g (b k))) := by
  refine ⟨finite_orbits g b, pastImage_eq_image_orbits g b, isGreatest_ncard_orbits g b,
    ⟨fun h => ?_, fun h => @one_le_minRank _ _ _ h g⟩, minRank_le_ncard_orbits g b,
    ncard_orbits_le g b, ncard_orbits_eq_minRank_iff g b, ncard_orbits_eq_card_iff g b⟩
  obtain ⟨u, hu⟩ := exists_minRank g
  rw [← hu] at h
  obtain ⟨_, a, -⟩ := nonempty_of_ncard_ne_zero (by omega : (range (wordMap g u)).ncard ≠ 0)
  exact ⟨a⟩

/-! ### Forgetting the past -/

private theorem wordMap_eq_succ (g : B → A → A) (n : ℕ) (a a' : A) :
    (∀ u : List B, u.length = n + 1 → wordMap g u a = wordMap g u a') ↔
      ∀ c : B, ∀ u : List B, u.length = n → wordMap g u (g c a) = wordMap g u (g c a') := by
  constructor
  · intro h c u hu
    exact h (c :: u) (by simp [hu])
  · intro h u hu
    match u, hu with
    | c :: v, hv => exact h c v (by simpa using hv)

private theorem wordMap_eq_mono (g : B → A → A) {m n : ℕ} (hmn : m ≤ n) {a a' : A}
    (h : ∀ u : List B, u.length = m → wordMap g u a = wordMap g u a') :
    ∀ u : List B, u.length = n → wordMap g u a = wordMap g u a' := by
  intro u hu
  rw [← List.take_append_drop m u, wordMap_append, wordMap_append,
    h (u.take m) (by simp [hu, hmn])]

/-- Words of length `|A| - 1` already separate every pair of letters that some word separates at
all lengths. -/
private theorem exists_stationary [Finite A] (g : B → A → A) :
    ∃ j ≤ Nat.card A - 1, ∀ a a' : A,
      (∀ u : List B, u.length = j + 1 → wordMap g u a = wordMap g u a') →
        ∀ u : List B, u.length = j → wordMap g u a = wordMap g u a' := by
  by_contra! hcon
  let S : ℕ → Setoid A := fun j =>
    ⟨fun a a' => ∀ u : List B, u.length = j → wordMap g u a = wordMap g u a',
      fun _ _ _ => rfl, fun h u hu => (h u hu).symm, fun h h' u hu => (h u hu).trans (h' u hu)⟩
  have step : ∀ j ≤ Nat.card A - 1,
      Nat.card (Quotient (S (j + 1))) < Nat.card (Quotient (S j)) := by
    intro j hj
    obtain ⟨a, a', h, u, hu, hne⟩ := hcon j hj
    let f : Quotient (S j) → Quotient (S (j + 1)) :=
      Quotient.map' id fun x y hxy => wordMap_eq_mono g (Nat.le_succ j) hxy
    have hs : Function.Surjective f := by
      intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk _ x, rfl⟩
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hs) fun he => ?_
    have hi : Function.Injective f :=
      ((Nat.bijective_iff_surjective_and_card f).2 ⟨hs, he.symm⟩).1
    have : (Quotient.mk (S j) a) = Quotient.mk (S j) a' := hi (Quotient.sound h)
    exact hne (Quotient.exact this u hu)
  have h0 : ∀ j ≤ Nat.card A, Nat.card (Quotient (S j)) + j ≤ Nat.card A := by
    intro j hj
    induction j with
    | zero => exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
    | succ j ih =>
      have := step j (by omega)
      have := ih (by omega)
      omega
  obtain ⟨a, -⟩ := hcon 0 (Nat.zero_le _)
  have h1 := h0 _ le_rfl
  have : Nonempty (Quotient (S (Nat.card A))) := ⟨Quotient.mk _ a⟩
  have := Nat.card_pos (α := Quotient (S (Nat.card A)))
  omega

private theorem subsingleton_iff_const [Finite A] (g : B → A → A) {n : ℕ}
    (hn : Nat.card A - 1 ≤ n) :
    (∀ b : ℤ → B, (orbits g b).Subsingleton) ↔
      ∀ u : List B, u.length = n → ∀ a a', wordMap g u a = wordMap g u a' := by
  constructor
  · intro h u hu a a'
    revert u
    obtain ⟨j, hj, hst⟩ := exists_stationary g
    refine wordMap_eq_mono g (hj.trans hn) ?_
    by_contra! hne
    let D := {p : A × A // ¬ ∀ u : List B, u.length = j → wordMap g u p.1 = wordMap g u p.2}
    have hD : ∀ p : D, ∃ c : B,
        ¬ ∀ u : List B, u.length = j → wordMap g u (g c p.1.1) = wordMap g u (g c p.1.2) := by
      intro p
      by_contra! hc
      exact p.2 (hst _ _ ((wordMap_eq_succ g j _ _).2 hc))
    choose L hL using hD
    let f : D → D := fun p => ⟨(g (L p) p.1.1, g (L p) p.1.2), hL p⟩
    have : Nonempty D := ⟨⟨(a, a'), by push Not; exact hne⟩⟩
    obtain ⟨z, hz⟩ := orbits_nonempty (fun _ : Unit => f) fun _ => ()
    have h1 : (fun k => (z k).1.1) ∈ orbits g fun k => L (z k) :=
      fun k => congrArg (fun p : D => p.1.1) (hz k)
    have h2 : (fun k => (z k).1.2) ∈ orbits g fun k => L (z k) :=
      fun k => congrArg (fun p : D => p.1.2) (hz k)
    have h3 := congrFun (h _ h1 h2) 0
    exact (z 0).2 fun u _ => by rw [show (z 0).1.1 = (z 0).1.2 from h3]
  · intro h b y hy y' hy'
    funext k
    rw [← sub_add_cancel k (n : ℤ), orbit_block hy, orbit_block hy']
    exact h _ (length_block _ _) _ _

private theorem orbits_eq_of_block [Finite A] {g : B → A → A}
    (h : ∀ b : ℤ → B, (orbits g b).Subsingleton) {b b' : ℤ → B} {y y' : ℤ → A}
    (hy : y ∈ orbits g b) (hy' : y' ∈ orbits g b') {k : ℤ}
    (hb : ∀ j, k < j + Nat.card A → j < k → b j = b' j) : y k = y' k := by
  have hblock : block b (k - (Nat.card A - 1 : ℕ)) (Nat.card A - 1) =
      block b' (k - (Nat.card A - 1 : ℕ)) (Nat.card A - 1) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ _
      simp only [length_block] at h₁
      simp only [block, List.getElem_ofFn]
      exact hb _ (by omega) (by omega)
  rw [← sub_add_cancel k ((Nat.card A - 1 : ℕ) : ℤ), orbit_block hy, orbit_block hy', hblock]
  exact (subsingleton_iff_const g le_rfl).1 h _ (length_block _ _) _ _

/-- **Forgetting the past.** Every letter sequence carries at most one orbit exactly when every
composite of `n` maps `g_c` is constant; any length `n ≥ |A| - 1` can be used for this test. The
same holds exactly when the value `y_k` of an orbit is a function of the letters
`b_{k-|A|+1}, …, b_{k-1}`. -/
theorem forall_subsingleton_orbits_iff [Finite A] (g : B → A → A) {n : ℕ}
    (hn : Nat.card A - 1 ≤ n) :
    ((∀ b : ℤ → B, (orbits g b).Subsingleton) ↔
      ∀ u : List B, u.length = n → ∀ a a', wordMap g u a = wordMap g u a') ∧
    ((∀ b : ℤ → B, (orbits g b).Subsingleton) ↔
      ∀ (b b' : ℤ → B) (y y' : ℤ → A), y ∈ orbits g b → y' ∈ orbits g b' → ∀ k : ℤ,
        (∀ j, k < j + Nat.card A → j < k → b j = b' j) → y k = y' k) := by
  refine ⟨subsingleton_iff_const g hn, fun h b b' y y' hy hy' k hb =>
    orbits_eq_of_block h hy hy' hb, fun h b y hy y' hy' => funext fun k =>
    h b b y y' hy hy' k fun _ _ _ => rfl⟩

end D5.S1.Dynamics.Symbolic.SkewProductOrbits
