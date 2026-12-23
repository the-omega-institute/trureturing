/- GID: D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Every nonhook tuple has a connected multipartite witness. -/

import D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook.Alternant
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A negative chromatic alternant coefficient for every nonhook partition

-/

open Finset MvPolynomial
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook

variable {n : ℕ}

private theorem transfer_admissible {lam : Fin n → ℕ} {l r : Fin n} (hlr : l < r)
    (hlam : Antitone lam) (hpos : ∀ i, 0 < lam i) (hdonor : 2 ≤ lam r)
    (hleft : ∀ i < l, lam l < lam i) (hright : ∀ i > r, lam i < lam r) :
    ∃ shore : Fin n → ℕ, Antitone shore ∧ (∀ i, 0 < shore i) ∧
      (∀ i, (shore i : ℤ) = transfer (fun j => (lam j : ℤ)) l r i) ∧
      (∑ i, shore i) = ∑ i, lam i := by
  let t := transfer (fun j => (lam j : ℤ)) l r
  have ht (i : Fin n) : 0 < t i := by
    have hp := hpos i
    dsimp only [t, transfer]
    by_cases hr : i = r
    · subst i
      simp only [hlr.ne', ite_false, ite_true, add_zero]
      omega
    · simp only [hr, ite_false, sub_zero]
      split <;> omega
  let shore : Fin n → ℕ := fun i => (t i).toNat
  have hs (i : Fin n) : (shore i : ℤ) = t i := Int.toNat_of_nonneg (ht i).le
  have hle : Antitone t := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij'
    · exact le_rfl
    have hh := hlam hij
    have h1 : j = l → lam j < lam i := fun h => by subst j; exact hleft i hij'
    have h2 : i = r → lam j < lam i := fun h => by subst i; exact hright j hij'
    have h3 : ¬ (j = l ∧ i = r) := by
      rintro ⟨rfl, rfl⟩
      exact (lt_asymm hlr hij')
    dsimp only [t, transfer]
    split_ifs <;> omega
  refine ⟨shore, fun i j hij => ?_, fun i => ?_, hs, ?_⟩
  · exact Int.ofNat_le.mp (by rw [hs, hs]; exact hle hij)
  · have hi := ht i
    rw [← hs] at hi
    omega
  · have he : (∑ i, t i) = ∑ i, (lam i : ℤ) := by
      simp [t, transfer, sum_sub_distrib, sum_add_distrib, sum_ite_eq']
    exact_mod_cast (show (∑ i, (shore i : ℤ)) = ∑ i, (lam i : ℤ) by simpa only [hs] using he)

/-- A transfer uses an entire repeated block of parts at least two when one
exists. With no such repetition it moves one unit from the second row to the first. -/
def TransferInterval {k : ℕ} (lam : Fin (k + 2) → ℕ) (l r : Fin (k + 2)) : Prop :=
  (2 ≤ lam r ∧ (∀ i < l, lam l < lam i) ∧ (∀ i > r, lam i < lam r) ∧
    ∀ i, l ≤ i → i ≤ r → lam i = lam l) ∨
  (l = 0 ∧ r = 1 ∧ lam 1 < lam 0 ∧
    ¬ ∃ i j : Fin (k + 2), i < j ∧ lam i = lam j ∧ 2 ≤ lam i)

private theorem exists_transfer_endpoints {k : ℕ} (lam : Fin (k + 2) → ℕ)
    (hlam : Antitone lam) (hsecond : 2 ≤ lam 1) :
    ∃ l r : Fin (k + 2), l < r ∧ 2 ≤ lam r ∧
      (∀ i < l, lam l < lam i) ∧ (∀ i > r, lam i < lam r) ∧
      TransferInterval lam l r := by
  classical
  by_cases hex : ∃ i j : Fin (k + 2), i < j ∧ lam i = lam j ∧ 2 ≤ lam i
  · obtain ⟨i, j, hij, heq, hi2⟩ := hex
    let s := univ.filter fun x => lam x = lam i
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s, heq]
    have hs : s.Nonempty := ⟨i, hi⟩
    let l := s.min' hs
    let r := s.max' hs
    have hl : l ∈ s := min'_mem s hs
    have hr : r ∈ s := max'_mem s hs
    have hli : l ≤ i := min'_le s i hi
    have hjr : j ≤ r := le_max' s j hj
    have hlval : lam l = lam i := (mem_filter.mp hl).2
    have hrval : lam r = lam i := (mem_filter.mp hr).2
    have hleft : ∀ x < l, lam l < lam x := by
      intro x hx
      apply lt_of_le_of_ne (hlam hx.le)
      intro he
      have hxs : x ∈ s := mem_filter.mpr ⟨mem_univ _, he.symm.trans hlval⟩
      exact (not_le_of_gt hx) (min'_le s x hxs)
    have hright : ∀ x > r, lam x < lam r := by
      intro x hx
      apply lt_of_le_of_ne (hlam hx.le)
      intro he
      have hxs : x ∈ s := mem_filter.mpr ⟨mem_univ _, he.trans hrval⟩
      exact (not_le_of_gt hx) (le_max' s x hxs)
    have hdonor : 2 ≤ lam r := hrval ▸ hi2
    refine ⟨l, r, hli.trans_lt (hij.trans_le hjr), hdonor, hleft, hright,
      Or.inl ⟨hdonor, hleft, hright, ?_⟩⟩
    intro x hx₁ hx₂
    exact le_antisymm (hlam hx₁) (hlval.symm ▸ hrval ▸ hlam hx₂)
  · have h01 : (0 : Fin (k + 2)) < 1 := by simp
    have h10 : lam 1 < lam 0 := by
      apply lt_of_le_of_ne (hlam h01.le)
      intro he
      exact hex ⟨0, 1, h01, he.symm, he ▸ hsecond⟩
    refine ⟨0, 1, h01, hsecond, ?_, ?_, Or.inr ⟨rfl, rfl, h10, hex⟩⟩
    · intro i hi
      exact (not_lt_of_ge (Fin.zero_le i) hi).elim
    · intro i hi
      exact lt_of_le_of_ne (hlam hi.le) (fun he => hex ⟨1, i, hi, he.symm, hsecond⟩)

private theorem multipartite_connected {shore : Fin n → ℕ} (hpos : ∀ i, 0 < shore i)
    {l r : Fin n} (hlr : l ≠ r) : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Connected := by
  let u : (Σ i, Fin (shore i)) := ⟨l, ⟨0, hpos l⟩⟩
  let w : (Σ i, Fin (shore i)) := ⟨r, ⟨0, hpos r⟩⟩
  have hreach (v : (Σ i, Fin (shore i))) : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Reachable u v := by
    by_cases he : l = v.1
    · have huw : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Adj u w := hlr
      have hwv : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Adj w v := by
        change r ≠ v.1
        simpa only [← he] using hlr.symm
      exact huw.reachable.trans hwv.reachable
    · have huv : (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Adj u v := he
      exact huv.reachable
  let _ : Nonempty ((Σ i, Fin (shore i))) := ⟨u⟩
  exact ⟨fun v z => (hreach v).symm.trans (hreach z)⟩

private theorem multiplicityFactor_pos (shore : Fin n → ℕ) : 0 < multiplicityFactor shore :=
  prod_pos fun _ _ => Nat.factorial_pos _

/-- Every positive weakly decreasing partition with second part at least two has the
connected complete multipartite witness, with the exact negative coefficient. -/
theorem nonhook_negative_coefficient {k : ℕ} (lam : Fin (k + 2) → ℕ)
    (hlam : Antitone lam) (hpos : ∀ i, 0 < lam i) (hsecond : 2 ≤ lam 1) :
    ∃ (l r : Fin (k + 2)) (shore : Fin (k + 2) → ℕ),
      l < r ∧ Antitone shore ∧ (∀ i, 0 < shore i) ∧
      (∀ i, (shore i : ℤ) = transfer (fun j => (lam j : ℤ)) l r i) ∧
      (Fintype.card ((Σ i, Fin (shore i))) = ∑ i, lam i) ∧ (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Connected ∧
      TransferInterval lam l r ∧
      let c := (vandermonde (k + 2) * chromatic (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) (k + 2)).coeff
        (exponent fun i => lam i + delta i)
      c = -((r.val - l.val : ℕ) : ℤ) * (multiplicityFactor shore : ℤ) ∧ c < 0 := by
  obtain ⟨l, r, hlr, hdonor, hleft, hright, hblock⟩ := exists_transfer_endpoints lam hlam hsecond
  obtain ⟨shore, hs, hp, htransfer, hsum⟩ :=
    transfer_admissible hlr hlam hpos hdonor hleft hright
  refine ⟨l, r, shore, hlr, hs, hp, htransfer, ?_, multipartite_connected hp hlr.ne,
    hblock, ?_⟩
  · simpa [Fintype.card_sigma] using hsum
  · dsimp only
    have hcoeff := coeff_vandermonde_chromatic hlr hlam hs hp htransfer
      (hblock.imp (fun h => h.2.2.2) (by rintro ⟨rfl, rfl, _, _⟩; rfl))
    refine ⟨hcoeff, hcoeff ▸ mul_neg_of_neg_of_pos ?_ ?_⟩
    · have h := Nat.sub_pos_of_lt hlr
      omega
    · exact_mod_cast multiplicityFactor_pos shore

end D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook
