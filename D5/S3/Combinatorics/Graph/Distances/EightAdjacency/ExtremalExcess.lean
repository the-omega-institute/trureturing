/- GID: D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp cubic coefficient of the eight-adjacency join excess. -/

module

public import D5.S3.Combinatorics.Graph.Distances.EightAdjacency.BlockGraph
public import Mathlib.Analysis.SpecificLimits.Basic
import D5.S3.Combinatorics.Graph.Distances.EightAdjacency.ProjectiveDesign
import D5.S3.Combinatorics.Graph.Distances.EightAdjacency.QuadraticBlocks
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cubic coefficient of the eight-adjacency join excess -/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

namespace D5.S3.Combinatorics.Graph.Distances.EightAdjacency

/-- Excesses of finite positive-order simple graphs with feasible joins and base
eight-adjacency dimension at most the natural budget. -/
def excessValuesEight (s : ℕ) : Set ℝ :=
  {x | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (eq : DecidableEq V)
      (H : SimpleGraph V) (adj : DecidableRel H.Adj),
    letI := eq
    letI := adj
    (∃ T, Generator (joinOne H) 8 T) ∧ adim H 8 ≤ (s : ℕ∞) ∧
      x = ((adim (joinOne H) 8).toNat : ℝ) - ((adim H 8).toNat : ℝ)}

/-- Extremal eight-adjacency join excess at a natural budget. -/
noncomputable def E8 (s : ℕ) : ℝ := sSup (excessValuesEight s)

private theorem excess_upper (s : ℕ) {x : ℝ} (hx : x ∈ excessValuesEight s) :
    x ≤ (s : ℝ)^3 / 120 + (7 / 2) * (s : ℝ)^2 + 7 * s + 8 := by
  obtain ⟨V, finite, _, eq, H, adj, feasible, budget, rfl⟩ := hx
  let := finite
  let := eq
  let := adj
  obtain ⟨a, b, ha, hb, hsize⟩ := adim_join_eight_size H feasible
  have hab : a ≤ s := ENat.natCast_le_natCast.mp (ha ▸ budget)
  have hsizeR : (b : ℝ) ≤ (a : ℝ) + (1 + (↑(a.choose 3 / 20) : ℝ) +
      7 * ((a : ℝ) + (a.choose 2 : ℝ) + 1)) := by exact_mod_cast hsize
  have hdiv : ((↑(a.choose 3 / 20) : ℝ) * 20) ≤ (a.choose 3 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a.choose 3) 20
  have hchoose3 := Nat.choose_le_pow_div (α := ℝ) 3 a
  have hchoose2 := Nat.choose_le_pow_div (α := ℝ) 2 a
  norm_num [Nat.factorial] at hchoose3 hchoose2
  have haR : (a : ℝ) ≤ s := by exact_mod_cast hab
  have hsq : (a : ℝ)^2 ≤ (s : ℝ)^2 := by gcongr
  have hcube : (a : ℝ)^3 ≤ (s : ℝ)^3 := by gcongr
  rw [ha, hb, ENat.toNat_natCast, ENat.toNat_natCast]
  linarith

private theorem budget_graph (d q : ℕ) (hd : d ≠ 0) :
    let r := 5^d + 1
    let m := 67 * (30*q + 1)
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (eq : DecidableEq V)
      (H : SimpleGraph V) (adj : DecidableRel H.Adj) (l : ℕ),
      letI := eq
      letI := adj
      (∃ T, Generator (joinOne H) 8 T) ∧ adim H 8 ≤ ((r*m : ℕ) : ℕ∞) ∧
        adim (joinOne H) 8 = ((r*m + l + 1 : ℕ) : ℕ∞) ∧
        20*l = r.choose 3*m^3 := by
  dsimp only
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := GaloisField 5 d
  let : Fintype K := Fintype.ofFinite K
  let G := OnePoint K
  let : DecidableEq G := Classical.decEq G
  let r : ℕ := 5^d + 1
  let m : ℕ := 67 * (30*q + 1)
  have hk : Fintype.card K = 5^d := by rw [← Nat.card_eq_fintype_card, GaloisField.card 5 d hd]
  have hg : Fintype.card G = r := (Fintype.card_option (α := K)).trans (congrArg (· + 1) hk)
  have hr : 6 ≤ r := by
    have h := Nat.pow_le_pow_right (n := 5) (by decide : 0 < 5) (show 1 ≤ d by omega)
    simpa [r] using Nat.succ_le_succ h
  obtain ⟨B, hcB, htB, hcount⟩ := exists_projective_design (algebraMap (ZMod 5) K)
  have h5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  rw [h5] at hcB hcount
  change ∀ b ∈ B, (b : Finset G).card = 6 at hcB
  have hl : 20 * B.card = r.choose 3 := by
    change 20 * B.card = _ at hcount
    simpa only [hk] using hcount
  have hgroups (g : G) : ∃ b ∈ B, g ∈ b := by
    have hsize : 2 ≤ ((Finset.univ : Finset G).erase g).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hg]
      omega
    obtain ⟨t, hsub, hcard⟩ := Finset.exists_subset_card_eq hsize
    have hn : g ∉ t := fun h => Finset.notMem_erase g _ (hsub h)
    obtain ⟨b, ⟨hb, hs⟩, _⟩ := htB (insert g t) (by rw [Finset.card_insert_of_notMem hn, hcard])
    exact ⟨b, hb, hs (Finset.mem_insert_self _ _)⟩
  have hm : Nat.Coprime 30 m := by
    have hm' : Nat.Coprime 30 (1 + 30*q) :=
      (Nat.coprime_add_mul_left_right 30 1 q).2 (by decide)
    exact (show Nat.Coprime 30 67 by decide).mul_right (Nat.add_comm 1 (30*q) ▸ hm')
  let : NeZero m := ⟨by dsimp [m]; positivity⟩
  obtain ⟨blocks, hcard, htrans, hcover, _, hpack⟩ :=
    exists_quadratic_blocks B hcB htB hgroups hm
  let ι := G × Fin (30*q + 1)
  let β := ↥B × (Fin 3 → ZMod m)
  let eM : ZMod m ≃ Fin (30*q + 1) × ZMod 67 :=
    Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.mul_comm])
  let e : G × ZMod m ≃ ι × ZMod 67 :=
    (Equiv.prodCongr (Equiv.refl G) eM).trans (Equiv.prodAssoc G (Fin (30*q+1)) (ZMod 67)).symm
  let P (b : β) := (blocks b).map e.toEmbedding
  have htransP (b : β) {p q' : ι × ZMod 67} (hp : p ∈ P b) (hq : q' ∈ P b)
      (h : p.1 = q'.1) : p = q' := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hq
    have heq := congrArg (Prod.fst : ι → G) h
    change x.1 = y.1 at heq
    exact congrArg e (htrans b hx hy heq)
  have hcoverP (p : ι × ZMod 67) : ∃ b : β, p ∈ P b := by
    obtain ⟨b, hb⟩ := hcover (e.symm p)
    exact ⟨b, Finset.mem_map.mpr ⟨e.symm p, hb, e.apply_symm_apply p⟩⟩
  have hpackP {b c : β} (hne : b ≠ c) : (P b ∩ P c).card ≤ 2 := by
    change (((blocks b).map e.toEmbedding) ∩ ((blocks c).map e.toEmbedding)).card ≤ 2
    rw [← Finset.map_inter, Finset.card_map]
    exact hpack hne
  let : Nonempty ι := ⟨(OnePoint.infty, 0)⟩
  obtain ⟨H, adj, hfeasible, hbase, hjoin⟩ :=
    exists_block_graph P (fun b => (Finset.card_map _).trans (hcard b)) htransP hcoverP (fun _ _ h => hpackP h)
  let := adj
  have hn : Fintype.card (ι × ZMod 67) = r*m := by
    rw [← Fintype.card_congr e, Fintype.card_prod, hg, ZMod.card]
  have hb : Fintype.card β = B.card * m^3 := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi_const, ZMod.card]
  refine ⟨_, inferInstance, ⟨Sum.inl (Classical.choice ‹Nonempty ι›, 0)⟩, _, H, adj,
    Fintype.card β, hfeasible, hn ▸ hbase, hn ▸ hjoin, ?_⟩
  rw [hb, ← Nat.mul_assoc, hl]

/-- A finite lower bound for every budget large enough for the chosen projective line. -/
theorem E8_lower (d : ℕ) (hd : d ≠ 0) {s : ℕ} (hs : 67 * (5^d + 1) ≤ s) :
    (1 / 120 - 1 / (40 * ((5 : ℝ)^d + 1))) * (s : ℝ)^3 -
      (2010 * ((5 : ℝ)^d + 1) / 40) * (s : ℝ)^2 ≤ E8 s := by
  let r : ℕ := 5^d + 1
  let q := (s - 67*r) / (2010*r)
  let m := 67*(30*q+1)
  let n := r*m
  have r2 : 2 ≤ r := by
    have := Nat.pow_pos (a := 5) (n := d) (by decide)
    dsimp [r]
    omega
  have hgap : n ≤ s ∧ s < n + 2010*r := by
    have he : n = 67*r + (2010*r)*q := by dsimp [n, m]; ring
    have h0 : 0 < 2010*r := by positivity
    have hmod := Nat.mod_lt (s - 67*r) h0
    have hdiv := Nat.mod_add_div (s - 67*r) (2010*r)
    change (s - 67*r) % (2010*r) + (2010*r)*q = s - 67*r at hdiv
    change 67*r ≤ s at hs
    omega
  obtain ⟨V, finite, nonempty, eq, H, adj, l, hfeasible, hbase, hjoin, hl⟩ := budget_graph d q hd
  let := eq
  let := adj
  have hbaseS := hbase.trans (ENat.natCast_le_natCast.mpr hgap.1)
  let x : ℝ := ((adim (joinOne H) 8).toNat : ℝ) - ((adim H 8).toNat : ℝ)
  have hx : x ∈ excessValuesEight s := ⟨V, finite, nonempty, eq, H, adj, hfeasible, hbaseS, rfl⟩
  have hsup : x ≤ E8 s := le_csSup ⟨_, fun _ hy => excess_upper s hy⟩ hx
  have hlx : (l : ℝ) ≤ x := by
    have hnat := ENat.toNat_le_toNat hbase (ENat.natCast_ne_top _)
    rw [ENat.toNat_natCast] at hnat
    have hr' : ((adim H 8).toNat : ℝ) ≤ n := by exact_mod_cast hnat
    dsimp only [x]
    rw [hjoin, ENat.toNat_natCast]
    change (l : ℝ) ≤ ((n + l + 1 : ℕ) : ℝ) - ((adim H 8).toNat : ℝ)
    push_cast
    linarith only [hr']
  have hprod : 6 * (r.choose 3) = (r - 2) * (r - 1) * r := by
    simpa only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one,
      ← Nat.mul_assoc, show Nat.factorial 3 = 6 by decide]
      using (Nat.descFactorial_eq_factorial_mul_choose r 3).symm
  have hprodR : 6 * (r.choose 3 : ℝ) = ((r : ℝ)-2) * ((r : ℝ)-1) * r := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) hprod
    push_cast [Nat.cast_sub r2, Nat.cast_sub (show 1 ≤ r by omega)] at h
    exact h
  have hlR : 20 * (l : ℝ) = (r.choose 3 : ℝ) * (m : ℝ)^3 := by exact_mod_cast hl
  have hmul := congrArg (fun a : ℝ => a * (m : ℝ)^3) hprodR
  have hcount : 120 * (l : ℝ) = ((r : ℝ)-2) * ((r : ℝ)-1) * r * (m : ℝ)^3 := by
    linear_combination 6 * hlR + hmul
  have hn : (n : ℝ) = (r : ℝ)*m := by simp [n]
  have hnr : (n : ℝ) ≤ s := by exact_mod_cast hgap.1
  have hgr : (s : ℝ) - n ≤ 2010*(r : ℝ) := by
    have h : (s : ℝ) ≤ n + 2010*(r : ℝ) := by exact_mod_cast hgap.2.le
    linarith
  have hmr : (m : ℝ) ≤ (s : ℝ) / r := (le_div_iff₀ (by positivity)).2 (by
    rw [mul_comm, ← hn]; exact hnr)
  have hsq : (n : ℝ)^2 ≤ (s : ℝ)^2 := by gcongr
  have hcube : (s : ℝ)^3 - (n : ℝ)^3 ≤ 6030*(r : ℝ)*(s : ℝ)^2 := by
    have hinner : (s : ℝ)^2 + (s : ℝ)*n + (n : ℝ)^2 ≤ 3*(s : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hnr (by positivity : 0 ≤ (s : ℝ))]
    have bound := mul_le_mul hgr hinner (by positivity) (by positivity : 0 ≤ 2010*(r : ℝ))
    nlinarith only [bound]
  have herr : (n : ℝ)^2 * (m : ℝ) ≤ (s : ℝ)^2 * ((s : ℝ) / r) :=
    mul_le_mul hsq hmr (by positivity) (by positivity)
  have hpoly : (n : ℝ)^3 - 3 * (n : ℝ)^2 * m ≤ 120 * (l : ℝ) := by
    rw [hn, hcount]
    nlinarith only [show 0 ≤ 2 * (r : ℝ) * (m : ℝ)^3 by positivity]
  have hlow : (s : ℝ)^3 - 3 * ((s : ℝ)^2 * ((s : ℝ) / r)) -
      6030 * (r : ℝ) * (s : ℝ)^2 ≤ 120 * (l : ℝ) := by linarith
  have heq : 120 * ((1 / 120 - 1 / (40 * (r : ℝ))) * (s : ℝ)^3 -
      (2010 * (r : ℝ) / 40) * (s : ℝ)^2) =
      (s : ℝ)^3 - 3 * ((s : ℝ)^2 * ((s : ℝ) / r)) -
      6030 * (r : ℝ) * (s : ℝ)^2 := by
    field_simp
    ring
  have hreal : (1 / 120 - 1 / (40 * (r : ℝ))) * (s : ℝ)^3 -
      (2010 * (r : ℝ) / 40) * (s : ℝ)^2 ≤ (l : ℝ) := by linarith only [hlow, heq]
  simpa [r] using hreal.trans (hlx.trans hsup)

/-- A uniform cubic upper bound with a quadratic error. -/
theorem E8_upper {s : ℕ} (hs : 402 ≤ s) :
    E8 s ≤ (s : ℝ)^3 / 120 + (7 / 2) * (s : ℝ)^2 + 7 * s + 8 := by
  obtain ⟨V, finite, nonempty, eq, H, adj, l, hfeasible, hbase, _⟩ := budget_graph 1 0 (by decide)
  let := eq
  let := adj
  have hle : (402 : ℕ) ≤ s := hs
  have hbaseS := hbase.trans (ENat.natCast_le_natCast.mpr hle)
  have hex : (excessValuesEight s).Nonempty :=
    ⟨_, V, finite, nonempty, eq, H, adj, hfeasible, hbaseS, rfl⟩
  exact csSup_le hex (fun _ hx => excess_upper s hx)

theorem tendsto_E8_div_cube :
    Tendsto (fun s : ℕ => E8 s / (s : ℝ)^3) atTop (𝓝 (1 / 120 : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε : ℝ := (1/120-a)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨d, hd⟩ := exists_nat_gt (1 / (40 * ε))
    have hd0 : d ≠ 0 := by
      have h : 0 < (d : ℝ) := (by positivity : 0 < 1 / (40 * ε)).trans hd
      exact_mod_cast ne_of_gt h
    let r := (5 : ℝ)^d + 1
    have hdr : (d : ℝ) < r := by
      have h : d < 5^d + 1 := (Nat.lt_pow_self (by decide : 1 < 5)).trans (Nat.lt_succ_self _)
      dsimp [r]
      exact_mod_cast h
    have hcoef : 1 / (40 * r) < ε := by
      have hr : 0 < r := by dsimp [r]; positivity
      apply (div_lt_iff₀ (by positivity : 0 < 40*r)).2
      have h := (div_lt_iff₀ (by positivity : 0 < 40*ε)).mp (hd.trans hdr)
      linarith only [h]
    obtain ⟨N, hN⟩ := exists_nat_gt ((2010 * r / 40) / ε)
    refine eventually_atTop.2 ⟨max (67*(5^d+1)) N, fun s hs => ?_⟩
    have hb : 67*(5^d+1) ≤ s := (le_max_left _ _).trans hs
    have hspos : 0 < (s : ℝ) := by
      exact_mod_cast (show 0 < s from lt_of_lt_of_le (by positivity) hb)
    have hNs : (N : ℝ) ≤ s := by exact_mod_cast (le_max_right (67*(5^d+1)) N).trans hs
    have herror : 2010*r/40 < ε*s := by
      simpa only [mul_comm] using (div_lt_iff₀ he).mp (hN.trans_le hNs)
    apply (lt_div_iff₀ (by positivity : 0 < (s : ℝ)^3)).2
    refine lt_of_lt_of_le ?_ (E8_lower d hd0 hb)
    change a * (s : ℝ)^3 < (1/120 - 1/(40*r)) * (s : ℝ)^3 - (2010*r/40) * (s : ℝ)^2
    have h1 := mul_lt_mul_of_pos_right hcoef (by positivity : 0 < (s : ℝ)^3)
    have h2 := mul_lt_mul_of_pos_right herror (by positivity : 0 < (s : ℝ)^2)
    dsimp [ε] at h1 h2
    nlinarith only [h1, h2]
  · intro a ha
    have hgap : 0 < a - (1/120 : ℝ) := sub_pos.mpr ha
    obtain ⟨N, hN⟩ := exists_nat_gt (19 / (a - (1/120 : ℝ)))
    refine eventually_atTop.2 ⟨max 402 N, fun s hs => ?_⟩
    have hb : 402 ≤ s := (le_max_left _ _).trans hs
    have hsone : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hspos : 0 < (s : ℝ) := by linarith
    have hNs : (N : ℝ) ≤ s := by exact_mod_cast (le_max_right 402 N).trans hs
    have herror : 19 < (a - 1/120)*(s : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ hgap).mp (hN.trans_le hNs)
    apply (div_lt_iff₀ (by positivity : 0 < (s : ℝ)^3)).2
    refine lt_of_le_of_lt (E8_upper hb) ?_
    have h1 := mul_lt_mul_of_pos_right herror (by positivity : 0 < (s : ℝ)^2)
    have h2 := mul_le_mul_of_nonneg_left hsone hspos.le
    have h3 : (1 : ℝ) ≤ (s : ℝ)^2 := hsone.trans (by nlinarith only [h2])
    nlinarith only [h1, h2, h3]

end D5.S3.Combinatorics.Graph.Distances.EightAdjacency
