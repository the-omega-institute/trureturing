/- GID: D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fixed-shift and residue counts treat the low conductor and zero offset. -/
import D5.S3.Arith.NumericalSemigroups.Marashdeh.Reduction

set_option autoImplicit false

open ArslanInce (apery)

namespace Marashdeh.Parameters

variable {S : AddSubmonoid ℕ} (P : Parameters S)

private theorem m_lt_of_pos_apery {n : ℕ} (hn : n ∈ apery S P.m) (hpos : 0 < n) :
    P.m < n := by
  refine lt_of_le_of_ne (P.m_le hpos hn.1) ?_
  intro he
  exact hn.2 ⟨0, S.zero_mem, by omega⟩

private theorem primitive_of_mem_lt_two_mul {n : ℕ} (hn : n ∈ S) (hpos : 0 < n)
    (hlt : n < 2 * P.m) : IsPrimitive S n := by
  refine ⟨hn, hpos, ?_⟩
  rintro ⟨a, b, ha, hb, hpa, hpb, he⟩
  have := P.m_le hpa ha
  have := P.m_le hpb hb
  omega

private theorem le_last_of_not_aperyMax {n : ℕ}
    (hn : n ∈ apery S P.m) (hmax : ¬ P.IsAperyMax n) : n ≤ P.last := by
  have hex : ∃ s : ℕ, 0 < s ∧ s ∈ S ∧ n + s ∈ apery S P.m := by
    by_contra! h
    exact hmax ⟨hn, h⟩
  obtain ⟨s, hs, hs_mem, hns⟩ := hex
  have hbound := P.apery_le hns
  have hmin := P.m_le hs hs_mem
  exact P.le_last (by omega) hn.1

/-- The maximum positive nonmaximal Apéry element provides a fixed shift on all
decomposable terminal lifts. -/
private theorem exists_decomposableCharge_of_conductor_le_two_mul
    (hc : P.conductor ≤ 2 * P.m) :
    Nonempty (↥P.decomposableLifts ↪ (↥P.availablePrimitives ⊕ ↥P.dPrime)) := by
  classical
  let N := (Finset.Icc 1 P.last).filter (fun n =>
    n ∈ apery S P.m ∧ ¬ P.IsAperyMax n)
  have mem_N {n : ℕ} :
      n ∈ N ↔ 0 < n ∧ n ∈ apery S P.m ∧ ¬ P.IsAperyMax n := by
    simp only [N, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact fun ⟨⟨hpos, _⟩, hn, hmax⟩ => ⟨hpos, hn, hmax⟩
    · exact fun ⟨hpos, hn, hmax⟩ => ⟨⟨hpos, P.le_last_of_not_aperyMax hn hmax⟩, hn, hmax⟩
  have summands {b : ℕ} (hb : b ∈ P.decomposableLifts) :
      ∃ a d : ℕ, a ∈ N ∧ d ∈ N ∧ b = a + d := by
    obtain ⟨a, d, ha, hd, hpa, hpd, he, _, _⟩ := P.decomposableLift_summands hb
    have hap := (P.terminalLift_isAperyMax (P.mem_decomposableLifts.mp hb).1).1
    refine ⟨a, d, mem_N.mpr ⟨hpa, ha, ?_⟩, mem_N.mpr ⟨hpd, hd, ?_⟩, he⟩
    · exact fun hm => hm.2 d hpd hd.1 (he ▸ hap)
    · exact fun hm => hm.2 a hpa ha.1 (by simpa only [Nat.add_comm d a, ← he] using hap)
  by_cases hne : N.Nonempty
  · let M := N.max' hne
    have hM := mem_N.mp (N.max'_mem hne)
    have hMlast := P.le_last_of_not_aperyMax hM.2.1 hM.2.2
    let rest := insert 0 (N.erase M)
    let H := rest.max' (Finset.insert_nonempty _ _)
    let Target := ↥P.availablePrimitives ⊕ ↥P.dPrime
    have bound_shift (b : ↥P.decomposableLifts) : M < b.val := by
      have hb := (P.mem_terminalLifts.mp (P.mem_decomposableLifts.mp b.property).1).1
      omega
    have primitive_target {n : ℕ} (hn : n ∈ N) :
        n ∈ P.availablePrimitives := by
      obtain ⟨hpos, hap, hmax⟩ := mem_N.mp hn
      have hlast := P.le_last_of_not_aperyMax hap hmax
      have hF := P.last_lt_F
      have hlt : n < 2 * P.m := by unfold conductor at hc; omega
      exact P.mem_availablePrimitives.mpr
        ⟨P.primitive_of_mem_lt_two_mul hap.1 hpos hlt,
          (P.m_lt_of_pos_apery hap hpos).ne',
          fun ht => by have := (P.mem_terminalLifts.mp ht).1; omega⟩
    have pair_target (b : ↥P.decomposableLifts) (hn : b.val - M ∉ N) :
        (b.val - M, H) ∈ P.dPrime := by
      have hbM := bound_shift b
      have hterm := (P.mem_decomposableLifts.mp b.property).1
      have hb := (P.mem_terminalLifts.mp hterm).1
      have hap := (P.terminalLift_isAperyMax hterm).1
      have hgap : b.val - M ∉ S := by
        intro hs
        have he : b.val = M + (b.val - M) := by omega
        have hsum := P.apery_summands hM.2.1.1 hs (he ▸ hap)
        apply hn
        refine mem_N.mpr ⟨by omega, hsum.2, ?_⟩
        intro hm
        exact hm.2 M hM.1 hM.2.1.1 (by rwa [Nat.add_comm, ← he])
      obtain ⟨a, d, ha, hd, he⟩ := summands b.property
      have ha_ne : a ≠ M := by
        intro h
        exact hn ((show d = b.val - M by omega) ▸ hd)
      have hd_ne : d ≠ M := by
        intro h
        exact hn ((show a = b.val - M by omega) ▸ ha)
      have haH : a ≤ H :=
        rest.le_max' a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne, ha⟩))
      have hdH : d ≤ H :=
        rest.le_max' d (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hd_ne, hd⟩))
      have hHrest : H ∈ rest := rest.max'_mem _
      have hHpos : 0 < H := by have := (mem_N.mp ha).1; omega
      have hHerase := (Finset.mem_insert.mp hHrest).resolve_left hHpos.ne'
      obtain ⟨hHne, hHN⟩ := Finset.mem_erase.mp hHerase
      have hHM : H ≤ M := N.le_max' H hHN
      have hHMlt : H < M := lt_of_le_of_ne hHM hHne
      have hHlast : H < P.last := lt_of_lt_of_le hHMlt hMlast
      have hlt : b.val - M < H := by omega
      have hHS := (mem_N.mp hHN).2.1.1
      exact P.mem_dPrime.mpr
        ⟨P.isPF_of_gap_of_conductor_le_add_m hgap (by unfold conductor at hc ⊢; omega),
          hHS, hlt, hHlast⟩
    let charge (b : ↥P.decomposableLifts) : Target :=
      if h : b.val - M ∈ N then .inl ⟨b.val - M, primitive_target h⟩
      else .inr ⟨(b.val - M, H), pair_target b h⟩
    refine ⟨⟨charge, ?_⟩⟩
    intro b c he
    have hshift : b.val - M = c.val - M := by
      by_cases hb : b.val - M ∈ N <;> by_cases hc' : c.val - M ∈ N
      · simp only [charge, dite_eq_left hb, dite_eq_left hc'] at he
        exact congrArg Subtype.val (Sum.inl.inj he)
      · simp [charge, hb, hc'] at he
      · simp [charge, hb, hc'] at he
      · simp only [charge, dite_eq_right hb, dite_eq_right hc'] at he
        exact congrArg (fun p : ↥P.dPrime => p.val.1) (Sum.inr.inj he)
    apply Subtype.ext
    have := bound_shift b
    have := bound_shift c
    omega
  · have empty (b : ↥P.decomposableLifts) : False := by
      obtain ⟨a, _, ha, _, _⟩ := summands b.property
      exact hne ⟨a, ha⟩
    exact ⟨⟨fun b => (empty b).elim, fun b _ _ => (empty b).elim⟩⟩

theorem conjecture49_of_conductor_le_two_mul (hc : P.conductor ≤ 2 * P.m) :
    P.Conjecture49 := by
  obtain ⟨charge⟩ := P.exists_decomposableCharge_of_conductor_le_two_mul hc
  exact P.conjecture49_of_decomposableCharge charge

private theorem mul_m_mem (k : ℕ) : P.m * k ∈ S := by
  simpa [nsmul_eq_mul, Nat.mul_comm] using S.nsmul_mem P.m_mem k

private theorem exists_apery_mod {r : ℕ} (hr : r < P.m) :
    ∃ n ∈ apery S P.m, n % P.m = r := by
  classical
  have hex : ∃ n : ℕ, n ∈ S ∧ n % P.m = r := by
    refine ⟨P.conductor * P.m + r, P.mem_of_conductor_le ?_, ?_⟩
    · exact (Nat.le_mul_of_pos_right _ P.m_pos).trans (Nat.le_add_right _ _)
    · rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  obtain ⟨hn, hmod⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨hn, ?_⟩, hmod⟩
  rintro ⟨a, ha, he⟩
  have hmod' : a % P.m = r := by rwa [he, Nat.add_mod_left] at hmod
  have := Nat.find_min' hex ⟨ha, hmod'⟩
  have := P.m_pos
  omega

private theorem eq_of_apery_mod_eq {a b : ℕ} (ha : a ∈ apery S P.m)
    (hb : b ∈ apery S P.m) (hmod : a % P.m = b % P.m) : a = b := by
  have not_lt {x y : ℕ} (hx : x ∈ apery S P.m) (hy : y ∈ apery S P.m)
      (hm : x % P.m = y % P.m) (hlt : x < y) : False := by
    have hx_div := Nat.mod_add_div x P.m
    have hy_div := Nat.mod_add_div y P.m
    rw [← hm] at hy_div
    have hdiv : x / P.m < y / P.m := by
      by_contra! hle
      have := Nat.mul_le_mul_left P.m hle
      omega
    let k := y / P.m - (x / P.m + 1)
    have he : y / P.m = x / P.m + 1 + k := by dsimp [k]; omega
    rw [he, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hy_div
    exact hy.2 ⟨x + P.m * k, S.add_mem hx.1 (P.mul_m_mem k), by omega⟩
  exact le_antisymm (le_of_not_gt (not_lt hb ha hmod.symm)) (le_of_not_gt (not_lt ha hb hmod))

private noncomputable def positiveApery : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (P.F + P.m)).filter (fun n => n ∈ apery S P.m)

private theorem mem_positiveApery {n : ℕ} :
    n ∈ P.positiveApery ↔ 0 < n ∧ n ∈ apery S P.m := by
  classical
  rw [positiveApery, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨hpos, _⟩, ha⟩ => ⟨hpos, ha⟩, fun ⟨hpos, ha⟩ => ⟨⟨hpos, P.apery_le ha⟩, ha⟩⟩

/-- The positive Apéry elements represent the nonzero residues exactly once. -/
private theorem card_positiveApery : P.positiveApery.card = P.m - 1 := by
  classical
  rw [← Nat.card_Ico 1 P.m]
  refine Finset.card_bij (fun n _ => n % P.m) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hpos, ha⟩ := P.mem_positiveApery.mp hn
    refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ P.m_pos⟩
    by_contra! h
    have hzero : n % P.m = 0 := by omega
    have h0 : 0 ∈ apery S P.m :=
      ⟨S.zero_mem, fun ⟨_, _, he⟩ => by have := P.m_pos; omega⟩
    have := P.eq_of_apery_mod_eq ha h0 (by simpa using hzero)
    omega
  · intro a ha b hb he
    exact P.eq_of_apery_mod_eq (P.mem_positiveApery.mp ha).2 (P.mem_positiveApery.mp hb).2 he
  · intro r hr
    obtain ⟨hrpos, hrlt⟩ := Finset.mem_Ico.mp hr
    obtain ⟨n, ha, hmod⟩ := P.exists_apery_mod hrlt
    have hn : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      simp [hz] at hmod
      omega
    exact ⟨n, P.mem_positiveApery.mpr ⟨hn, ha⟩, hmod⟩

/-- At zero offset, decomposable positive Apéry elements occupy an interval of
length at most the multiplicity minus the conductor's offset from twice it. -/
theorem conjecture49_of_two_mul_lt_conductor_of_last_eq_two_mul
    (hlast : P.last = 2 * P.m) :
    P.Conjecture49 := by
  classical
  let d := P.conductor - 2 * P.m
  have hF := P.last_lt_F
  have hlower : 2 * P.m < P.conductor := by
    rw [← hlast, conductor]
    exact hF.trans (Nat.lt_succ_self _)
  have hupper : P.F < P.last + P.m := by
    have hlast_mem : P.last ∈ S := by
      simpa only [hlast, Nat.two_mul] using S.add_mem P.m_mem P.m_mem
    by_contra! h
    have := P.le_last h (S.add_mem hlast_mem P.m_mem)
    have := P.m_pos
    omega
  have hce : P.conductor = 2 * P.m + d := Nat.add_sub_of_le hlower.le |>.symm
  have hdm : d ≤ P.m := by unfold conductor at hce; omega
  have hapery_lower {n : ℕ} (hn : n ∈ apery S P.m) (hpos : 0 < n) : P.m + d ≤ n := by
    have hm := P.m_lt_of_pos_apery hn hpos
    by_contra! ht
    have hnF : n + P.m ≤ P.F := by unfold conductor at hce; omega
    have := P.le_last hnF (S.add_mem hn.1 P.m_mem)
    omega
  have hprim_subset : P.primitiveTargets ⊆ P.positiveApery := by
    intro n hn
    obtain ⟨hp, ha⟩ := P.mem_primitiveTargets.mp hn
    exact P.mem_positiveApery.mpr ⟨hp.2.1, ha⟩
  have hsubset :
      P.positiveApery \ P.primitiveTargets ⊆ Finset.Icc (2 * P.m + 2 * d) (P.F + P.m) := by
    intro n hn
    obtain ⟨ha, hp⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hpos, ha⟩ := P.mem_positiveApery.mp ha
    have hd : IsDecomposable S n := by
      by_contra h
      exact hp (P.mem_primitiveTargets.mpr ⟨⟨ha.1, hpos, h⟩, ha⟩)
    obtain ⟨a, b, haS, hbS, hapos, hbpos, he⟩ := hd
    obtain ⟨haa, hab⟩ := P.apery_summands haS hbS (he ▸ ha)
    have := hapery_lower haa hapos
    have := hapery_lower hab hbpos
    exact Finset.mem_Icc.mpr ⟨by omega, P.apery_le ha⟩
  have hdecomp := Finset.card_le_card hsubset
  rw [Nat.card_Icc] at hdecomp
  have hpartition := Finset.card_sdiff_add_card_eq_card hprim_subset
  rw [P.card_positiveApery, P.card_primitiveTargets] at hpartition
  unfold conductor at hce
  apply P.conjecture49_iff_runLength.mpr
  unfold runLength
  omega

end Marashdeh.Parameters
