/- GID: D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe
   generality: G
   mirror-B: D5/B/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe
   mirror-E: none(waiver:kernel-checked-literal-certificates)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985_of_GRH; instance=D5/S3/Arith/PrimitiveRoot/SmallPrimes/NaturalBlocks00/Block000.checked000
   digest: Strong induction reconstructs certified prime roots from a fully checked natural prefix. -/
import D5.S3.Arith.PrimitiveRoot.SmallPrimes.Checker
import D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportKernel

/-! Natural prime-root rows, complete-prefix reconstruction and packed static support. -/

namespace D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe

/-- Support bits have no assumed primality. All true bits used here are justified
by a successfully checked earlier prime row in the same complete prefix. -/
private theorem support_certificate (support : Nat → Bool) (upper : Nat) (rows : Nat → RawRow)
    (checked : ∀ n, 3 ≤ n → n % 2 = 1 → n < upper → rowOK support n (rows n) = true) :
    ∀ n, n < upper →
      (n = 2 ∨ (3 ≤ n ∧ n % 2 = 1 ∧ support n = true)) → PrimeCertificate n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hm
    rcases hm with htwo | ⟨hthree, hodd, hsupport⟩
    · subst n
      exact .two
    have hc := checked n hthree hodd hn
    have reference (r : Nat) (hr : refOK support n r = true) : PrimeCertificate r := by
      simp only [refOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hr
      apply ih r hr.1 (Nat.lt_trans hr.1 hn)
      rcases hr.2 with htwo | ⟨⟨hthree, hodd⟩, hs⟩
      · exact Or.inl htwo
      · exact Or.inr ⟨hthree, hodd, hs⟩
    cases he : rows n with
    | c d => simp [he, rowOK, hsupport] at hc
    | p q ls =>
      simp only [he, rowOK, Bool.and_eq_true, List.all_eq_true] at hc
      exact .step (reference q hc.1.1) (fun l hl => reference l (hc.1.2 l hl)) hc.2

/-- A successful raw prime row produces the same proof-bearing values required by
our existing modular-order soundness theorem. -/
private theorem prime_row_values (support : Nat → Bool) (upper : Nat) (rows : Nat → RawRow)
    (checked : ∀ n, 3 ≤ n → n % 2 = 1 → n < upper → rowOK support n (rows n) = true)
    {n q : Nat} {ls : List Nat} (hn : 3 ≤ n) (ho : n % 2 = 1) (hu : n < upper)
    (hrow : rows n = .p q ls) :
    ∃ (root : PrimeValue) (factors : List PrimeValue),
      root.val = q ∧ factors.map PrimeValue.val = ls ∧ checkPrime n root factors = true := by
  have hc := checked n hn ho hu
  simp only [hrow, rowOK, Bool.and_eq_true, List.all_eq_true] at hc
  have reference (r : Nat) (hr : refOK support n r = true) : PrimeCertificate r := by
    simp only [refOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hr
    apply support_certificate support upper rows checked r (Nat.lt_trans hr.1 hu)
    rcases hr.2 with htwo | ⟨⟨hthree, hodd⟩, hs⟩
    · exact Or.inl htwo
    · exact Or.inr ⟨hthree, hodd, hs⟩
  let root : PrimeValue := ⟨q, reference q hc.1.1⟩
  let factors : List PrimeValue :=
    ls.attach.map (fun l => ⟨l.val, reference l.val (hc.1.2 l.val l.property)⟩)
  have hvals : factors.map PrimeValue.val = ls := by simp [factors]
  refine ⟨root, factors, rfl, hvals, ?_⟩
  simpa only [checkPrime, root, hvals] using hc.2

private theorem raw_prime_root (support : Nat → Bool) (upper : Nat) (rows : Nat → RawRow)
    (checked : ∀ n, 3 ≤ n → n % 2 = 1 → n < upper → rowOK support n (rows n) = true)
    {n q : Nat} {ls : List Nat} (hn : 3 ≤ n) (ho : n % 2 = 1) (hu : n < upper)
    (hrow : rows n = .p q ls) :
    q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = n - 1 := by
  obtain ⟨root, factors, hr, _, hc⟩ := prime_row_values support upper rows checked hn ho hu hrow
  simpa only [hr] using checkPrime_sound hc



theorem prefix_prime_root (support : Nat → Bool) (upper : Nat) (rows : Nat → RawRow)
    (checked : ∀ n, 3 ≤ n → n % 2 = 1 → n < upper → rowOK support n (rows n) = true)
    {n : Nat} (hn : 3 ≤ n) (hu : n < upper) (hp : n.Prime) :
    ∃ (q : Nat), q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = n - 1 := by
  have ho : n % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hc := checked n hn ho hu
  cases he : rows n with
  | c d =>
    simp only [he, rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hd : d ∣ n := Nat.dvd_of_mod_eq_zero hc.1.2
    rcases (Nat.dvd_prime hp).mp hd with hd | hd <;> omega
  | p q ls => exact ⟨q, raw_prime_root support upper rows checked hn ho hu he⟩

private theorem rawChecks_at {support : Nat → Bool} {start : Nat} {rows : List RawRow}
    (h : rawChecks support start rows = true) :
    ∀ k, k < rows.length → rowOK support (start + 2 * k) (rows.getD k (.c 0)) = true := by
  induction rows generalizing start with
  | nil => simp
  | cons row rest ih =>
    simp only [rawChecks, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      simpa [List.getD_eq_getElem?_getD, Nat.mul_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih h.2 k hk'

/-- A checked range carries every odd slot in an interval. -/
structure CheckedRange (support : Nat → Bool) (lo hi : Nat) where
  rows : Nat → RawRow
  checked : ∀ n, lo ≤ n → n % 2 = 1 → n < hi → rowOK support n (rows n) = true

/-- Adjacent ranges retain a single support predicate and exact interval coverage. -/
def CheckedRange.join {support : Nat → Bool} {lo mid hi : Nat}
    (left : CheckedRange support lo mid) (right : CheckedRange support mid hi) :
    CheckedRange support lo hi where
  rows n := if n < mid then left.rows n else right.rows n
  checked n hn ho hu := by
    split_ifs with h
    · exact left.checked n hn ho h
    · exact right.checked n (by omega) ho hu

/-- A literal block supplies a range without combining or normalizing the row lists. -/
def range_of_block {support : Nat → Bool} {start count : Nat} {rows : List RawRow}
    (hstart : start % 2 = 1) (h : rawBlock support start count rows = true) :
    CheckedRange support start (start + 2 * count) where
  rows n := rows.getD ((n - start) / 2) (.c 0)
  checked n hn ho hu := by
    have hh := h
    simp only [rawBlock, Bool.and_eq_true, beq_iff_eq] at hh
    have hk : (n - start) / 2 < rows.length := by rw [hh.1]; omega
    have he : start + 2 * ((n - start) / 2) = n := by omega
    simpa only [he] using rawChecks_at hh.2 ((n - start) / 2) hk

end D5.S3.Arith.PrimitiveRoot.SmallPrimes.StaticSupportProbe
