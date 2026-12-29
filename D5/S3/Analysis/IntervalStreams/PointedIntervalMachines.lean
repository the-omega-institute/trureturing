/- GID: D5/S3/Analysis/IntervalStreams/PointedIntervalMachines
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/PointedIntervalMachines
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Machines that emit nested rational intervals of width at most 2^-k at step k are closed under sums, products and inverses away from zero, and these respect overlap at every step. -/

module
prelude
public import OmegaMath.Computability.IntervalMachine.Arithmetic
public import OmegaMath.Computability.IntervalMachine.Quadratic

/-! Interval streams as machines with explicit states, and arithmetic on these machines.

A machine `M : Machine RatioInterval S` has a start state in `S` and a step that emits one interval
with rational endpoints and hands over the next state or stops. `IsDyadic M` says that the machine
never stops and that its intervals are ordered, nested and at most `2^-k` wide at step `k`.
`Overlap M N` says that at every step both machines have stopped or emit overlapping intervals.

`add M N` starts both machines one step later and emits sums. `mul s t M N` starts them `t+1` and
`s+1` steps later and emits products. `inv n t M` starts `max n (2t)` steps later and emits inverted
intervals.

The theorems apply proofs from `Omega.IntervalMachine` of OmegaMath.
-/

noncomputable section

@[expose] public section

universe u v w x

namespace D5.S3.Analysis.IntervalStreams.PointedIntervalMachines

open Omega Omega.IntervalMachine
open Omega.FiniteRatio (Le dyadic twoPow)

/-- Streams and machines correspond. The machine of a sequence is in the class exactly when the
sequence is ordered, nested and at most `2^-k` wide at level `k`. A machine is in the class exactly
when every state it reaches at step `k` has a next state, an ordered interval of width at most
`2^-k`, and a next interval inside the present one. Other states are not restricted. -/
theorem class_depends_on_reached_states :
    Omega.And
      (∀ I : Omega.Nat → RatioInterval,
        Omega.Iff (IsDyadic (Machine.ofStream I)) (RatioInterval.Sequence.IsDyadic I))
      (∀ {S : Type u} (M : Machine RatioInterval S),
        Omega.Iff (IsDyadic M) (∀ k s, Omega.Eq (M.state k) (Omega.Option.some s) →
          Omega.And
            (Omega.And (RatioInterval.Ordered (M.output s)) (Le (M.output s).width.abs (dyadic k)))
            (Omega.Exists (fun t => Omega.And (Omega.Eq (M.next s) (Omega.Option.some t))
              (RatioInterval.Inside (M.output t) (M.output s)))))) :=
  Omega.And.intro isDyadic_ofStream_iff isDyadic_iff_orbit

/-- On the machines of the class overlap at every step is reflexive, symmetric and transitive. -/
theorem overlap_is_equivalence {S : Type u} {T : Type v} {U : Type w}
    {M : Machine RatioInterval S} {N : Machine RatioInterval T} {K : Machine RatioInterval U}
    (hM : IsDyadic M) (hN : IsDyadic N) (hK : IsDyadic K) :
    Omega.And (Overlap M M) (Omega.And (Overlap M N → Overlap N M)
      (Overlap M N → Overlap N K → Overlap M K)) :=
  Omega.And.intro (overlap_refl hM)
    (Omega.And.intro overlap_symm (overlap_trans hM hN hK))

/-- The sum machine stays in the class, and sums of overlapping machines overlap. The second part
needs no condition on the four machines, which may stop. -/
theorem sum_machine {S : Type u} {T : Type v} {S' : Type w} {T' : Type x}
    (M : Machine RatioInterval S) (N : Machine RatioInterval T) (M' : Machine RatioInterval S')
    (N' : Machine RatioInterval T') :
    Omega.And (IsDyadic M → IsDyadic N → IsDyadic (add M N))
      (Overlap M M' → Overlap N N' → Overlap (add M N) (add M' N')) :=
  Omega.And.intro isDyadic_add overlap_add

/-- The product machine stays in the class. It suffices that the interval of `M` at step `t+1` has
magnitude at most `2^s` and that of `N` at step `s+1` magnitude at most `2^t`. Exponents read off
the first intervals always work. Products of overlapping nested machines overlap even if the two
products use different exponents. -/
theorem product_machine {S : Type u} {T : Type v} {S' : Type w} {T' : Type x}
    (M : Machine RatioInterval S) (N : Machine RatioInterval T) (M' : Machine RatioInterval S')
    (N' : Machine RatioInterval T') :
    Omega.And
      (∀ s t, IsDyadic M → IsDyadic N →
        (∀ I, Omega.Eq (M.readout t.succ) (Omega.Option.some I) → Le I.magnitude (twoPow s)) →
        (∀ J, Omega.Eq (N.readout s.succ) (Omega.Option.some J) → Le J.magnitude (twoPow t)) →
          IsDyadic (mul s t M N))
      (Omega.And
        (IsDyadic M → IsDyadic N → IsDyadic (mul (magnitudeLevel M) (magnitudeLevel N) M N))
        (∀ s t s' t', IsNested M → IsNested M' → IsNested N → IsNested N' → Overlap M M' →
          Overlap N N' → Overlap (mul s t M N) (mul s' t' M' N'))) :=
  Omega.And.intro (fun _ _ hM hN hs ht => isDyadic_mul hM hN hs ht)
    (Omega.And.intro isDyadic_mul_magnitudeLevel overlap_mul)

/-- The inverse machine. Let the interval of `M` at step `n` lie at distance at least `2^-t` on one
side of zero. Then the inverse machine is in the class, none of its intervals contains zero, and
its product with `M` overlaps the constant `[1, 1]` for all exponents of the product. If the
interval at step `n` only avoids zero, such an exponent `t` can be read off it. Inverses of
overlapping machines overlap for all choices of `n` and `t` that satisfy the condition. -/
theorem inverse_machine {S : Type u} {T : Type v} (M : Machine RatioInterval S)
    (N : Machine RatioInterval T) (hM : IsDyadic M) (hN : IsDyadic N) :
    Omega.And
      (∀ n t, FarFromZero n t M →
        Omega.And (IsDyadic (inv n t M))
          (Omega.And
            (∀ k I, Omega.Eq ((inv n t M).readout k) (Omega.Option.some I) →
              RatioInterval.AvoidsZero I)
            (∀ a b, Overlap (mul a b M (inv n t M))
              (Machine.ofStream (RatioInterval.Sequence.const FiniteRatio.one)))))
      (Omega.And
        (∀ n, (∀ I, Omega.Eq (M.readout n) (Omega.Option.some I) → RatioInterval.AvoidsZero I) →
          FarFromZero n (gapLevel n M) M)
        (∀ n t n' t', FarFromZero n t M → FarFromZero n' t' N → Overlap M N →
          Overlap (inv n t M) (inv n' t' N))) :=
  Omega.And.intro
    (fun _ _ far => Omega.And.intro (isDyadic_inv hM far).left
      (Omega.And.intro (isDyadic_inv hM far).right (overlap_mul_inv hM far)))
    (Omega.And.intro (fun _ away => (isDyadic_inv_gapLevel hM away).left)
      (fun _ _ _ _ far far' h => overlap_inv hM hN far far' h))

/-- A machine enters the class by reading it at later steps. Let its intervals be ordered and nested
and let `μ e` be a step from which on they are at most `e` wide, for every `e > 0`. Read at the
greatest of `j` and `μ (2^-j)` for `j ≤ k`, the machine is in the class. -/
theorem reindexed_machine {S : Type u} (M : Machine RatioInterval S)
    (I : Omega.Nat → RatioInterval) (μ : FiniteRatio → Omega.Nat) (reads : M.Reads I)
    (ordered : RatioInterval.Sequence.Ordered I) (nested : RatioInterval.Sequence.Nested I)
    (modulus : RatioInterval.Sequence.Modulus μ I) :
    IsDyadic (Machine.resample (RatioInterval.Sequence.sampleLevel μ) M) :=
  isDyadic_resample reads ordered nested modulus

/-- A sequence is generated by at most `n` states exactly when, up to the values of the endpoints,
it is the readout of a machine that never stops and whose states are listed in a list of length at
most `n`. The states form a type in the lowest universe. -/
theorem finite_state_sequences_are_machine_readouts (I : Omega.Nat → RatioInterval)
    (n : Omega.Nat) :
    Omega.Iff (GeneratedBy I n)
      (Omega.Exists (fun S : Type => Omega.Exists (fun states : Omega.List S =>
        Omega.And (Omega.Nat.le states.length n) (Omega.And (∀ s, Omega.List.Mem s states)
          (Omega.Exists (fun M : Machine RatioInterval S =>
            Omega.Exists (fun J : Omega.Nat → RatioInterval =>
              Omega.And (M.Reads J) (RatioInterval.Sequence.Same I J)))))))) :=
  generatedBy_iff_machine I n

/-- Machines whose state is one fraction `p/q`. The step emits the interval between `p/q` and the
next fraction, given by multiplication of `p + q√D` by `a + b√D`, and hands over that fraction. For
`D ≥ 2`, `a > 0` and `c = D b² - a² > 0` the start `a/b` gives a machine of the class exactly when
`c ≤ 2 a b`. For `D = 2`, `a = b = 1` and `q > 0` the start `p/q` does so exactly when
`|p² - 2 q²| ≤ q (p + q)`. So membership in the class depends on the start. -/
theorem quadratic_machine_starts :
    Omega.And
      (∀ {D a b c : Omega.Nat}, Omega.Eq ((a.mul a).add c) (D.mul (b.mul b)) →
        Omega.Nat.lt 0 a → Omega.Nat.lt 0 c → Omega.Nat.le 2 D →
          Omega.Iff (IsDyadic (quadratic D a b ⟨a, b⟩)) (Omega.Nat.le c ((a.add a).mul b)))
      (∀ {p q : Omega.Nat}, Omega.Nat.lt 0 q →
        Omega.Iff (IsDyadic (pell ⟨p, q⟩))
          (Omega.And
            (Omega.Nat.le (p.mul p) ((Omega.Nat.mul 2 (q.mul q)).add (q.mul (p.add q))))
            (Omega.Nat.le (Omega.Nat.mul 2 (q.mul q)) ((p.mul p).add (q.mul (p.add q)))))) :=
  Omega.And.intro (fun h ha hc hD => isDyadic_quadratic_iff h ha hc hD)
    (fun hq => isDyadic_pell_iff hq)

end D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
