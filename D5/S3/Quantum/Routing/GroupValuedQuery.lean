/- GID: D5/S3/Quantum/Routing/GroupValuedQuery
   generality: G
   mirror-B: D5/B/S3/Quantum/Routing/GroupValuedQuery
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Reversible binary routing and clean-workspace memory queries with register values in an arbitrary group. -/

module
prelude
public import OmegaMath.Computability.ReversibleRouting

/-! A binary routing network of controlled negations, for every address depth.

The network `route` acts on the wires of a workspace. The workspace `clean n e` has the enable bit
`e` on its input wire and every other wire clear. The table `D` gives one register value to every
address. A query routes, adds the entries of the set leaves to the register in the order of the
addresses, and routes back. The query `unquery` subtracts the same entries in the opposite order.
Register values lie in a group, which need not be commutative, and the table is a parameter that the
network never changes.

The theorems apply proofs from `Omega.Computability.ReversibleRouting` of OmegaMath.
-/

public section

namespace D5.S3.Quantum.Routing.GroupValuedQuery

open Omega
open Omega.Computability.ReversibleRouting

universe u v

/-- Routing reaches one leaf. From a clean workspace with the enable bit `e`, the network sends `e`
to the leaf with the address `a` and leaves every other leaf clear. -/
theorem route_reaches_addressed_leaf (n : Omega.Nat) (a : Address n) (e : Omega.Bool) :
    Omega.And (Omega.Eq (leaf n (route n a (clean n e)) a) e)
      (∀ i : Address n, Omega.Not (Omega.Eq i a) →
        Omega.Eq (leaf n (route n a (clean n e)) i) Omega.Bool.false) :=
  route_clean_leaf n a e

/-- The effect of a query. For every state of the workspace, a query keeps the address and the
workspace and adds the entries at the set leaves of the routed workspace to the register. On a clean
workspace with the enable bit set it adds exactly the entry stored at the address, and on a clean
workspace without the enable bit it changes nothing. -/
theorem query_effect {A : Type u} (G : Omega.AddGroup A) (laws : G.Laws) {n : Omega.Nat}
    (D : Address n → A) (a : Address n) (r : A) :
    Omega.And (∀ w : Wires n, Omega.Eq (query G D ⟨a, w, r⟩)
        ⟨a, w, G.add r (readAmount G n D (route n a w))⟩)
      (Omega.And (Omega.Eq (query G D ⟨a, clean n Omega.Bool.true, r⟩)
          ⟨a, clean n Omega.Bool.true, G.add r (D a)⟩)
        (Omega.Eq (query G D ⟨a, clean n Omega.Bool.false, r⟩)
          ⟨a, clean n Omega.Bool.false, r⟩)) :=
  Omega.And.intro (fun w => query_apply laws D a w r)
    (Omega.And.intro (query_clean laws D a r) (query_idle laws D a r))

/-- Reversibility. On every state of address, workspace and register, `unquery` undoes `query` and
`query` undoes `unquery`. -/
theorem query_reversible {A : Type u} (G : Omega.AddGroup A) (laws : G.Laws) {n : Omega.Nat}
    (D : Address n → A) (s : State A n) :
    Omega.And (Omega.Eq (unquery G D (query G D s)) s)
      (Omega.Eq (query G D (unquery G D s)) s) :=
  Omega.And.intro (unquery_query laws D s) (query_unquery laws D s)

/-- The action on amplitudes. An amplitude function assigns a value in an arbitrary type to every
state, and a query moves the amplitude of a state to its image. The actions of `query` and of
`unquery` undo each other at every state. On the clean workspace with the enable bit set, the new
amplitude at the register value `r` is the old amplitude at `r` minus the entry stored at the
address. An amplitude function with the constant value `z` off that workspace keeps this property.
-/
theorem amplitude_action {A : Type u} {K : Type v} (G : Omega.AddGroup A) (laws : G.Laws)
    {n : Omega.Nat} (D : Address n → A) (psi : State A n → K) :
    Omega.And (∀ s, Omega.Eq (unqueryAmplitude G D (queryAmplitude G D psi) s) (psi s))
      (Omega.And (∀ s, Omega.Eq (queryAmplitude G D (unqueryAmplitude G D psi) s) (psi s))
        (Omega.And
          (∀ (a : Address n) (r : A),
            Omega.Eq (queryAmplitude G D psi ⟨a, clean n Omega.Bool.true, r⟩)
              (psi ⟨a, clean n Omega.Bool.true, G.sub r (D a)⟩))
          (∀ z : K,
            (∀ (a : Address n) (w : Wires n) (r : A),
              Omega.Not (Omega.Eq w (clean n Omega.Bool.true)) → Omega.Eq (psi ⟨a, w, r⟩) z) →
            ∀ (a : Address n) (w : Wires n) (r : A),
              Omega.Not (Omega.Eq w (clean n Omega.Bool.true)) →
                Omega.Eq (queryAmplitude G D psi ⟨a, w, r⟩) z))) :=
  Omega.And.intro (unqueryAmplitude_queryAmplitude laws D psi)
    (Omega.And.intro (queryAmplitude_unqueryAmplitude laws D psi)
      (Omega.And.intro (queryAmplitude_clean laws D psi) (queryAmplitude_support laws D psi)))

end D5.S3.Quantum.Routing.GroupValuedQuery
