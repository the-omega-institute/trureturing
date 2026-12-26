/- GID: D5/S0/Rewriting/TypedSKRootNetwork
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKRootNetwork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/Rewriting/TypedSKRootNetwork.network_run; instance=D5/S0/Rewriting/TypedSKRootNetwork.certificate
   digest: A checked control quotient preserves every tape step of a selected SK rewrite. -/

import D5.S0.Rewriting.TypedSKRootRewrite
import D5.S0.Computability.BinaryMachine.StackSimulation
import D5.S0.Computability.WordNetwork.Simulation
import Lean.Elab.Tactic.Omega

/-! The controller starts at the already encoded home tape of a selected
redex. We retain its four-symbol transition closure, identify states with
the same mapped instruction rows, and compile the quotient to a word network. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKRootNetwork

open Complexity (Machine Symbol Tape Instruction)
open D5.S0.Computability
open TypedSKRootRewrite (Redex machine entry inputWord outputWord cost slots)

/-- A partial domain of original states, a class map and one representative
per class. Every transition from the domain is closed and agrees with the
representative after replacing the successor by its class. -/
structure QuotientTable (m : Machine) where
  live : Fin (m.states + 1) → Prop
  image : Fin (m.states + 1) → Fin 3110
  representative : Fin 3110 → Fin (m.states + 1)
  startLive : live m.start
  startZero : image m.start = 0
  closed : ∀ q, live q → ∀ a, ∀ w d next, m.code q a = .step w d next → live next
  agrees : ∀ q, live q → ∀ a,
    (m.code (representative (image q)) a).mapState image = (m.code q a).mapState image

/-- Use the original instruction at the representative, with its successor
relabeled. This construction leaves both halting decisions and tape actions intact. -/
def quotientMachine (m : Machine) (table : QuotientTable m) : Machine where
  states := 3109
  start := table.image m.start
  code q a := (m.code (table.representative q) a).mapState table.image

/-- The domain condition is needed only at entry. Every recursive call retains it. -/
private theorem preserve (m : Machine) (table : QuotientTable m)
    (fuel : Nat) (q : Fin (m.states + 1)) (t : Tape) (hq : table.live q) :
    Complexity.run (quotientMachine m table) fuel ⟨table.image q, t⟩ =
      Complexity.run m fuel ⟨q, t⟩ := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ n ih =>
    simp only [Complexity.run, quotientMachine, table.agrees q hq]
    cases hs : m.code q t.read with
    | halt b => rfl
    | step w d next =>
      exact ih next ((t.write w).move d) (table.closed q hq t.read w d next hs)

/-- The complete, uncompressed controller for the five stacks. -/
def original : Machine := Complexity.StackSimulation.compiledController machine

/- Packed certificate extracted from the transition closure of the original
controller at e2eca3d9eda0c84858a3b14404d74d371a838a27. The original IDs are
the actual ControlSum encoding. Each page contains up to 128 entries with the
lowest index in the least significant bits. Classes use 12 bits, with 4095
denoting absence. Representative IDs use 16 bits. Neither the generating
program nor its transition rows are trusted by the proofs below. -/

private def classPage (p : Nat) : Nat :=
  if p < 66 then
    if p < 33 then
      if p < 16 then
        if p < 8 then
          if p < 4 then
            if p < 2 then
              if p < 1 then
                0x08003107e0600420206de6dd69562a61d5d55cc03188f4f39769759a792b97492a92992888e88d7eb7ea7e97e871c71b69e69d5ff56c4f34e803170e3f787c87b91b7d787a7d67d57d470d70c68a6896886875f15f05a95a852f4663f70313ed3472af21e21603144717b5375365ae4d85354d74d64d54464453f63f53f43f334f34e2f52f42501c117b0311751260ed0b80b50311bb07f28628532221c28421b21a2191ba1b918017f17e17d12d12c1000ff0c809907f03107d05f04101f000
              else
                0xa60031a5ba189ed9c89c6031a889a2afbafab33acfaf9aceacdacca87a86a5fa5ea5da5ca1aa199fb9fa9d19b69a203199f9598d581987887780975e7c47c374f6d26c76606555ef5e85a659f5970317ee4ab9229219818b89208b78b68b57ed7ec75b75a7597586b06af6436425c352b4ab0314a141036d2e338232038131f2d425629829724c1fd1f603143b1645335325ab4c85314c74c64c543a4393da3d93d83d73373362bd2bc2271ac16415e1271230fa0f60d00ca0ad0aa098096082
            else
              if p < 3 then
                0x09b09d09f0a10a50a7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff061063ffffffffffff043045ffffffffffff021023fff0010020030040056de6dd69562a61d5d55cc03188f4f39769759a792b97492a92992888e88d7eb7ea7e97e871c71b69e69d5ff56c4f34e803170e3f787c87b91b7d787a7d67d57d470d70c68a6896886875f15f05a95a852f4663f73ed031ba7a60c05c04c21be0c03bdfbdebddba6ba5b82b81b80b7fb4cb4bb32b31af8a97
              else
                0xffffffffffffffffff1c01c5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28f29affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1bf1c4ffffffffffff1be1c3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff131135ffffffffffff130134ffffffffffffffffffffffffffffffffffffffffffffffff0cb0d1
          else
            if p < 6 then
              if p < 5 then
                0xffffffffffffffffffffffffffffffffffffffffff45345bffffffffffff45245affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff35b365ffffffffffff35a364ffffffffffffffffffffffffffffffffffffffffffffffff26026d1c61cb1d11d71ea1f1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff12a12effffffffffff0f10f5ffffffffffff0bb0beffffffffffffffffffffffffffffff
              else
                0xffffffffffff5fd604ffffffffffffffffffffffffffffffffffffffffffffffff53854147048649c4a64b04baffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff35035cffffffffffff2bb2c7ffffffffffff22622effffffffffffffffffffffffffffffffffffffffffffffff45445cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff53e547ffffffffffffffffffffffff
            else
              if p < 7 then
                0x60660e57a58359059c5a35aaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff71a726ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88a897ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff719725ffffffffffff718724ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5fe605
              else
                0xffffffffffffffffffffffff89c8a8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff97997effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff89b8a7ffffffffffff89a8a6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff728735ffffffffffff727734ffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 12 then
            if p < 10 then
              if p < 9 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff062064ffffffffffff044046ffffffffffff022024fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff64165265dffffffffffffffffffffffff5df5e55ec5f3ffffffffffffffffffffffff
              else
                0xffffffffffffffffff53a543ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff44244cffffffffffff44144bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff340349ffffffffffff33f348ffffffffffffffffffffffffffffffffffffffffffffffff22f2391b31b81bd1c21c71ccffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 11 then
                0xffffffffffffffffffffffff41e427ffffffffffff38338fffffffffffff2ef2fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff26927928328e299ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff20520d218220ffffffffffffffffffffffffffffffffffffffffffffffff44344dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff92c935ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fd813ffffffffffff7fc812ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6bb6c6ffffffffffff6ba6c5ffffffffffffffffffffffffffffffffffffffffffffffff5ce5d653453d546550559561ffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 14 then
              if p < 13 then
                0x8ec8f8ffffffffffff829839fffffffffffffffffffffffffffffffffffffffffffffffffffffffff7797947a37b27c5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6e36f370b717ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fe814ffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffafdb01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa8da91ffffffffffffa8ca90ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa1da20ffffffffffffa1ca1fffffffffffffffffffffffffffffffffffffffffffffffff9d39d89b79b89b99ba9bb9bcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff96596dffffffffffff
            else
              if p < 15 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffb4eb50ffffffffffffb4db4fffffffffffffffffffffffffffffffffffffffffffffffffafcb00a9caa1ab2ab7abcac1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa1ba1effffffffffff9f09f3ffffffffffff9ca9ccffffffffffffffffffffffffffffffffffffffffffffffffa8ea92ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x5fd604ffffffffffffffffffffffffffffffffffffffffffffffff53854147048649c4a64b04baffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbaabadffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc06c09ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffba9bacffffffffffffba8babffffffffffffffffffffffffffffffffffff
      else
        if p < 24 then
          if p < 20 then
            if p < 18 then
              if p < 17 then
                0x59059c5a35aaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff71a726ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88a897ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff719725ffffffffffff718724ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5fe605ffffffffffff
              else
                0xffffffffffff89c8a8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff97997effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff89b8a7ffffffffffff89a8a6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff728735ffffffffffff727734ffffffffffffffffffffffffffffffffffffffffffffffff60660e57a583
            else
              if p < 19 then
                0x732731ffffffffffff60d60cffffff54a4c4fffffffff3662dc238ffffff465fffffffffffffff551fffffffff464463ffffffffffff36f36effffff27d1fbfffffffff1320f90c3ffffff1cafffffffffffffff2abfffffffff1c91c8ffffffffffff139138ffffff0d40a9fffffffff065047025006ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff64165265dffffffffffffffffffffffff5df5e55ec5f3ffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffff824fffffffffffffff93efffffffff823822ffffffffffff6d16d0ffffff5e0572fffffffff43439e30bfffffffffffffff2aafffffffff228ffffff458fffffffffffffff54efffffffff457456ffffffffffff352351ffffff2431d2ffffffffffffffffffffffffffffffffffffffffffffffff066048026fffffffff667fff600ffffff8b4fffffffffffffff986fffffffff8b38b2ffffffffffff742741ffffff6185b1fffffffff733fffffffffffffff8a4fffffffff
          else
            if p < 22 then
              if p < 21 then
                0xffffff667fff600ffffff8b4fffffffffffffff986fffffffff8b38b2ffffffffffff742741ffffff6185b1fffffffff733fffffffffffffff8a4fffffffff732731ffffffffffff60d60cffffff54a4c4fffffffffbb0fffffffffffffffc0cfffffffffbafbaeffffffffffffb52b51ffffffb04ac6fffffffffa219f69ceffffffa96fffffffffffffffb05fffffffffa95a94ffffffffffffa23a22ffffff9da9bdfffffffff97390884efffffffff7d3fffffffff723fffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 23 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff09709509109308f092fff08108308508708908b09709509109308f092fffffffff22422c236240ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff12912511f121119120fffffffff10410b10f115fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff12812411c11e11d118fffffffff10310a10e114ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 28 then
            if p < 26 then
              if p < 25 then
                0xffffffffffffffffffffffffffffffffffff1b51ae1a51a71a619ffffffffff18518b191199fff1b41ad1a31a419e19dfffffffff18418a1901981b41ad1a31a419e19dfffffffff18318918f197ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffff27a26a25725925824dfffffffff32e33b34434d27a26a25725925824dfffffffff22122923323dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 27 then
                0xffffffffffffffffffffffffffffffffffff07d2ff2f12f32e52f2fff29029b2ac2b82c42d9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff27c26c25d25f25e24ffffffffff22322b23523ffff27b26b25a25c24e25bfff29129c22222a23423efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1b61af1a81aa1a01a9fffffffff18618c19219affffff
          else
            if p < 30 then
              if p < 29 then
                0x1b01b21ab1b1fff18118718d19319b1a11bc1b71b01b21ab1b1ffffffffffff4e34f14fcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfff30130e31bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff34533c32f331330323ffffffffffff30030d31affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1bc1b7
            else
              if p < 31 then
                0x42942041fffffffffffff3fd407411fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff34633d332334324333fffffffff
              else
                if p < 32 then
                  0x4e04ee4f9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43e43642a42c42b421ffffffffffff3ff409413fff43d43542842942041fffffffffffff3fe40841243d435428
                else
                  0xffffffffffffffffffffffffffffff52e52551a51c51b507ffffffffffff4e24f04fbfff52d524517519506518fff5405495534e14ef4faffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff52c523514516515505ffffffffffff5b55bd5c552c523514516515505ffffffffffff
    else
      if p < 49 then
        if p < 41 then
          if p < 37 then
            if p < 35 then
              if p < 34 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43f43742d42f42242effffffffffff40040a414ffffffffffffffffffffffffffffffffffffffffff17559958b58d58058cfff53f54855255b563577fffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 36 then
                0x5be5c6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff45d45544844a440449fff40140b41542343043845d45544844a440449fffffffff7e77f780d81dffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ea5e35db5dd5d35dcfffffffff5b05b75bf5c7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5e95e25d85da5d95d2fffffffff5af5b6
          else
            if p < 39 then
              if p < 38 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6f56e56d56d76d66cafffffffff69b6a96b46bffff6f46e46d36d46c96c8fffffffff69a6a86b36be6f46e46d36d46c96c8fffffffff6996a76b26bdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86d84f83a83c83b82afffffffff92793093994286d84f83a83c83b82afffffffff7e47f480a81afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 40 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6f66e66d86da6cb6d9fffffffff69c6aa6b56c0ffffffffffffffffffffffffffffffffffffffffff3ed8fa8ee8f08d78effff88b8988a58b18bd8ccfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86f85184084284182cfffffffff7e67f680c81cfff86e85083d83f82b83efff88c8997e57f580b81bfffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff55e55654b54d54254cfff4fe50951e52753053955e55654b54d54254cfffffffff93493d94694dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 45 then
            if p < 43 then
              if p < 42 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7106f86ea6ec6dc6ebfffffffff6ac6b76c26cdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff70f6f76e76e96e86dbfffffffff6ab6b66c16ccfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87e871854856855845fffffffff7fa81082082ffff87d870852853844843fffffffff7f980f81f82e87d870852853844843fffffffff7f880e81e82dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 44 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff96e96695a95c95b951fffffffff9a99ab9ad9af96e96695a95c95b951fffffffff93193a94394affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffff7fb811821830ffffffffffffffffffffffffffffffffffffffffff4e89a199c99e99999dfff97a97f98798b98f996fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff970968960962961953fffffffff93393c94594cfff96f96795d95f95295efff97b98093293b94494bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 47 then
              if p < 46 then
                0x61d72971d71e712711fffffffffffffff6ed6f9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87f872857859846858
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff61d72971d71e712711fffffffffffffff6ee6fa
            else
              if p < 48 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0a80a60a20a40a30a0ffffffffffff09a09c09effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff09409008c08e08a08dffffffffffff084086088fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if p < 57 then
          if p < 53 then
            if p < 51 then
              if p < 50 then
                0x11711111311210dffffffffffff0fe102109ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f20ee0e80ea0de0e9ffffffffffff0d30d60dafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0c70c40bf0c10bc0c0ffffffffffff0b00b60b9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffff1a219c19419618e195fff16a17017617c1821881a219c19419618e195fffffffff4d34de4ec4f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff14c14613b13d13713cffffffffffff12b12f133ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff11b
            else
              if p < 52 then
                0x31e313315307314fffffffff2c92de2ea2f8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff32631d310312311306fffffffff2c82dd2e92f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfff3e43ef3f940343142441641740d40cfffffffff3e33ee3f8402fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff327
          else
            if p < 55 then
              if p < 54 then
                0x50a50c50b4fffffffffff4d04db4e94f4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43242541841a41940efffffffff3e53f03fa404fff43142441641740d40cffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff52a521510512511501fffffffff4d24dd4eb4f6fff52952050d50f50050efff53c5454d14dc4ea4f5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff52851f50a50c50b4fffffffffff5b25ba5c25cd52851f
            else
              if p < 56 then
                0x2f92fa2ec2ebffffff2a92b32bf2cb2e01f63082f92fa2ec2ebffffff2a82b22be2ca2dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43342641b41d40f41cfffffffff3e63f13fb405ffffffffffffffffffffffffffffffffffffffffff15e59258558757c586fff53b54454f558560571fffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffff24c3e73db3dc3cd3ccfffffffff38e39d3b53c124c3e73db3dc3cd3ccfffffffff38d39c3b43c0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1f6308
        else
          if p < 61 then
            if p < 59 then
              if p < 58 then
                0xfffffffffffffffffffffffffffffffff36c36235635834b357ffffffffffff329339342ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff36b36135335535434affffffffffff328338341fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 60 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5225135025044f8503fff4b54bf4c94d44df4ed5225135025044f8503ffffffffffff8c58d48ebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6a3697683685675684ffffffffffff65465f669fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6a2696680682681674ffffffffffff65365e668ffffffffffff
          else
            if p < 63 then
              if p < 62 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7dd7cf7bd7bf7be7aeffffffffffff77579079ffff7dc7ce7bb7bc7ad7acffffffffffff77478f79e7dc7ce7bb7bc7ad7acffffffffffff77378e79dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff91790e8ff9019008f5ffffffffffff98898c99091790e8ff9019008f5ffffffffffff8c28d18e8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 64 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7de7d07c07c27af7c1ffffffffffff7767917a0ffffffffffffffffffffffffffffffffffffffffff4a197296a96c96496bfff92d93693f94894f958fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9199109059079068f7ffffffffffff8c48d38eafff91890f9029048f6903fff92e9379408c38d28e9fffffffffffffffffffffffffffffffff
              else
                if p < 65 then
                  0xffffffffffffffffffffffffffffffffffffffffffffffff5e15d75cf5d15c45d0ffffffffffff5ad5b45bcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xfffffffffffffffffffffffffff6c784b835836826825ffffff7d27e07f08008166c784b835836826825ffffff7d17df7ef7ff815fff6bc6b16a46a66986a5ffffffffffff66a676686ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff64462d620622621613ffffffffffff5fc60360bffffffffffffffffffffffffffffffffffff
  else
    if p < 99 then
      if p < 82 then
        if p < 74 then
          if p < 70 then
            if p < 68 then
              if p < 67 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff74f8c68b98ba8ae8adffffffffffff8858958a274f8c68b98ba8ae8adffffffffffff8848948a1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 69 then
                0xfffffffffffffffffffffffffffffffffffffffffffff9b59b49b19b39b09b2fff9a49a69a89aa9ac9ae9b59b49b19b39b09b2ffffffffffffad4adcae1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffa17a14a0fa11a0aa10ffffffffffff9fea04a07fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa16a13a0ca0ea0da09ffffffffffff9fda03a06fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 72 then
              if p < 71 then
                0xfffa82a7ea75a76a71a70ffffffffffffa62a67a6ca82a7ea75a76a71a70ffffffffffffa61a66a6bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffb36b39b3caf5af1ae7ae9ae8ae3ffffffffffffad1ad9adefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa83a7fa77a79a78a72ffffffffffffa63a68a6d
            else
              if p < 73 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf7af3aedaefaeeae5ffffffffffffad3adbae0fffaf6af2aeaaecae4aebfffaffb03b07ad2adaadfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf5af1ae7ae9ae8ae3
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa84a80a7aa7ca73a7bffffffffffffa64a69a6effffffffffffffffffffffffffffffffffffffffff99fb2ab24b26b20b25fffafeb02b06b0bb0fb1c
        else
          if p < 78 then
            if p < 76 then
              if p < 75 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffb49b47b41b43b42b3ffffffffffb34b37b3ab3dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa93a8fa89a8ba85a8afffa65a6aa6fa74a7da81a93a8fa89a8ba85a8afffffffffbe4be8becbf0fff
            else
              if p < 77 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb4ab48b44b46b40b45fffffffffb35b38b3bb3efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffba3ba0b99b9bb9ab95fffffffffb85b89b8db91fffba2b9fb97b98b94b93fffffffffb84b88b8cb90ba2b9fb97b98b94b93fffffffffb83b87b8bb8ffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 80 then
              if p < 79 then
                0xbfebf7bf9bf2bf8fffc08c0bbe2be6beabeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00bfdbf4bf6bf5bf1fffffffffc22c23c24c25c00bfdbf4bf6bf5bf1fffffffffbe1be5be9bedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffba4ba1b9cb9eb96b9dfffffffffb86b8ab8eb92ffffffffffffffffffffffffffffffffffffffffffa5bc1ec1ac1cc18c1bfffc07c0ac0dc0fc11c16fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc02bffbfabfcbfbbf3fffffffffbe3be7bebbeffffc01
            else
              if p < 81 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff45d45544844a440449fff40140b41542343043845d45544844a440449fffffffff7e77f780d81dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ea5e35db5dd5d35dcfffffffff5b05b75bf5c7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5e95e25d85da5d95d2fffffffff5af5b65be5c6ffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if p < 90 then
          if p < 86 then
            if p < 84 then
              if p < 83 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6f56e56d56d76d66cafffffffff69b6a96b46bffff6f46e46d36d46c96c8fffffffff69a6a86b36be6f46e46d36d46c96c8fffffffff6996a76b26bdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86d84f83a83c83b82afffffffff92793093994286d84f83a83c83b82afffffffff7e47f480a81afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 85 then
                0xfffffffffffffffffffffffffffffffff6f66e66d86da6cb6d9fffffffff69c6aa6b56c0ffffffffffffffffffffffffffffffffffffffffff3ed8fa8ee8f08d78effff88b8988a58b18bd8ccfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86f85184084284182cfffffffff7e67f680c81cfff86e85083d83f82b83efff88c8997e57f580b81bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff55e55654b54d54254cfff4fe50951e52753053955e55654b54d54254cfffffffff93493d94694dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 88 then
              if p < 87 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7106f86ea6ec6dc6ebfffffffff6ac6b76c26cdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff70f6f76e76e96e86dbfffffffff6ab6b66c16ccfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffff87e871854856855845fffffffff7fa81082082ffff87d870852853844843fffffffff7f980f81f82e87d870852853844843fffffffff7f880e81e82dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 89 then
                0xffffffffffffffffffffffffffffff96e96695a95c95b951fffffffff9a99ab9ad9af96e96695a95c95b951fffffffff93193a94394affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffff4e89a199c99e99999dfff97a97f98798b98f996fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff970968960962961953fffffffff93393c94594cfff96f96795d95f95295efff97b98093293b94494bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 94 then
            if p < 92 then
              if p < 91 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87f872857859846858fffffffff7fb811821830fffffffffffffffffffffffffffffffff
              else
                0x007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff61d72971d71e712711fffffffffffffff6ee6fa61d72971d71e712711fffffffffffffff6ed6f9fffffffffffffff
            else
              if p < 93 then
                0x0f80f40f00e60e50e4fff0ec0e30d80dc0d80fb0f70f30ef0e20e10e0fff0eb0df0d70db0d70c50c20bd0ba0b40b30b2fff0b70b10ab0ae0abfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07b07907707506e06d06cfff07306b06706906705d05b05905705004f04efff05504d04904b04903f03d03b03903002f02efff03602d02702a02701d01b01901701000f00efff01500d00700a
              else
                0x1f81e11e01dffff1ee1de1ce1d41ce20e2061fe1f71dd1dc1dbfff1ed1da1cd1d31cdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff17a17416e16815c15b15afff16215914114a14117917316d167158157156fff16115514014914017817216c166154153152fff16015113f14813f17717116b16515014f14efff15f14d13e14713effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fc
          else
            if p < 96 then
              if p < 95 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff31930c2fe2f02d82d72d6fff2e42d52b72c32b72112092011fa1e91e81e7fff1f01e61d01d61d0fffffffffffffffffffffffffffffffffffffff2102082001f91e51e41e3fff1ef1e21cf1d51cf20f2071ff
              else
                0xfff2ae2a12882932882e62da2c52b92a029f29efff2ad29d28729228724123722d225215214213fff21d21220220a202fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff16f16916315d145144143fff14b14213613a13612211a116110108107106fff10c1050fd1010fd0e70dd0d90d50cf0ce0cdfff0d20cc0c60c90c6ffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 97 then
                0x49046d48346d4ca4c04b64ac48f48e48dfff4a248c46c48246cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ec3e13d53c63ae3ad3acfff3ba3ab3873933873eb3e03d43c53aa3a93a8fff3b93a73863923863ea3df3d33c43a63a53a4fff3b83a33853913853e93de3d23c33a23a13a0fff3b739f384390384ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2e72db2c62ba2a42a32a2
              else
                if p < 98 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5a75a059858a576575574fff57f57355a56255a4cd4c34b94af49b49a499fff4a549846f48546ffffffffffffffffffffffffffffffffffffffff4cc4c24b84ae497496495fff4a449446e48446e4cb4c14b74ad493492491fff4a3
                else
                  0x5a159a58e581567566565fff57856455455c55452651d5084fd4e74e64e5fff4f24e44ce4d94cefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3e23d63c73bb397396395fff3af39437038837033e33532531c305304303fff30f3022e82f62e82a529428927e264263262fff26e261242251242ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    else
      if p < 115 then
        if p < 107 then
          if p < 103 then
            if p < 101 then
              if p < 100 then
                0x7a4795762761760fff77a75f73d75073dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff67a66e66465963d63c63bfff64863a61762661767966d663658639638637fff64763661662561667866c662657635634633fff64663261562461567766b66165663163062ffff64562e614623614ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5a259b58f58256b56a569fff57956855555d555
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9129098f98ed8cb8ca8c9fff8d68c88b08bc8b07c97b67a779876e76d76cfff77d76b740753740fffffffffffffffffffffffffffffffffffffff7c87b57a679776a769768fff77c76773f75273f7c77b47a5796766765764fff77b76373e75173e7c67b3
            else
              if p < 102 then
                0x783fff79a7827557707557d87ca7b77a878178077ffff79977e75476f754ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff68c67c67066665064f64efff65b64d62863f62868b67b66f66564c64b64afff65a64962763e6275f25eb5e45de5cb5ca5c9fff5d45c85b85c05b8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x99899298a98e98a91f91690d8fe8e78e68e5fff8f48e48c18d08c1fffffffffffffffffffffffffffffffffffffff91e91590c8fd8e38e28e1fff8f38e08c08cf8c091d91490b8fc8df8de8ddfff8f28dc8bf8ce8bf91c91390a8fb8db8da8d9fff8f18d88be8cd8beffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7db7cd7ba7ab78d78c78bfff79c78a7577727577da7cc7b97aa789788787fff79b7867567717567d97cb7b87a9785784
          else
            if p < 105 then
              if p < 104 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5cc65c65164061c61b61afff62961960760f607ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9a59a39a099b995994993fff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07c07a078076072071070fff07406f06806a06805e05c05a058054053052fff05605104a04c04a04003e03c03a035034033fff03803202902c02901e01c01a018014013012fff01601100800b0086cf6c46b96ae694693692fff6a069167267e6726ce6c36b86ad69068f68efff69f68d67167d671ffffffffffffffffffffffffffffff
            else
              if p < 106 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x399378377376fff38a37535e36835e3c83bc3b0398374373372fff38937135d36735dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2b12a729628b276275274fff2802732532662532b02a629528a272271270fff27f26f25226525221f21720c2041f51f41f3fff1fc1f21d81eb1d8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 111 then
            if p < 109 then
              if p < 108 then
                0x56f56efff57b56d55755f5574be4b44aa4a048047f47efff48a47d46146a461fffffffffffffffffffffffffffffffffffffff4bd4b34a949f47c47b47afff4894794604694604bc4b24a849e478477476fff48847545f46845f4bb4b14a749d474473472fff48747145e46745effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3cb3bf3b339b38037f37efff38c37d36036a3603ca3be3b239a37c37b37afff38b37935f36935f3c93bd3b1
              else
                0xfff25524823123b23128c281277267247246245fff25424423023a230ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5a459d591584570
            else
              if p < 110 then
                0x44e43c44443c4063fc3f23e83d13d03cffff3dd3ce3b63c23b636335934c34332d32c32bfff33a32a318321318ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff31730a2fc2ee2d32d22d1fff2e22d02b52c12b5fffffffffffffffffffffffffffffffffffffff3163092fb2ed2cf2ce2cdfff2e12cc2b42c02b4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28d28227826824b24a249
              else
                0x6f06e074373672a71f6fe6fd6fcfff7136fb6df6ef6dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff62c61f61260a5fb5fa5f9fff6025f85e75ee5e762b61e6116095f75f65f5fff6015f45e65ed5e65bb5b35ac5a5596595594fff59e59357d58857dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff48b48146b46245145044ffff459
          else
            if p < 113 then
              if p < 112 then
                0x8ac8a0893883869868867fff87686683484a834fffffffffffffffffffffffffffffffffffffff8ab89f892882865864863fff8758628338498338aa89e89188186186085ffff87485e8328488328a989d89088085d85c85bfff87385a831847831ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff74673972d72270a709708fff7167076e26f26e274573872c721706705704fff7157036e16f16e174473772b720702701700fff7146ff6e0
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff97c977971969957956955fff96395494794e947
            else
              if p < 114 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7b17a279377874e74d74cfff75d74b72f73b72f7b07a179277774a749748fff75c74772e73a72effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x9c3fff9c79c29be9c09befffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff99a99799198d985984983fff98998297897d978950949941938926925924fff92f92391191a9118c78bb8af8a3889888887fff89688686c87986cfffffffffffffffffffffffffffffffffffffff86b84d838828808807806fff8188057e27f27e286a84c837827804803802fff8178017e17f17e1ffffffffffff
      else
        if p < 123 then
          if p < 119 then
            if p < 117 then
              if p < 116 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffa5aa55a50a4ba41a40a3ffffa46a3ea28a2da28a59a54a4fa4aa3da3ca3bfffa45a3aa27a2ca27a58a53a4ea49a39a38a37fffa44a36a26a2ba26a57a52a4da48a35a34a33fffa43a32a25a2aa25ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9f89f59f29ef9e99e89e7fff9ec9e69dd9e09dd9f79f49f19ee9e59e49e3fff9eb9e29dc9df9dc9cf9cd9cb9c99c59c4
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb30b2db29b23b1bb1ab19fffb1fb18b0ab0eb0aacaac5ac0abbab1ab0aaffffab6aaea9baa0a9bfffffffffffffffffffffffffffffffffffffffac9ac4abfabaaadaacaabfffab5aaaa9aa9fa9aac8ac3abeab9aa9aa8aa7fffab4aa6a99a9ea99ac7ac2abdab8aa5aa4aa3fffab3aa2a98a9da98ffffffffffffffffffffffff
            else
              if p < 118 then
                0xacbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa56a51a4ca47a31a30a2ffffa42a2ea24a29a24a15a12a0ba08a02a01a00fffa059ff9f99fc9f99ea9e19de9db9d79d69d5fff9d99d49d09d29d0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffb7eb7ab76b72b6ab69b68fffb6eb67b56b5ab56b7db79b75b71b66b65b64fffb6db63b55b59b55b7cb78b74b70b62b61b60fffb6cb5fb54b58b54b7bb77b73b6fb5eb5db5cfffb6bb5bb53b57b53ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb2fb2cb28b22b17b16b15fffb1eb14b09b0db09b2eb2bb27b21b13b12b11fffb1db10b08b0cb08af4af0ae6ae2ad8ad7ad6fffaddad5acbad0
          else
            if p < 121 then
              if p < 120 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc20c1fc1dc19c15c14c13fffc17c12c0ec10c0ebdcbd8bd4bd0bc8bc7bc6fffbccbc5bb4bb8bb4fffffffffffffffffffffffffffffffffffffffbdbbd7bd3bcfbc4bc3bc2fffbcbbc1bb3bb7bb3bdabd6bd2bcebc0bbfbbefffbcabbdbb2bb6bb2bd9bd5bd1bcdbbcbbbbbafffbc9bb9bb1bb5bb1ffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5a259b58f58256b56a569fff57956855555d5555a159a58e581567566565fff57856455455c55452651d5084fd4e74e64e5fff4f24e44ce4d94ceffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 122 then
                0xffffffffffffffffff7c87b57a679776a769768fff77c76773f75273f7c77b47a5796766765764fff77b76373e75173e7c67b37a4795762761760fff77a75f73d75073dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff67a66e66465963d63c63bfff64863a61762661767966d663658639638637fff64763661662561667866c662657635634633fff64663261562461567766b66165663163062ffff64562e614623614fffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9129098f98ed8cb8ca8c9fff8d68c88b08bc8b07c97b67a779876e76d76cfff77d76b740753740fffffffffffffffffffff
        else
          if p < 127 then
            if p < 125 then
              if p < 124 then
                0xffffff7db7cd7ba7ab78d78c78bfff79c78a7577727577da7cc7b97aa789788787fff79b7867567717567d97cb7b87a9785784783fff79a7827557707557d87ca7b77a878178077ffff79977e75476f754ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff68c67c67066665064f64efff65b64d62863f62868b67b66f66564c64b64afff65a64962763e6275f25eb5e45de5cb5ca5c9fff5d45c85b85c05b8fffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9a59a39a099b995994993fff99899298a98e98a91f91690d8fe8e78e68e5fff8f48e48c18d08c1fffffffffffffffffffffffffffffffffffffff91e91590c8fd8e38e28e1fff8f38e08c08cf8c091d91490b8fc8df8de8ddfff8f28dc8bf8ce8bf91c91390a8fb8db8da8d9fff8f18d88be8cd8beffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 126 then
                0x6b96ae694693692fff6a069167267e6726ce6c36b86ad69068f68efff69f68d67167d671fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5cc65c65164061c61b61afff62961960760f607ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffff20b20302b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b028ffffffffffffffffffffffff0af0ac02b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b028ffffffffffffffffffffffff00c009fff6cf6c4
          else
            if p < 129 then
              if p < 128 then
                0x028ffffffffffffffffffffffffffffffffffff67f673ffffff610608ffffff5c15b902b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4da4cf02b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b028fffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b028ffffffffffffffffffffffffffffffffffffffffffffffff2c22b6ffffffffffffffffff23c232ffffff1ec1d902b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b
            else
              if p < 130 then
                0x028ffffffffffffffffffffffff9c19bf02b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b028ffffffffffffffffffffffffffffffffffff7f37e3ffffffffffffffffff73c730ffffffffffffffffffffffffffffffffffffffffffffffff58957e02b028fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 131 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4da4cf02b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3e23d602b028ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02b
                else
                  0x6a1037fffffffffffffff67f673ffffff610608ffffff5c15b902b028fffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private def repPage (p : Nat) : Nat :=
  if p < 12 then
    if p < 6 then
      if p < 3 then
        if p < 1 then
          0x0006007d000434572e3234562e3134552e3034542e2f344f2e2a345334523451344e2e2e2e2d2e2c2e29344c2e27344b2e2609ad09340438016204390163007c0003344a2e2534492e2434482e2334472e2234422e1d34463445344434412e212e202e1f2e1c343f2e1a343e2e1909ac09330432015c0433015d007b0002343d2e18343c2e17343b2e16343a2e15343541a42e10343934383437343400052e142e132e122e0f34323f0e2e0d34313f0d2e0c09ab0932042c0156042d0157007a000134302e0b342f2e0a342e2e09342d2e0834282e03342c342b342a34272e072e062e052e023f0434252e003f0334242dff0931015001510152015301540000
        else
          if p < 2 then
            0x000918f62f9f2e802e73008809512e7f2e72008702102e7e2e7118d702112e7d2e7018d600202e782e6b18d418d218d52f9e2e7c2e7b2e7a2e772e6f2e6e2e6d2e6a18d32f9d2e752e6818cb2f9c2e742e6718cc2f9b093918cd2f96018000862f9a2f992f982f95018100852f93000818a12f922e6618a009502e65189e189c189f020a2e64189d020b2e631895001f2e5e1896001e2e622e612e602e5d18973f402e5b00843f3f2e5a00830938185e017a185d017b185b185a185c017c1859017d1852017e1853017f1854000700820b5700810b5618350b540b520b5518340b531832183018330b4b18310b4c18290b4d182a0b4e182b0b4f00800b50007f
          else
            0x000f000e000d196f00242ece2ec12eb42ea7197000222ecd2ec02eb32ea619712fb82ecc2ebf2eb22ea519722fb72ecb2ebe2eb12ea4008c2fb62ec62eb92eac2e9f008b2fb52eca2ec92ec82ec52ebd2ebc2ebb2eb82eb02eaf2eae2eab2ea32ea22ea12e9e19432fb02ec32eb62ea92e9c19422fb42fb32fb22faf2ec22eb52ea82e9b1940193e19412fad093d093c193f2fac01980192193709520199019319380216000c000b193902170bde0bb6008a00210bdd0bb500892fab0bdb0bd90bdc0bb30bb20bb419002faa0bda0bb118ff2fa90bd20baa18fd18fc18fe2fa80bd30bab18fb2fa30bd40bac18f42fa72fa62fa52fa20bd50bad18f52fa0000a
      else
        if p < 4 then
          0x2f002ef300a5352c09562f262f0c2eff2ef200a43530352f352e352b022e2f212f072efa2eed404c3529022f2f252f242f232f202f0b2f0a2f092f062efe2efd2efc2ef92ef12ef02eef2eec404b352802302f1e2f042ef72eea09be02312f1d2f032ef62ee9049e0232094d09430942049f023301f801bc01b604a0002501f901bd01b704a10e81001c0012001104a20e800d8e0c730c5804a30e7e0e7c0e7f0d8d0c720c57008d0e7d0d8b0d890d8c0c700c6f0c710c550c5619790e750d8a0c6e0c610c5319780e760d820c670c590c4c1976197419770e770d830c680c5a0c4d19750e780d840c690c5b0c4e196d0e790d850c6a0c5c0c4f196e0e7a0010
        else
          if p < 5 then
            0x3539312109570d4b0d3d0cdf054936843677354a354935483545353d353c353b3538311c02340d4a0d3c0cde054a36833676354335363120311f311e311b02350d480d470d490d3a0d380d3b0cdc0cdb0cdd00a9367e367135423535311900260d460d390cda00a6368236813680367d367536743673367009bf31182fec0b3e0d3f0d310cd34050367b366e04a4096e2feb0b3f0d400d320cd4404f367a366d04a502be2fea0b400d410d330cd509d6008e02bf2fe90b410d420d340cd6052e3534003d2fe40017001500140013052f3533003c2fe82fe72fe62fe32f292f0f2f022ef5053035323f7c2fe12f282f0e2f012ef4053135313f7b2fe02f272f0d
          else
            0x0d722f34056a36c536ab1bf11bf219f419cc3126002800270d700d6e0d712f33056b36c436aa1bfd1bef19f519cd312530062ff90d6f2f2e00af36bf36a51bf51be819f619ce096f30052ff80d672f322f312f302f2d00aa36c336c236c136be36a936a836a736a41bf61be919f719cf02c430042ff70d682f2b405836bc36a21bf71bea0090008f02c530032ff60d692f2a405736bb36a11bf81beb354e3541003e2ffe2ff10d6a094709da1bf91bec354d354031243002300130002ffd2ff52ff42ff32ff00d350d6b01d4054600a800a7354c353f31232ffb2fee0d360d6c01d5054736863679354b353e31222ffa2fed001a001900160548368536783546
    else
      if p < 9 then
        if p < 7 then
          0x359735963593358b358a35893586357e357d357c357935713570356f356c3132095b095a00b01cf41cb1359135843577356a0970024c024636ee1cf31cb0359035833576356902ca024d024736ed1cf11cef1cf21cae1cad1caf09c309c202cb002a00290ce036ec1cf01cac04bc04b6003f0f080ee00ce136eb1ce81ca504bd04b731310f070edf0ce236e61ce91ca60092009131300f050f030f060edd0edc0ede0ce336ea36e936e836e51cea1ca71a0019d8312f0f040edb001836e300ad00ab19ff19d7312e0efc0ed42f3636e236c736ad19fd19fb19fe19d519d419d631290efd0ed52f3509e036c636ac1bf319fc19d3312d312c312b31280efe0ed6
        else
          if p < 8 then
            0x0f930f850f7836fa1ba51a8a1a7c1a6f0042002e002d002c002b36f91ba61a8b1a7d1a70004030543047303a302d36f81c5f1ba71a8c1a7e1a71313e305330463039302c36f31c5d1c5e0096009500940093313d305230453038302b36f736f636f536f21c691c5b359c358f35823575313c305130443037302a36f01c611c54359b358e35813574313b304c303f3032302536ef1c621c55359a358d3580357331363050304f304e304b304330423041303e3036303530343031302930283027302409e11c631c563599358c357f3572313a3139313831353049303c302f302205701c641c5735943587357a356d31333048303b302e3021057100ae00ac3598
          else
            0x35f235f135ee35d935d835d735d435cc35cb35ca35c735bf35be35bd35ba02e730a33089307c306f370635ec35d235c535b80043096b09610960370535eb35d135c435b711ab02ac0270026a370009d309c909c811aa02ad0271026b37043703370236ff051c04e004da11a811a611a9003a0030002f36fd051d04e104db11a710b80f9d0f8236fc00a200980097119f10b70f9c0f8109e21bb01a951a7a11a010b510b310b60f9a0f990f9b0f7f0f8005761baf1a941a7911a110b40f980f8b0f7d05771bad1bab1bae1a921a911a931a771a7811a210ac0f910f830f7600b11bac1a901a831a7511a310ad0f920f840f7736fb1ba41a891a7b1a6e11a410ae
      else
        if p < 10 then
          0x1afc1447316f0e681069105b0ffd1dad19601b611b531af5005b316a0e69106a105c0ffe1da519611b621b541af6005a316e316d316c31690e6a106b105d0fff1da619621b631b551af73fb8316700350033003200311da719631b641b561af83fb7316630af30953088307b1da8009d009b009a0099097430ae30943087307a1da935f735dd35d035c302e230ad3093308630791daa35f635dc35cf35c202e330ac30923085307800b435f535db35ce35c102e430a7308d3080307300b235f435da35cd35c002e530ab30aa30a930a630913090308f308c308430833082307f3077307630753072370835ef35d535c835bb02e630a4308a307d3070370735f3
        else
          if p < 11 then
            0x30b4409b37301b9135fc037d31843177109130b830b730b630b309e61b89360035ff35fe35fb005c3188318731863183317b317a31793176109230b1058e1b8a35f9144e31813174109330b0058f1b8b35f8144d31803173105e1094096505901b8c09cd144b1449144c0975105f1095028805911b571b8d04f8144a02e810601096028905921b581b8e04f9144202e9003800370034059300a0009f009c1443004410751067100900b51b6d1b5f1b01144431721074106610081db11b6c1b5e1b00144531711072107110731064106210651006100510071db01b6a1b691b6b1b5c1b5a1b5d1afe1afd1aff144631701070106310041dae1dac1daf1b681b5b
          else
            0x005d030102fb208e375237513750374d3745374437433740040832b70048004700d0374b373e040932b61232120a00cf374a373d040a32b512311209206f09e7040b32b4122f122d1230120712061208206e0594007432af122e1205206c206a206d05951b02007332b332b232b132ae122611fe100a206b00b61b033fea32ac122711ff100b2063373c1b043fe932ab12281200100c2064373b1b05098d1229120100362065373a009e03780046004530bc00ce373936040379318c317f30bb00cd37343603037a318b317e109c30ba00cc37383737373637331b943602037b318a317d109a1098109b30b9409c37311b921b901b933601037c3189317c1099
  else
    if p < 18 then
      if p < 15 then
        if p < 13 then
          0x3ff23418340b32d032c331da31cd31c031b320d01e341e0b3ff13417340a32cf32c231d931cc31bf31b220d11e2c1e0409a732ce32c131d831cb31be31b100d21e2d1e05041433e132c932bc31d731ca31bd31b000d11e2e1e06041533e032cd32cc32cb32c832c032bf32be32bb31d231c531b831ab209800b800b7041633df32c632b931d631d531d431d131c931c831c731c431bc31bb31ba31b731af31ae31ad31aa209737563749007633da32c532b831cf31c231b531a820952094209637553748007533de33dd33dc33d9098e31ce31c131b431a72093375437473fee33d7037e09790978208c375337463fed33d6037f030002fa208d374e374109a5
        else
          if p < 14 then
            0x37813779377837773774170016f314d414ac13e212c712ac064a3799378c377f3772170116f414d214d014d314aa14a914ab13e112c612ab064b3798378b377e37710079007814d114a813df13dd13e012c412c312c512a912aa00d409eb09ea3423341614c914a113de12c212b512a700d305ac05a63422341514ca14a213d612bb12ad12a020db05ad05a73421341414cb14a313d712bc12ae12a120da00ba00b93420341314cc14a413d812bd12af12a220d820d620d91e381e1041a5341b340e005f005e13d912be12b012a320d71e371e0f0077341f341e341d341a341234113410340d32d132c4004c004b004a004920cf1e351e331e361e0d1e0c1e0e
          else
            0x32f232ef322d3213320631f9066438e638d91fde1ec31eb51ea83314330732fa32ed32313230322f322c3217321632153212320a32093208320531fd31fc31fb31f800d838e138d400be00bd00bc00bb3313330632f932ec322a3210320331f600d538e538e438e338e038d838d738d638d337a43797378a377d099209913229320f320231f540ae38de38d137a337963789377c039603900989097f097e40ad38dd38d037a237953788377b16fe0397039103600324031e0a0537a137943787377a16fc16fd0061006003610325031f0648379c378f37823775170816fa14d514ad0058004e004d064937a0379f379e379b379337923791378e378637853784
      else
        if p < 16 then
          0x20de060d05d105cb167c156115531546119413951387132940b63912390520ec20df00ca00c000bf0065006400630062119513961388132a40b53911390420ed20e01fe81ecd1eb2331f3312330532f8005300510050004f0a0920ee20e11fe71ecc1eb1331e3311330432f73235321b320e3201066000d700d61fe51fe31fe61eca1ec91ecb1eaf1eb0331d3310330332f63234321a320d3200066138e938dc1fe41ec81ebb1ead331c330f330232f532333219320c31ff066238e838db1fdc1ec11eb31ea63317330a32fd32f032323218320b31fe066338e738da1fdd1ec21eb41ea7331b331a33193316330e330d330c33093301330032ff32fc32f432f3
        else
          if p < 17 then
            0x1685156a154f005600550052392c00db00da37f737dd37d037c316841569154e139f13911333392b391d391037fb37fa37f937f637e137e037df37dc37d437d337d237cf37c737c637c537c2168216801683156715661568154c154d139e139013320a0d391c390f20e837f437da37cd37c0168115651558154a139c139b139d138e138c138f1330132f13310678391b390e20e620e737f337d937cc37bf1679155e15501543139a138d132e0679391a390d20f220e409fb09f109f0167a155f15511544119213931385132700dc3915390820ea20dd060c05d005ca167b156015521545119313941386132800d93919391839173914390c390b390a390720eb
          else
            0x1f373377335d3350334313c63240067e1fa01f931f3433723358334b333e13c413c213c5323f067f1d981f991f8b1f2d3376337533743371335c335b335a3357334f334e334d334a334233413340333d13c3323a00dd1d991f9a1f8c1f2e336f33553348333b13bb323e323d323c3239393721541d9a1f9b1f8d1f2f336e33543347333a13bc323739362152215300c500c300c200c109a20998099713bd32363935215e215037ff37e537d837cb03f603ba03b413be098339342156214937fe37e437d737ca03f703bb03b5138913bf033c392f2157214a37fd37e337d637c9007100670066138a13c0033d393339323931392e2158214b37fc37e237d537c8
    else
      if p < 21 then
        if p < 19 then
          0x166203d23946380c162d166303d33945380b006f006e006b0a0f1fcc380a1642163415d606841fca1fc81fcb38091641163315d506851fc93804163f163e16401631162f163215d315d215d400de1fc13808380738063803163d163015d139441fc2380114351636162815ca39431fc3380014361637162915cb133439421f8e1fc409f514371638162a15cc133539411f8f1fc505e814381639162b15cd1336393c1f901fc605e9006c006a0069006813373940393f393e393b00c800c700c4337a336033533346005439391fa51f971f393379335f33523345324239381fa41f961f383378335e3351334432410a0e1fa21fa11fa31f941f921f951f361f35
        else
          if p < 20 then
            0x3ac122ed22c53abf00e500e43abe399f39920a2c399e39910732399d39900733399c398f00fb3997398a3abd399b399a39993996398e398d398c39893abc399439873abb399339863aba0a143ab506a23ab93ab83ab73ab406a33ab200e33ab139850a2b3984072c3983072d398200fa397d00f939813980397f397c40f6397a40f539790a13069c069d069e069f06a006a100e22270226f226d226b226e226c15d7226415d8226515d9226615da2267006d226833872269338600e11669338500df166716651668338439511666337f3950165e338333823381337e394f1f3a165f337c394e1f3b1660337b39491f3c1661099c394d394c394b394800c6162c
          else
            0x238b2370258f24a424a224a523892388238a236e236f259024a32387237a236c2591249b2380237223652592249c2381237323662593249d23822374236700ff00eb00ea00e900e800fd39ed39e039d339c63ad739ec39df39d239c53ad639eb39de39d139c43ad539ea39dd39d039c33ad439e539d839cb39be3acf39e939e839e739e439dc39db39da39d739cf39ce39cd39ca39c239c139c039bd3ad33ad23ad13ace39e239d539c839bb3acc39e139d439c739ba3acb0a180a170a2d06ba06b4073806bb06b5073900e700e600fc22f722cf3aca22f622ce3ac922f422f222f522cc22cb22cd3ac822f322ca3ac722eb22c33ac222ec22c43ac63ac53ac4
      else
        if p < 23 then
          if p < 22 then
            0x244f248506f7075700f500f400f101012464245623f83b0b2463245523f73b0a24612460246224532451245423f523f423f63b09245f245223f33b0822572458244a23ec3b0322582459244b23ed3b073b063b053b022259245a244c23ee3b0000f200f000ef00ee3aff3a483a2e3a213a140a313a473a2d3a203a1307503a463a2c3a1f3a1207513a453a2b3a1e3a1107523a403a263a193a0c07533a443a433a423a3f3a2a3a293a283a253a1d3a1c3a1b3a183a103a0f3a0e3a0b07543a3d3a233a163a0907553a3c3a223a153a0801000a280a1e0a1d259a071a06de06d82599071b06df06d925972595259800f700ed00ec259624a7238c2371258e24a6
          else
            0x01063b733b663b593b4c3b723b653b583b4b3b713b643b573b4a3b703b633b563b493b6b3b5e3b513b443b6f3b6e3b6d3b6a3b623b613b603b5d3b553b543b533b503b483b473b463b433b683b5b3b4e3b413b673b5a3b4d3b400a360a35076e0768076f076901050104262125f9262025f8261e261c261f25f625f525f7261d25f4261525ed23f9261625ee23fa261725ef23fb261825f000f3010301023a553b253b183a543b243b17248b3a533b233b1624892487248a3a523b223b1524883a4d3b1d3b1024803a513a503a4f3a4c3b213b203b1f3b1c3b143b133b123b0f24813a4a3b1a3b0d24823a493b193b0c244d24830a220a32244e248406f60756
        else
          if p < 24 then
            0x278d277f2721278b278a278c277d277b277e271f271e27202789277c271d25812782277427162582278327752717258327842776271825842785277727190110010e010d010c3bce3bb43ba73b9a3bcd3bb33ba63b993bcc3bb23ba53b983bcb3bb13ba43b973bc63bac3b9f3b923bca3bc93bc83bc53bb03baf3bae3bab3ba33ba23ba13b9e3b963b953b943b913bc33ba93b9c3b8f3bc23ba83b9b3b8e0a460a3c0a3b07ce0792078c07cf0793078d0115010b010a27d126b6269b27d026b5269a27ce27cc27cf26b326b226b42698269927cd26b126a4269627c526aa269c268f27c626ab269d269027c726ac269e269127c826ad269f2692010901080107
          else
            0x272327242725272601113bdb3bda27b53bd927b327b127b43bd827b23bd327aa3bd73bd63bd53bd227ab3bd027ac3bcf27ad0a40277827ae07aa277927af07ab01130112010f278e27802722


private def classNumber (q : Fin (original.states + 1)) : Nat :=
  Nat.shiftRight (classPage (q.val / 128)) (12 * (q.val % 128)) % 4096

private abbrev live (q : Fin (original.states + 1)) : Prop := classNumber q < 3110

private def image (q : Fin (original.states + 1)) : Fin 3110 :=
  if h : live q then ⟨classNumber q, h⟩ else 0

private def representative (c : Fin 3110) : Fin (original.states + 1) :=
  let x := Nat.shiftRight (repPage (c.val / 128)) (16 * (c.val % 128)) % 65536
  ⟨x % (original.states + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def successorOK : Instruction (original.states + 1) → Bool
  | .halt _ => true
  | .step _ _ q => decide (live q)

/-- Check the actual controller's instruction, including the decision at a
halt and all three fields at a move. A representative agrees with itself. -/
private def edgeOK (q : Fin (original.states + 1)) (a : Symbol) : Bool :=
  let i := original.code q a
  successorOK i &&
    (if q = representative (image q) then true
     else decide ((original.code (representative (image q)) a).mapState image = i.mapState image))

private def rowOK (n : Nat) : Bool :=
  if h : n < original.states + 1 then
    let q : Fin (original.states + 1) := ⟨n, h⟩
    if live q then
      edgeOK q .blank && edgeOK q (.bit false) && edgeOK q (.bit true) && edgeOK q .sep
    else true
  else false

private def Checked (lo width : Nat) : Prop := ∀ i, i < width → rowOK (lo + i) = true

private theorem block (lo width : Nat)
    (h : (List.range width).all (fun i => rowOK (lo + i)) = true) : Checked lo width :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem join (lo left right : Nat)
    (h₁ : Checked lo left) (h₂ : Checked (lo + left) right) :
    Checked lo (left + right) := by
  intro i hi
  by_cases h : i < left
  · exact h₁ i h
  · have eq : lo + i = lo + left + (i - left) := by omega
    rw [eq]
    exact h₂ (i - left) (by omega)

-- Divide the kernel checks into bounded intervals. Their union is the
-- entire original control index space, including the unused product slots.
private theorem allRows : Checked 0 16806 :=

  (join 0 8448 8358
    (join 0 4224 4224
      (join 0 2048 2176
        (join 0 1024 1024
          (join 0 512 512
            (join 0 256 256
              (join 0 128 128
                (block 0 128 (by decide +kernel))
                (block 128 128 (by decide +kernel)))
              (join 256 128 128
                (block 256 128 (by decide +kernel))
                (block 384 128 (by decide +kernel))))
            (join 512 256 256
              (join 512 128 128
                (block 512 128 (by decide +kernel))
                (block 640 128 (by decide +kernel)))
              (join 768 128 128
                (block 768 128 (by decide +kernel))
                (block 896 128 (by decide +kernel)))))
          (join 1024 512 512
            (join 1024 256 256
              (join 1024 128 128
                (block 1024 128 (by decide +kernel))
                (block 1152 128 (by decide +kernel)))
              (join 1280 128 128
                (block 1280 128 (by decide +kernel))
                (block 1408 128 (by decide +kernel))))
            (join 1536 256 256
              (join 1536 128 128
                (block 1536 128 (by decide +kernel))
                (block 1664 128 (by decide +kernel)))
              (join 1792 128 128
                (block 1792 128 (by decide +kernel))
                (block 1920 128 (by decide +kernel))))))
        (join 2048 1024 1152
          (join 2048 512 512
            (join 2048 256 256
              (join 2048 128 128
                (block 2048 128 (by decide +kernel))
                (block 2176 128 (by decide +kernel)))
              (join 2304 128 128
                (block 2304 128 (by decide +kernel))
                (block 2432 128 (by decide +kernel))))
            (join 2560 256 256
              (join 2560 128 128
                (block 2560 128 (by decide +kernel))
                (block 2688 128 (by decide +kernel)))
              (join 2816 128 128
                (block 2816 128 (by decide +kernel))
                (block 2944 128 (by decide +kernel)))))
          (join 3072 512 640
            (join 3072 256 256
              (join 3072 128 128
                (block 3072 128 (by decide +kernel))
                (block 3200 128 (by decide +kernel)))
              (join 3328 128 128
                (block 3328 128 (by decide +kernel))
                (block 3456 128 (by decide +kernel))))
            (join 3584 256 384
              (join 3584 128 128
                (block 3584 128 (by decide +kernel))
                (block 3712 128 (by decide +kernel)))
              (join 3840 128 256
                (block 3840 128 (by decide +kernel))
                (join 3968 128 128
                  (block 3968 128 (by decide +kernel))
                  (block 4096 128 (by decide +kernel))))))))
      (join 4224 2048 2176
        (join 4224 1024 1024
          (join 4224 512 512
            (join 4224 256 256
              (join 4224 128 128
                (block 4224 128 (by decide +kernel))
                (block 4352 128 (by decide +kernel)))
              (join 4480 128 128
                (block 4480 128 (by decide +kernel))
                (block 4608 128 (by decide +kernel))))
            (join 4736 256 256
              (join 4736 128 128
                (block 4736 128 (by decide +kernel))
                (block 4864 128 (by decide +kernel)))
              (join 4992 128 128
                (block 4992 128 (by decide +kernel))
                (block 5120 128 (by decide +kernel)))))
          (join 5248 512 512
            (join 5248 256 256
              (join 5248 128 128
                (block 5248 128 (by decide +kernel))
                (block 5376 128 (by decide +kernel)))
              (join 5504 128 128
                (block 5504 128 (by decide +kernel))
                (block 5632 128 (by decide +kernel))))
            (join 5760 256 256
              (join 5760 128 128
                (block 5760 128 (by decide +kernel))
                (block 5888 128 (by decide +kernel)))
              (join 6016 128 128
                (block 6016 128 (by decide +kernel))
                (block 6144 128 (by decide +kernel))))))
        (join 6272 1024 1152
          (join 6272 512 512
            (join 6272 256 256
              (join 6272 128 128
                (block 6272 128 (by decide +kernel))
                (block 6400 128 (by decide +kernel)))
              (join 6528 128 128
                (block 6528 128 (by decide +kernel))
                (block 6656 128 (by decide +kernel))))
            (join 6784 256 256
              (join 6784 128 128
                (block 6784 128 (by decide +kernel))
                (block 6912 128 (by decide +kernel)))
              (join 7040 128 128
                (block 7040 128 (by decide +kernel))
                (block 7168 128 (by decide +kernel)))))
          (join 7296 512 640
            (join 7296 256 256
              (join 7296 128 128
                (block 7296 128 (by decide +kernel))
                (block 7424 128 (by decide +kernel)))
              (join 7552 128 128
                (block 7552 128 (by decide +kernel))
                (block 7680 128 (by decide +kernel))))
            (join 7808 256 384
              (join 7808 128 128
                (block 7808 128 (by decide +kernel))
                (block 7936 128 (by decide +kernel)))
              (join 8064 128 256
                (block 8064 128 (by decide +kernel))
                (join 8192 128 128
                  (block 8192 128 (by decide +kernel))
                  (block 8320 128 (by decide +kernel)))))))))
    (join 8448 4224 4134
      (join 8448 2048 2176
        (join 8448 1024 1024
          (join 8448 512 512
            (join 8448 256 256
              (join 8448 128 128
                (block 8448 128 (by decide +kernel))
                (block 8576 128 (by decide +kernel)))
              (join 8704 128 128
                (block 8704 128 (by decide +kernel))
                (block 8832 128 (by decide +kernel))))
            (join 8960 256 256
              (join 8960 128 128
                (block 8960 128 (by decide +kernel))
                (block 9088 128 (by decide +kernel)))
              (join 9216 128 128
                (block 9216 128 (by decide +kernel))
                (block 9344 128 (by decide +kernel)))))
          (join 9472 512 512
            (join 9472 256 256
              (join 9472 128 128
                (block 9472 128 (by decide +kernel))
                (block 9600 128 (by decide +kernel)))
              (join 9728 128 128
                (block 9728 128 (by decide +kernel))
                (block 9856 128 (by decide +kernel))))
            (join 9984 256 256
              (join 9984 128 128
                (block 9984 128 (by decide +kernel))
                (block 10112 128 (by decide +kernel)))
              (join 10240 128 128
                (block 10240 128 (by decide +kernel))
                (block 10368 128 (by decide +kernel))))))
        (join 10496 1024 1152
          (join 10496 512 512
            (join 10496 256 256
              (join 10496 128 128
                (block 10496 128 (by decide +kernel))
                (block 10624 128 (by decide +kernel)))
              (join 10752 128 128
                (block 10752 128 (by decide +kernel))
                (block 10880 128 (by decide +kernel))))
            (join 11008 256 256
              (join 11008 128 128
                (block 11008 128 (by decide +kernel))
                (block 11136 128 (by decide +kernel)))
              (join 11264 128 128
                (block 11264 128 (by decide +kernel))
                (block 11392 128 (by decide +kernel)))))
          (join 11520 512 640
            (join 11520 256 256
              (join 11520 128 128
                (block 11520 128 (by decide +kernel))
                (block 11648 128 (by decide +kernel)))
              (join 11776 128 128
                (block 11776 128 (by decide +kernel))
                (block 11904 128 (by decide +kernel))))
            (join 12032 256 384
              (join 12032 128 128
                (block 12032 128 (by decide +kernel))
                (block 12160 128 (by decide +kernel)))
              (join 12288 128 256
                (block 12288 128 (by decide +kernel))
                (join 12416 128 128
                  (block 12416 128 (by decide +kernel))
                  (block 12544 128 (by decide +kernel))))))))
      (join 12672 2048 2086
        (join 12672 1024 1024
          (join 12672 512 512
            (join 12672 256 256
              (join 12672 128 128
                (block 12672 128 (by decide +kernel))
                (block 12800 128 (by decide +kernel)))
              (join 12928 128 128
                (block 12928 128 (by decide +kernel))
                (block 13056 128 (by decide +kernel))))
            (join 13184 256 256
              (join 13184 128 128
                (block 13184 128 (by decide +kernel))
                (block 13312 128 (by decide +kernel)))
              (join 13440 128 128
                (block 13440 128 (by decide +kernel))
                (block 13568 128 (by decide +kernel)))))
          (join 13696 512 512
            (join 13696 256 256
              (join 13696 128 128
                (block 13696 128 (by decide +kernel))
                (block 13824 128 (by decide +kernel)))
              (join 13952 128 128
                (block 13952 128 (by decide +kernel))
                (block 14080 128 (by decide +kernel))))
            (join 14208 256 256
              (join 14208 128 128
                (block 14208 128 (by decide +kernel))
                (block 14336 128 (by decide +kernel)))
              (join 14464 128 128
                (block 14464 128 (by decide +kernel))
                (block 14592 128 (by decide +kernel))))))
        (join 14720 1024 1062
          (join 14720 512 512
            (join 14720 256 256
              (join 14720 128 128
                (block 14720 128 (by decide +kernel))
                (block 14848 128 (by decide +kernel)))
              (join 14976 128 128
                (block 14976 128 (by decide +kernel))
                (block 15104 128 (by decide +kernel))))
            (join 15232 256 256
              (join 15232 128 128
                (block 15232 128 (by decide +kernel))
                (block 15360 128 (by decide +kernel)))
              (join 15488 128 128
                (block 15488 128 (by decide +kernel))
                (block 15616 128 (by decide +kernel)))))
          (join 15744 512 550
            (join 15744 256 256
              (join 15744 128 128
                (block 15744 128 (by decide +kernel))
                (block 15872 128 (by decide +kernel)))
              (join 16000 128 128
                (block 16000 128 (by decide +kernel))
                (block 16128 128 (by decide +kernel))))
            (join 16256 256 294
              (join 16256 128 128
                (block 16256 128 (by decide +kernel))
                (block 16384 128 (by decide +kernel)))
              (join 16512 128 166
                (block 16512 128 (by decide +kernel))
                (join 16640 128 38
                  (block 16640 128 (by decide +kernel))
                  (block 16768 38 (by decide +kernel))))))))))

private theorem checkedEdge (q : Fin (original.states + 1)) (hq : live q) (a : Symbol) :
    edgeOK q a = true := by
  have hi : q.val < 16806 := q.isLt
  have row := allRows q.val hi
  simp only [Nat.zero_add, rowOK, dite_eq_left q.isLt, Fin.eta, if_pos hq,
    Bool.and_eq_true] at row
  cases a with
  | blank => exact row.1.1.1
  | bit b =>
    cases b
    · exact row.1.1.2
    · exact row.1.2
  | sep => exact row.2

/-- The input data are checked against the original instruction table before
they are used as a proof-carrying control quotient. -/
def certificate : QuotientTable original where
  live := live
  image := image
  representative := representative
  startLive := by decide +kernel
  startZero := by decide +kernel
  closed := by
    intro q hq a w d next hs
    have h := checkedEdge q hq a
    simp only [edgeOK, Bool.and_eq_true, hs, successorOK, decide_eq_true_eq] at h
    exact h.1
  agrees := by
    intro q hq a
    by_cases eq : q = representative (image q)
    · rw [← eq]
    · have h := checkedEdge q hq a
      simp only [edgeOK, Bool.and_eq_true, if_neg eq, decide_eq_true_eq] at h
      exact h.2

def compact : Machine := quotientMachine original certificate

/-- The word table has 3110 states, four symbols per state and two words per
instruction. The loader here starts from the home tape, not the bit loader. -/
def network : WordNetwork.Program 3110 := WordNetwork.compile compact (by decide)

def source (r : Redex) : Complexity.Config original :=
  ⟨original.start, Complexity.StackEncoding.homeTape (entry r).registers⟩

def load (r : Redex) : WordNetwork.Config :=
  WordNetwork.encodeConfig compact (by decide) ⟨0, (source r).tape⟩

def capacity (r : Redex) : Nat :=
  (inputWord r).length + (outputWord r).length + 1 + cost r

def budget (r : Redex) : Nat :=
  cost r * Complexity.StackSimulation.instructionBudget machine (capacity r)

private theorem room_of_prefix (src pre out : List Bool) (bit : Bool) (fuel : Nat)
    (h : pre.length ≤ out.length) :
    Complexity.StackSimulation.Room (slots src pre.reverse [] [bit] []) fuel
      (src.length + out.length + 1 + fuel) := by
  intro j
  unfold slots
  split
  · omega
  · split
    · simp only [List.length_reverse]
      omega
    · split
      · simp only [List.length_nil]
        omega
      · split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem room (r : Redex) :
    Complexity.StackSimulation.Room (entry r).registers (cost r) (capacity r) := by
  cases r with
  | k pre x y b a tail =>
    apply room_of_prefix
    simp only [outputWord, List.length_append]
    omega
  | s pre x h g c b a tail =>
    apply room_of_prefix
    simp only [outputWord, List.length_append]
    omega

private theorem original_output (r : Redex) (fuel : Nat) (enough : budget r ≤ fuel) :
    ∃ t : Tape, Complexity.run original fuel (source r) = some (true, t) ∧
      t.output = outputWord r := by
  have stack := TypedSKRootRewrite.rewrite_run (cost r) r
  rw [if_pos (Nat.le_refl _)] at stack
  have sim := Complexity.StackSimulation.controller_simulates machine (cost r) (entry r)
    (true, slots (outputWord r) [] [] [] []) stack (capacity r) (room r)
    (source r).tape (Tape.Equivalent.refl _)
  obtain ⟨time, ⟨decision, t⟩, bound, run, observed⟩ := sim
  have yes : decision = true := observed.1
  subst decision
  exact ⟨t, Complexity.run_mono original (Nat.le_trans bound enough) (source r)
    (true, t) run, observed.2⟩

abbrev Observation := Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape))

/-- The first clause compares whole tapes at identical physical fuel, including
exhaustion. The second gives a sufficient fuel budget for the stack result. -/
def Matches (fuel : Nat) (r : Redex) (observed : Observation) : Prop :=
  observed = (Complexity.run original fuel (source r)).map
    (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) ∧
  (budget r ≤ fuel → ∃ t : Tape,
    observed = some (.inr (true, WordNetwork.encodeTape t)) ∧ t.output = outputWord r)

/-- From the home tape of every selected K or S redex, the word network has
the original controller's complete observation at every fuel. At the stated
bound the returned head exposes the contracted stream. -/
theorem network_run (fuel : Nat) (r : Redex) :
    Matches fuel r (WordNetwork.run network fuel (load r)) := by
  have same : WordNetwork.run network fuel (load r) =
      (Complexity.run original fuel (source r)).map
        (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) := by
    have h := WordNetwork.run_encode compact (by decide) fuel ⟨0, (source r).tape⟩
    have hh := preserve original certificate fuel original.start (source r).tape
      certificate.startLive
    rw [certificate.startZero] at hh
    have encoded := congrArg (fun o : Option (Bool × Tape) =>
      (o.map (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) : Observation)) hh
    exact h.trans encoded
  refine ⟨same, ?_⟩
  intro enough
  obtain ⟨t, run, output⟩ := original_output r fuel enough
  exact ⟨t, by rw [same, run]; rfl, output⟩

end D5.S0.Rewriting.TypedSKRootNetwork
