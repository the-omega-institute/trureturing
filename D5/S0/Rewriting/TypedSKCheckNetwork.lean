/- GID: D5/S0/Rewriting/TypedSKCheckNetwork
   generality: I
   mirror-B: none(waiver:finite-state-control)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The annotated SK checker has an exact single-tape control quotient of 4008 states. -/

import D5.S0.Rewriting.TypedSKCheckMachine

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCheckNetwork

open Complexity (Machine Symbol Tape Instruction)
open D5.S0.Computability
open TypedSKCheckMachine (checker)

private def original : Machine := Complexity.StackCompile.compile checker

private structure QuotientTable (m : Machine) where
  live : Fin (m.states + 1) → Prop
  image : Fin (m.states + 1) → Fin 4008
  representative : Fin 4008 → Fin (m.states + 1)
  startLive : live m.start
  startZero : image m.start = 0
  closed : ∀ q, live q → ∀ a w d next, m.code q a = .step w d next → live next
  agrees : ∀ q, live q → ∀ a,
    (m.code (representative (image q)) a).mapState image = (m.code q a).mapState image

private def quotientMachine (m : Machine) (cert : QuotientTable m) : Machine where
  states := 4007
  start := cert.image m.start
  code q a := (m.code (cert.representative q) a).mapState cert.image

private theorem preserve (m : Machine) (cert : QuotientTable m)
    (fuel : Nat) (q : Fin (m.states + 1)) (t : Tape) (hq : cert.live q) :
    Complexity.run (quotientMachine m cert) fuel ⟨cert.image q, t⟩ =
      Complexity.run m fuel ⟨q, t⟩ := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ n ih =>
    simp only [Complexity.run, quotientMachine, cert.agrees q hq]
    cases hs : m.code q t.read with
    | halt b => rfl
    | step w d next =>
      exact ih next ((t.write w).move d) (cert.closed q hq t.read w d next hs)

/- Fields are numbered from the least-significant end of each 128-field
page. States outside the retained closure have sentinel class 4095.
Every instruction used by the quotient is checked against the original
compiler, including on symbols that may never occur at runtime. -/

private def classPage (p : Nat) : Nat :=
  if p < 73 then
    if p < 36 then
      if p < 18 then
        if p < 9 then
          if p < 4 then
            if p < 2 then
              if p < 1 then
                0x96f96e8057495d57ca9f59f48997c96425482e0fff53a53b47f40a22e81788388280270376d76c6f061d4fd4fd2e060d9f38c97c39f28c87c267757c4094092e04ef87f72363f87e72263e54646b2e022e53653747d40834a3493433422ab2aa23635e35f2ae22e1e014a2b00dc0b6083235fff2ad3601b02af2341ae2321ac2331ad2301aa1af28d2392371ab1a911c11b11a1190a60a505a09806d09706c05503404204103101e01c00e00d00c00000100200300400500600700800900a00b
              else
                0x9ecb06b059eb8e78e67cf66a66a2e07bab48a16972b47a1597184071b5d666b5d755c4df46340c55b4de46240b1771270f40bd1771273482f1affa5fad2ad1a4b99e9822e0913b31a4298198042e82172072162956c4bc42d37e3db3da3712d93253242cd270fff22e75363c63b5514854c84c747a40e2e022e71ebd1c50abbc4fbd0aba99b83371e5f164f64e5e155e40d40d2e05508d57896c48d47886c359b49abc0bbf22eac42e0ab0fffc93c52c51be3be2b24b23a1492f81b2e080674a
            else
              if p < 3 then
                0x3dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff020021ffffffffffffffffffffffffffffffffffffffffff00f010011012dbed65d35f4eedef4dedde2ce85e84daaf2cecbf2becae0de59e58da9f1cec0f1bebfdf9e49e48da8dabd4ed4dd19fa7f9df93f89f7ff75f65f2feedea8e2edd6d9bd59d36d18d04cf0cdccc8cb4c98c69c31be6b89d05cf1cddcc9cb5c99c6ac32be7b8aa80b0bb0a9edb09b08
              else
                0x1bd1c61cffffffffffffffff1b21bb1c41cdfffffffffffffff12512b131137fffffffffffffff12412a130136fffffffffffffff12312912f135fffffffffffffff12212812e134fffffffffffffff0ad0ba0c10c8fffffffffffffff0ac0b90c00c7fffffffffffffff05f06406806bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03703a
          else
            if p < 6 then
              if p < 5 then
                0xffffff1b91c21cbffffffffffffffffff2b82c12d0ffffffffffffffffff23c24424cffffffffffffffffff1b71c01c9ffffffffffffffffff23a24224affffffffffffffffff1b51be1c7ffffffffffffffffff23b24324bffffffffffffffffff1b61bf1c8ffffffffffffffffff238240248ffffffffffffffffff1b31bc1c5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1b4
              else
                0xffffffffffff37237f38fffffffffffffffffff373380390ffffffffffffffffff2b72c02cffffffffffffffffffffffffffffffffffffffffffffff1e920020effffffffffffffffff154176180ffffffffffffffffff2b92c22d1ffffffffffffffffff0ef0f9100fffffffffffffffffffffffffffffffffffffffffffff08c091096ffffffffffffffffff23d24524dfffffffffffffffffffffffffffffffffffffffffffff2b62bf2ceffffffffffffffffff374381391ffffffffffff
            else
              if p < 7 then
                0xfffffffffffffff47e4894964a3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff488495ffffffffffffffffffffffffffffffffffffffffffffffff358366fffffffffffffffffffff357365fffffffffffffffffffff354362fffffffffffffffffffff353361fffffffffffffffffffff2b22bbfffffffffffffffffffff2b12bafffffffffffffffffffff23e246ffffff
              else
                if p < 8 then
                  0x92993afffffffffffffffffffffffffffffffffffffff6886a36b56ce6e7fffffffffffffff5875935a25b1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff73475676877a78efffffffffffffffffffffffffffffffffffffff55556356f57b586
                else
                  0xffffffffffffffffff71672874075c76e780794ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff62d641657667678689ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8dc8f0914
        else
          if p < 13 then
            if p < 11 then
              if p < 10 then
                0x8cc8e08f491892c93cffffffffffffffffffffffffffffff65866867968a6a56b96d26f1ffffffffffff55956557157d588fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff48a497ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffa24a3aa50fffffffffffffffffffffffffffffffffffffffffffff82d83f856ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81a82c83e85586f88689a8aaffffffffffffffffffffffffffffff5eb5fd61061f62f643659669ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8a98bc
            else
              if p < 12 then
                0x510ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffad6aeeb02b14ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb34b44b54ffffffffffffffffffb33b43b53fff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff56a57658258cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff79c7bb7d07e780afffffffffffffffffffffffffffffffffffffff5a85b75d85ee600ffffff4ab4b84c64e04f4502
          else
            if p < 15 then
              if p < 14 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc5ac60c66c6cc72c78fffffffffacfae7af9b0db1fb30fffffffffc59c5fc65c6bc71c77ffffffffffffbd8be0be8bf0bf8fffffffffaceae6af8b0cb1eb2fffffffffffff9ab9bb9cb9da9eeffffff84686487c88d8a18b48c4fffffffffffffffffffffffffffffffffffffff60361662663a650fffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28428c29429c2a4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff55f56b577583ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff41942342c435442ffffffffffff
            else
              if p < 16 then
                0xfffffffffffffffffffffffffffffffff83484786587d88e8a28b5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff63d653ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff38e39effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2e52fc30731b326332fffffffffffffffffffffffffffffffff
              else
                if p < 17 then
                  0xfffffffffffffffffffffffffff302316ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ae9be9ce9dd9f19fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff928939ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0c40cbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if p < 27 then
          if p < 22 then
            if p < 20 then
              if p < 19 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa25a3ba51a64a77fffffffffffffffffffffffffffffffffffffff85787188889c8afffffffffffffffffff72d74b761ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xab5ac9ae1af3b07b19b2ab3bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fba09a19a29fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9faa08a18a28fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9f9a07a17a27ffffffffffffffffff90791f933ffffffffffffffffff90691e932ffffffffffffffffff7e680981dffffffffffffffffffffffffffffffffffff
            else
              if p < 21 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa9d
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 24 then
              if p < 23 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffdafdb6dc2dc9dd0dd7fffffffffffffffffffffffffffffffffffffffffffffd52d56d5bffffffffffffffffffd51d55d5affffffffffffffffffd1bd1dd1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xdc4dcbdd2dd9ddede5deefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe18e23e34e3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb0db7dc3dcadd1dd8dddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe04e15e20e31ffffffffffff
            else
              if p < 25 then
                0x1d42dc2541d22521d02531d12501ceffffffffffff1d81d613d13c13b13a0ce0cd06efffffffffffffff040fffffffff022fff013fffdc7dcedd5ddaddfde6defdfee11ffffffd6cd73d86d8ed94d9ada0fffffffffd39d3dd41d45d49d4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe37e42e51e5effffffffffffffffffffffffffffffffffffffffffffffffffffffdb1db8
              else
                if p < 26 then
                  0xffffffffffffc7eb41c7dc00b409fc8d6fff660fffffffff59cffffffffffffffffffffffff81efff61351efffffffffb25ffffffffffffffffffffffffb6bb6aa63fff870fffffffffffffff8bdfff67afffffffff94cfff704594ffffffffffff4a4ffffffffffffffffff7a9fffffffff6a4ffffffffffffffffffffffff948fff7005ccffffffffffffffffffffffff7a2fff5924b3ffffffffffff4a2fff3793783763752c42c324e39f3a02dbfff21618a2dd107fff09b255fff2da3a1
                else
                  0xffffffddcfffd60d5fd21ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb4bffffffa3fffffffa3effffffa3d94394282fffffffffffffffffffffffffa9afff8bf773ffffffffffffffffffffffffffffffffffffffffff0d0fffffffff321fffffffffffffffa0fffffff947fffffffffffffff8c5ffffff663fffffffff3c4fffffffff33efffffffff2acfffffffffffffff58dffffffffffff44d
        else
          if p < 31 then
            if p < 29 then
              if p < 28 then
                0xffffffffffffffffff01c06506006105c05bfffffffffffffffffffff04704c05701c06506006105c05bfffffffffffffffffffff04604b056ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1cda6d53ffffffffffffe71ffffffdfdffffffffffffe4effffffde4ffffffffffffe3c
              else
                0xffffff0310cc0c50c60bf0beffffffffffffffffff09d0a40ab0b80310cc0c50c60bf0beffffffffffffffffff09c0a30aa0b7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 30 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff09208d084086085079ffffffffffffffffffffffff06f074fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0551e71dc1de1d31ddfffffffffffffffffffff1b81c11ca0551e71dc1de1d31ddfffffffffffffffffffff29529d2a5fff09308e08708907a088ffffffffffffffffffffffff070075fffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 33 then
              if p < 32 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 34 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28527126226325b259fffffffffffffffffffff24124925128527126226325b259fffffffffffffffffffff23f24724ffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 35 then
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    else
      if p < 54 then
        if p < 45 then
          if p < 40 then
            if p < 38 then
              if p < 37 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 39 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 42 then
              if p < 41 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x45f450452451445fffffffffffffff41341d42642f438fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 43 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22621e58f591590585fffffffffffffff54455356156d579fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff46a45f450452451445fffffffffffffff54555456256e57a46a
              else
                if p < 44 then
                  0xfff6546646756866a16b3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff460453446448439447ffffffffffffffffff41441e427430460453446448439447ffffffffffff88f8a38b68c68da8eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xffffffffffff7116ff6e46e66cd6e5ffffffffffff6556656766876a26b4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7106fe6e16e36e26ccffffffffffff8908a48b78c78db8ef7106fe6e16e36e26ccfffffffff
        else
          if p < 49 then
            if p < 47 then
              if p < 46 then
                0x3fe3f23e07a478f7a3ffffffffffffffffff73575776977bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff570564556558547557ffffffffffffffffff50b519528539570564556558547557fffffffffa00a10a20a36a4ca60a72ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 48 then
                0xfff7da7f781282583884b869fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8b88a5891893892880fffffffffa01a11a21a37a4da61a738b88a5891893892880fffffffff7d97f681182483784a868fffffffffffffff
              else
                0x8dd8f191592affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8b98a6894896881895ffffff
          else
            if p < 51 then
              if p < 50 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff60d8268138147f97f8fffffffffffffff77f7937a87c57dc60d8268138147f97f8fffffffffffffff77e7927a77c47dbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4ef95b94994b93b94affffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6f092b9169178f38f2fffffffffffffff8988a88bb8cb8df6f092b9169178f38f2fffffffffffffff8978a78ba8ca8deffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 52 then
                0xfffffffffffffffffffffffffff22621e58f591590585fffffffffffffff82983b84e86c884fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 53 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff46c461454456455449fffffffffffffff54955a56657257e46c461454456455449fffffffffffffff41541f42843143afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xfff62e61e60fa62a4fa4effffffffffffffffffa03a13a23a3962e61e60fa62a4fa4effffffffffffffffffa02a12a22a38fff53a86e85285483d853ffffffffffffffffff7e180481982bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if p < 63 then
          if p < 58 then
            if p < 56 then
              if p < 55 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff88586d84f85185083cffffffffffffffffff7e080381882afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffff7e27cb7ac7ae7ad797fffffffffffffffffffff75f771783ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5b45a560e9d39c49c3fffffffffffffffffffff9949a49b45b45a560e9d39c49c3fffffffffffffffffffff9939a39b3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 57 then
                0xffffff760772784fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x9c5a049f69e29e49d49e3ffffffc97c9bc9eca1ca4ca7caecb1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7e37cc7af7b17987b0fffffffffffffff
          else
            if p < 60 then
              if p < 59 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa049f69e29e49d49e3ffffff93f94f9609709959a59b5
              else
                0xffffffffffffffffffffffffffffffc8cc84c7fc80c7ac79fffffffffffffffc5cc62c68c6ec74c8cc84c7fc80c7ac79fffffffffffffffc5bc61c67c6dc73fffc4cc46c3ec40c36c3fffffffbebbf3bfbc03c0cc19c29c30fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc4bc45c3bc3dc3cc35ffffffbeabf2bfac02c0bc18c28c2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 61 then
                0xffffffffffffffffffab0c2ac1ac1bc0ec0dffffffbc9bd5bddbe5bedbf5bfdc05ab0c2ac1ac1bc0ec0dffffffbc8bd4bdcbe4becbf4bfcc04ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 62 then
                  0xffffff48d48246f471464470fffffffff41842242b43444144c45948d48246f471464470ffffffffffffffffff8e8908920934ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77476274c74e74d72effffffffffffffffff8e990992193577476274c74e74d72effffffffffffffffff6d86f570871cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 68 then
            if p < 65 then
              if p < 64 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77576374f75172f750ffffffffffffffffff6d96f670971dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x65f66f6806926ad6c655070a6f76f86db6daffffffffffff65e66e67f6916ac6c5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4023f63e4863845862fffffffff79d7bc7d17e880b81f832ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 66 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff55070a6f76f86db6daffffffffffff
              else
                if p < 67 then
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff82080c7e97eb7d27eafffffffff73075276477678a79e7bdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 70 then
              if p < 69 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff70b6f96dcc27c17c26fffffffffbd9be1be9bf1bf9c01c0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4033f83e653352051fffffffffffffffffff4e24f65045124033f83e653352051fffffffffffffffffff4e14f5503511fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 71 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff540534521523513522ffffff49049d4ae4bb4c94e34f7505540534521523513522ffffff76577778b79f7be7d37ec80dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 72 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff73171f70c70d6fb6faffffff6526626726836986b06c96de73171f70c70d6fb6faffffff6516616716826976af6c86ddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff26125839a39b38b38affffffffffff33133d34c35a36837b26125839a39b38b38affffffffffff33033c34b35936737affffffffffffffffff
  else
    if p < 109 then
      if p < 91 then
        if p < 82 then
          if p < 77 then
            if p < 75 then
              if p < 74 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2cd41a40f410405404ffffffffffffffffffffffff3e83fa2cd41a40f410405404ffffffffffffffffffffffff3e73f9ffffffffffffffffffffffffffffff
              else
                0x552541543542535ffffffffffff4ca4e44f8506514524fffffffffffffffffffffffffffffffffffffffffffffffffff4af49e491493492486ffffffffffff43644344e45d46847bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3714b049f4a14a0494fffffffff99c9ac9bc9cc9db9ef9fd3714b049f4a14a0494fffffffff43744444f45e46947c487ffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 76 then
                0x7bfffffffffffff73275476677878c7a0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6196065f45f65f55e4ffffffffffff73375576777978d7a16196065f45f65f55e4ffffffffffff57858458e59f5ae5c3fffffffffffffffffffffffffffffffffffffffffffffffffff560
              else
                0xfff99d9ad9bd9cd9dc9f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80e7ed7d47d67d57bfffffffffffffb42b52b69b80b91ba180e7ed7d47d67d5
          else
            if p < 79 then
              if p < 78 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb20b0eafaafcafbae8ffffffffffffa5ca6ea93aa4abcad0fffffffffffffffffffffffffffffffffffffffffffffffffffa32a1ca0ca0ea0d9fefffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff982b32b21b22b10b0fffffffffffffffffffffffffaeaafe982b32b21b22b10b0fffffffffffffffffffffffffae9afdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 80 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaebad3abfac1aa7ac0ffffffffffffffffffffffffa71a96fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 81 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff15514b13f141140139ffffffffffffffffffffffff12d133fff121118110112111109ffffffffffffffffffffffff356364ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff15514b13f141140139ffffffffffffffffffffffff12d133fffffffffffffffffffffffffffffffffffffffffffffffffff121118110112111109ffffffffffffffffffffffff0fb102ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 86 then
            if p < 84 then
              if p < 83 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffff54a53c52b52d51c52cfffffffffffffffffffff4f250050efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4c44b64a54a74a6498fffffffffffffffffffff46d48048bfffffffffffffffffffffffffffffffffffffffffffffffffff45744a43b43d43c432fffffffffffffffffffff416420429fffffffffffffffffffffffffffffffffffffff
              else
                0x59958afffffffffffffffffffff568574580fff54b53d52e53051d52ffffffffffffffffffffff4f350150ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4c54b74a84aa4a9499fffffffffffffffffffff46e48148cfffffffffffffffffffffffffffffffffffffffffffffffffff45844b43e44043f433fffffffffffffffffffff41742142afffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 85 then
                0xfffffffffffffffffffffffffff7076f46d56d76c26d6fffffffffffffffffffff67b68d6a87076f46d56d76c26d6ffffffffffffffffffb5db6eb85b96fff5b55a6595597596589fffffffffffffffffffff67c68e6a95b55a6595597596589fffffffffffffffffffff56757357ffffffffffffffffffffffffffffffffffffffffffffffffffff65b645633635634621fffffffffffffffffffff5ed5ff612fffffffffffffffffffffffffffffffffffffffffffffffffff5b65a759859a
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa059f79e59e79e69d5ffffffffffffffffffb5eb6fb86b97a059f79e59e79e69d5ffffffffffffffffff9969a69b69c6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 88 then
              if p < 87 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa069f89e89ea9d69e9ffffffffffffffffff9979a79b79c7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff65a644630632631620fffffffffffffffffffff5ec5fe611fff65a644630632631620fffffffffffffffffffffa26a3ca52fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 89 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9d79c89b8b98b88b87ffffffffffffb18b29b3ab4ab60b719d79c89b8b98b88b87ffffffffffffb17b28b39b49b5fb70ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 90 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9d89c99b9baeb9cb9bfffffffffb1bb2cb3db4db64b75b8c9d89c99b9baeb9cb9bfffffffffb1ab2bb3cb4cb63b74b8bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9d99ca9babc3bbabb9fffb1db2eb3fb4fb66b77b8eb9ebb09d99ca9babc3bbabb9fffb1cb2db3eb4eb65b76b8db9dbafffffffffffffffffffffffffffffffffffff
      else
        if p < 100 then
          if p < 95 then
            if p < 93 then
              if p < 92 then
                0xc58c57c4efffffffffffffffffffffc38c42c48fffc2cc1dc12c14c07c13fffffffffffffffffffffbefbf7bfffffffffffffffffffffffffffffffffffffffffffffffffffffbdfbd7bcdbcfbc2bcefffffffffffffffffffffb9abadbb8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffcc7cc5cc1cc3cbdcc2fffffffffffffffffffffcb7cb9cbbfffffffffffffffffffffffffffffffffffffffffffffffffffcb3cb0cabcadca6cacfffffffffffffffffffffc9dca0ca3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc95c8ec88c8ac89c82fffffffffffffffffffffc70c76c7cfffffffffffffffffffffffffffffffffffffffffffffffffffc64c5ec56
            else
              if p < 94 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd03d01cfdcffcfecf9fffffffffffffffffffffcf3cf5cf7fffffffffffffffffffffffffffffffffffffffffffffffffffcefcedce9cebceace5fffffffffffffffffffffcdfce1ce3fffcdbcd9cd5cd7cd1cd6fffffffffffffffffffffccbccdccffffffffffffffffffffff
              else
                0xca2fffc94c8dc85c87c81c86fffffffffffffffffffffc6fc75c7bfffffffffffffffffffffffffffffffffffffffffffffffffffc63c5dc53c55c4dc54fffffffffffffffffffffc37c41c47fffffffffffffffffffffffffffffffffffffffffffffffffffc2bc1cc0fc11c06c10fffffffffffffffffffffbeebf6bfefffffffffffffffffffffffffffffffffffffffffffffffffffbdebd6bcabccbc1bcbfffffffffffffffffffffb99bacbb7fffffffffffffffffffffffffffffffff
          else
            if p < 97 then
              if p < 96 then
                0xce6ce8ce4ce7fffffffffffffffffffffcdece0ce2fffffffffffffffffffffffffffffffffffffffffffffffffffcdacd8cd2cd4cd0cd3fffffffffffffffffffffccacccccefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc6cc4cbecc0cbfcbcfffffffffffffffffffffcb6cb8cbafffffffffffffffffffffffffffffffffffffffffffffffffffcb2cafca8caaca9ca5fffffffffffffffffffffc9cc9f
              else
                0xfffffffffffffffffffffd3ad3ed42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2cd28d22d24d23d20fffffffffffffffffffffd1ad1cd1efffffffffffffffffffffffffffffffffffffffffffffffffffd16d14d0ed10d0fd0cfffffffffffffffffffffd06d08d0afffd02d00cfacfccf8cfbfffffffffffffffffffffcf2cf4cf6fffffffffffffffffffffffffffffffffffffffffffffffffffceecec
            else
              if p < 98 then
                0xfffffffffe39e47e53fffffffffffffffffffffffffffffffffffffffffffffffffffe1de12dffe01df0e00fffffffffffffffffffffddbde0de7fffffffffffffffffffffffffffffffffffffffffffffffffffdcfdc8dbfdc1db5dc0fffffffffffffffffffffda1da7daefffffffffffffffffffffffffffffffffffffffffffffffffffd95d8fd87d89d74d88fffffffffffffffffffffd5ed66d6dfffffffffffffffffffffffffffffffffffffffffffffffffffd54d50d4ad4cd46d4b
              else
                if p < 99 then
                  0xfffffff74f73f70f72f71f6fffffffffffffffffffffff68f6bf6effff62f5df56f58f4ff57ffffffffffffffffffffff3af41f48ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28f21f18f1af19f0dfffffffffffffffffffffef4efbf06fffffffffffffffffffffffffffffffffffffffffffffffffffee6edfed6ed8ed7ecffffffffffffffffffffffeb4ebeec7fffe95e88e73e75e60e74ffffffffffff
                else
                  0xf98f9af99f97ffffffffffffffffffffff94f95f96ffffffffffffffffffffffffffffffffffffffffffffffffffff92f91f8ef90f8ff8dffffffffffffffffffffff8af8bf8cffff88f87f84f86f83f85ffffffffffffffffffffff80f81f82ffffffffffffffffffffffffffffffffffffffffffffffffffff7ef7df7af7cf79f7bffffffffffffffffffffff76f77f78fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 104 then
            if p < 102 then
              if p < 101 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd17d15d11d13d12d0dfffffffffffffffdb2db9dc5dccdd3d17d15d11d13d12d0dfffffffffffffffffffffd07d09d0bffffffffffffffffffffffffffffffffffffffffffffffffffffa6fa5fa2fa4fa3fa1ffffffffffffffffffffff9ef9ffa0ffffffffffffffffffffffffffffffffffffffffffffffffffff9cf9b
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffda2d9cd96ea9e97e96ffffffffffffffffffe55e62e77e8ada2d9cd96ea9e97e96ffffffffffffffffffe54e61e76e89ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 103 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ef07efcefeefdef5ffffffffffffec8ed0ed9ee0ee7eeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeade3f50f51f4af49ffffffffffffffff23f2af31f3cf43deade3f50f51f4af49ffffffffffffffff22f29f30f3bf42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffda3d9dd97eb7eadeacffffffffffffffffffe6ce7be8ee9bda3d9dd97eb7eadeacffffffffffffffffffe6be7ae8de9affff0ff08efff01ef6f00ffffffffffffec9ed1edaee1ee8eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 106 then
              if p < 105 then
                0xffffffffffffffffffffffffffffffffff24f1df10f12f11f09fffffffffed2edbee2ee9ef0ef7f02ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfcdedf5ef5ff5af59ffffffffffffffff33f3ef45f4cf53dfcdedf5ef5ff5af59ffffffffffffffff32f3df44f4bf52fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffda4d9ed98eccec4ec3ffffffffffffffffffe92e9feb1ebbda4d9ed98eccec4ec3ffffffffffffffffffe91e9eeb0ebaffff25f1ef13f15f0af14fffffffffed3edcee3eeaef1ef8f03fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 107 then
                0xffffffffff46f3ff34f36f35f2dfffee4eebef2ef9f04f0bf16f1ff26ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1be10f6cf6df6af69ffffffffffffffff55f5cf61f64f67e1be10f6cf6df6af69ffffffffffffffff54f5bf60f63f66fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                if p < 108 then
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff47f40f37f39f2ef38fffee5eecef3efaf05f0cf17f20f27fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0x3903603002f02efff03302d02402702403e03b03803502c02b02afff032029023026023fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00d00c00b01f01b01a019fff01d018014016014ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    else
      if p < 127 then
        if p < 118 then
          if p < 113 then
            if p < 111 then
              if p < 110 then
                0xe20e10e0fff0f50df0d10d80d109f09a095090082081080fff08b07f07207707209e09909408f07e07d07cfff08a07b071076071ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff06a06706305e054053052fff059051044049044fffffffffffffffffffffffffffffffffffffff06906606205d05004f04efff05804d043048043ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03f03c
              else
                0x15bfff17915a14314d1431a319a19118817117016ffff17e16e148152148fffffffffffffffffffffffffffffffffffffff231229221219209208207fff2112061e31ef1e322f22721f217204203202fff20f2011e11ea1e119f19618d18416116015ffff17a15e14414e14419d19418b182159158157fff17815614214c14211610d1060ff0ee0ed0ecfff0f80eb0d40db0d411510c1050fe0ea0e90e8fff0f70e70d30da0d311410b1040fd0e60e50e4fff0f60e30d20d90d211310a1030fc
            else
              if p < 112 then
                0x31e3102e82ff2e81a419b192189175174173fff17f1721491531492a82a029829027d27c27bfff28827a25d26625d22c22421c2141fb1fa1f9fff20c1f81db1e61db1a219919018716d16c16bfff17d16a14715114722a22221a2121f31f21f1fff20a1f01d91e41d91a019718e185165164163fff17b16214514f14522b22321b2131f71f61f5fff20b1f41da1e51da1a119818f186169168167fff17c1661461501462282202182101ee1ed1ecfff2051eb1d71e21d719e19518c18315d15c
              else
                0xfffffffff1d51cc1c31ba1a81a71a6fff1b11a519319c19313e13813212c12011f11efff12611d10e11710e2a92a129929128128027ffff28927e25e26725e0d50cf0c90c20b10b00affff0bb0ae0a00a70a00a90a20ca0c30b50b40b3fff0bc0b20a10a80a1fffffffffffffffffffffffffffffffffffffff22d22521d2151ff1fe1fdfff20d1fc1df1e81dffffffffffffffffffffffffffffffffffffffff2a629e29628e275274273fff28627225a26425a352341335329313312311fff
          else
            if p < 115 then
              if p < 114 then
                0x2d633a32e3223172f52f42f3fff3032f22d52e12d533732b3203152f02ef2eefff3012ed2d32df2d333632a31f3142ec2eb2eafff3002e92d22de2d22a329b29328b26f26e26dfff28326c2572602572a229a29228a26b26a269fff28226825625f25622e3f73e53d83bd3bc3bbfff3cb3ba38839838835033f33332730b30a309fff31c3082e62fd2e635134033432830f30e30dfff31d30c2e72fe2e72a729f29728f279278277fff28727625c26525cffffffffffffffffffffffffffffff
              else
                0x61a6075f75c75c65c5fff5e55c45a05af5a053852751850a4ee4ed4ecfff4fc4eb4c04d44c0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5255155074f94ce4cd4ccfff4e54cb4b14bd4b15265165084fa4d24d14d0fff4e64cf4b24be4b2fffffffffffffffffffffffffffffffffffffff3fd3f13df3d23a53a43a3fff3c53a238239238233b32f3233182f92f82f7fff3042f62d62e2
            else
              if p < 116 then
                0xffffffffffffffffffffffffffffff3fe3f23e03d33a93a83a7fff3c63a6383393383fffffffffffffffffffffffffffffffffffffff3de3d15175094ea4e94e8fff4fb4e74bf4d34bffffffffffffffffffffffffffffffffffffffff8678498368237f57f47f3fff8107f27c17d87c1fffffffffffffffffffffffffffffffffffffff62b61b6085f85cb5ca5c9fff5e65c85a15b05a18668488358227f17f07effff80f7ee7c07d77c0fffffffffffffffffffffffffffffffffffffff62a
              else
                if p < 117 then
                  0xffffffffffffffffffffffff3de3d15175094ea4e94e8fff4fb4e74bf4d34bffffffffffffffffffffffffffffffffffffffff9df9d09c09b098a989988fff9a098795a96b95afffffffffffffffffffffffffffffffffffffff7a679177d76b73d73c73bfff75973a7137257139de9cf9bf9af986985984fff99f98395996a959fffffffffffffffffffffffffffffffffffffff7a579077c76a739738737fff75873671272471266665664062c60c60b60afff61c6095e75f95e7fffffffff
                else
                  0xffffffffffffffffff86b84d83a8288018007fffff8167fe7c77de7c786a84c8398277fd7fc7fbfff8157fa7c67dd7c6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff75b73f7277156ef6ee6edfff7026ec6b76d06b775a73e7267146eb6ea6e9fff7016e86b66cf6b6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 122 then
            if p < 120 then
              if p < 119 then
                0x74171772971762e61e60f5fc5d45d35d2fff5ea5d15a45b35a4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff52951a50c4fe4d94d84d7fff4f04d64b44c24b452a51b50d4ff4dd4dc4dbfff4f14da4b54c34b5fffffffffffffffffffffffffffffffffffffff3ff3f33e13d43ad3ac3abfff3c73aa384394384ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0x6a768c95f94e93e92e8fc8fb8fafff91a8f98ce8e28ce95e94d93d92d8f88f78f6fff9198f58cd8e18cdfffffffffffffffffffffffffffffffffffffff72b7197056f26bd6bc6bbfff6d36ba68b6a668b5b45a560e5fb5d05cf5cefff5e95cd5a35b25a37ab796782770748747746fff75e74571872a7189e19d29c29b2992991990fff9a298f95d96d95d9e09d19c19b198e98d98cfff9a198b95c96c95cfffffffffffffffffffffffffffffffffffffff7aa79578176f744743742fff75d
            else
              if p < 121 then
                0xbdbbd3bc7bbeba9ba8ba7fffbb4ba6b82b93b82bdabd2bc6bbdba5ba4ba3fffbb3ba2b81b92b81b13b01aedad5aafaaeaadfffac3aaca75a98a75b12b00aecad4aabaaaaa9fffac2aa8a74a97a74fffffffffffffffffffffffffffffffffffffff91b8fd8e38cf8ae8ad8acfff8be8ab88789b887fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff72c71a7066f36c16c06bffff6d46be68c
              else
                0xb95b84b5cb5bb5afffb6db59b36b46b36bb5baab94b83b58b57b56fffb6cb55b35b45b35ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3de3d15175094ea4e94e8fff4fb4e74bf4d34bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
          else
            if p < 124 then
              if p < 123 then
                0x4ea4e94e8fff4fb4e74bf4d34bffffffffffffffffffffffffffffffffffffffff8c38b38a088c86186085ffff87b85e831844831fffffffffffffffffffffffffffffffffffffff6ab69067e66d64d64c64bfff65d64a6236376238c28b289f88b85d85c85bfff87a85a830843830fffffffffffffffffffffffffffffffffffffff6aa68f67d66c649648647fff65c64662263662258b58157556954f54e54dfff55d54c53153e531fffffffffffffffffffffffffffffffffffffffbb6bab
              else
                0x923fff9369228ea90a8ea82080c7e9c9ac92c91c90fffc96c8fc83c8bc8370b6f96dc6c7696695694fff6ae693670681670fffffffffffffffffffffffffffffffffffffff6396256156025e05df5defff5f05dd5aa5b95aa6386246146015dc5db5dafff5ef5d95a95b85a9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4023f63e43d73b93b83b7fff3ca3b6387397387fffffffffffffffffffffffffffffffffffffff3de3d1517509
            else
              if p < 125 then
                0x3cc3be3893993893de3d15175094ea4e94e8fff4fb4e74bf4d34bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbc5bbcbb2ba0b7fb7eb7dfffb90b7cb51b68b51c4ac44c3ac34c25c24c23fffc2ec22c09c16c09aa3a92a6da5ba31a30a2ffffa41a2ea0ba1ba0bc49c43c39c33c21c20c1ffffc2dc1ec08c15c08bc4bbbbb1b9fb7bb7ab79fffb8fb78b50b67b50aa2a91a6ca5aa2da2ca2bfffa40a2aa0aa1aa0a97f966955944925924
              else
                if p < 126 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6286186055f35c25c15c0fff5e35bf59e5ad59e6276176045f25be5bd5bcfff5e25bb59d5ac59dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4ba4ad49c48f479478477fff48447645b46645b4b94ac49b48e475474473fff48347245a46545afffffffffffffffffffffffffffffffffffffff4033f83e63d93c13c03bffff
                else
                  0x3cffffffffffffffffffffffffffffffffffffffff3ce3c339d38d37036f36efff37d36d34e35c34e3cd3c239c38c36c36b36afff37c36934d35b34dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff31a3062fb2e42cc2cb2cafff2d82c92b42bd2b43193052fa2e32c82c72c6fff2d72c52b32bc2b3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      else
        if p < 136 then
          if p < 131 then
            if p < 129 then
              if p < 128 then
                0x957946938912911910fff92790f8d88ec8d896795694593790e90d90cfff92690b8d78eb8d742541c4124073f03ef3eefff3fc3ed3d03dd3d0fffffffffffffffffffffffffffffffffffffff70e6fc6df6ca69c69b69afff6b169967368467370f6fd6e06cb6a069f69efff6b269d674685674fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff42441b4114063ec3eb3eafff3fb3e93cf3dc
              else
                0xffffffffffffffffffffffffffffffabeaa6a95a70a4aa49a48fffa5ea47a1ea34a1eabdaa5a94a6fa46a45a44fffa5da43a1da33a1dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff968
            else
              if p < 130 then
                0x3b03affff3c83ae385395385fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0b610f1081010f30f20f1fff0fa0f00d60dd0d6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2e02d4377363347346345fff35534432c33832cffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4013f53e33d63b53b43b3fff3c93b2386396386fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4003f43e23d53b1
          else
            if p < 133 then
              if p < 132 then
                0xffffffffffff79b7878077e47b57b47b3fff7cd7b2785799785b38b27b16b04adeaddadcfffaf0adbab2ac6ab2fffffffffffffffffffffffffffffffffffffff962951941931905904903fff91d9028d18e58d1b37b26b15b03adaad9ad8fffaefad7ab1ac5ab1fffffffffffffffffffffffffffffffffffffff9619509409309019008fffff91c8fe8d08e48d082e81c8087e57b97b87b7fff7ce7b678679a786ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xa68a569d89c99b99a997a979978fff999977953964953af2ae0ac8ab4a7fa7ea7dfffa9ca7ca54a66a54af1adfac7ab3a7ba7aa79fffa9ba78a53a65a539d79c89b89a8976975974fff9989739529639528d38c18b189e879878877fff88a8768428598428d28c08b089d875874873fff889872841858841ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 134 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf7ae5acdab9a90a8fa8efffaa1a8da59a6ba59af6ae4accab8a8ca8ba8afffaa0a89a58a6aa589d99ca9ba9aa97e97d97cfff99a97b954965954af5ae3acbab7a88a87a86fffa9fa85a57a69a57af4ae2acaab6a84a83a82fffa9ea81a56
              else
                if p < 135 then
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        else
          if p < 141 then
            if p < 138 then
              if p < 137 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
              else
                0xfffffffffffffffe3be30e1fe14df8df7df6fffe03df5de2de9de2e3ae2fe1ee13df4df3df2fffe02df1de1de8de1da2d9cd96d90d78d77d76fffd8ad75d67d6ed67da5d9fd99d93d84d83d82fffd8dd81d6ad71d6ad48d44d40d3cd34d33d32fffd38d31d26d2ad26d47d43d3fd3bd30d2fd2efffd37d2dd25d29d25fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 139 then
                0xfffffffffec1eb8eaee9ce7fe7ee7dfffe8fe7ce5ae6de5afffffffffffffffffffffffffffffffffffffffe4de3ee33e22e0ce0be0afffe17e09decdfbdece4ce3de32e21e08e07e06fffe16e05debdfadebda3d9dd97d91d7cd7bd7afffd8bd79d68d6fd68fffffffffffffffffffffffffffffffffffffffeb6eabe99e8ce6ae69e68fffe79e67e4be57e4bfffffffffffffffffffffffffffffffffffffffeb5eaae98e8be66e65e64fffe78e63e4ae56e4affffffffffffffffffffffff
              else
                if p < 140 then
                  0xfffed5eceec6ebdea7ea6ea5fffeb3ea4e87e94e87fffffffffffffffffffffffffffffffffffffffed4ecdec5ebcea3ea2ea1fffeb2ea0e86e93e86fffffffffffffffffffffffffffffffffffffffe70e5de50e41e2be2ae29fffe36e28e0fe1ae0fe6fe5ce4fe40e27e26e25fffe35e24e0ee19e0eda4d9ed98d92d80d7fd7efffd8cd7dd69d70d69fffffffffffffffffffffffffffffffffffffffec2eb9eafe9de83e82e81fffe90e80e5be6ee5bffffffffffffffffffffffffffffff
                else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff04a045ffffffffffffffffff028025ffffff017015fffffffffdb4dade72e5fe46e45e44fffe52e43e2de38e2dd5dd58dd4dcddbddbcdbbfffdc6dbadacdb3dacd2bd27d85d72d64d63d62fffd6bd61d57d5cd57ffffffffffffffffffffffffffffffffffff
          else
            if p < 143 then
              if p < 142 then
                0x3de3d1ffffffffffffffffffffffffffffffffffffffffffffffffffffff7df7c8ffffffffffffffffff6d16b8ffffffffffffffffff3de3d15fa5e8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3de3d14d54c1ffffffffffffffffffffffffffffffffffffffffffffffff3de3d1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22e3f7ffffffffffffffffff22621effffffffffffffffffffffff0a90a2078073ffffff
              else
                0xffffff46745cffffff3de3d122621effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ba5abffffffffffffffffff3de3d153f532ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22621effffff3de3d1a99a76ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3de3d1ffffffffffffffffffffffffffffffffffff5b45a5ffffffffffffffffffffffffffffffffffffffffff
            else
              if p < 144 then
                0xffffffffffffffffffffffffffffffffffffffffff5b55a6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0de0d7ffffffffffffffffff33932d2e02d4ffffffffffffffffffffffffa35a1fffffff9699583de3d18ed8d9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff35d34fffffffffffffffffff2be2b5261258ffffff22621effffffffffffffffffffffffffffffffffff
              else
                if p < 145 then
                  0xffffffffffffdeade3ffffffffffffffffffffffffffffffffffffd17d15ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb72b61ffffffffffffffffffffffffffffffffffffffffffffffffffffffb73b62a67a55ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3de3d179b787ffffff
                else
                  0xb11181fffdb4dadd5dd58d2bd27ffffffffffffffffffffffffe1be10ffffffffffffffffffffffffffffffffffffffffffdfcdedffffffffffffffffffffffffffffff

private def repPage (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x36ed36e536e436e336e00f1e0ecb468336eb36de0f130ec1468236ea36dd0f140ec20c690018001601b536c236a801b636c136a70de801b736c036a60de60de701b836bf36a50df50de4001a36ba36a00dea0dda001536be36bd36bc36b936a436a336a2369f0deb0ddb464336b7369d0dec0ddc464236b6369c001300120c6336813674017f368036730180367f36720181367e367100143679366c0011367d367c367b36783670366f366e366b463b36763669463a367536680c5f015b015c363d00103638000f363c363b363a363746373635463636340c5d0149014a014b014c000e000d000c0000000100020003000400050006000700080009000a000b
          else
            0x3727371a370d370028ab40c802bb37223715370836fb00df40cc40cb40ca40c702bc37263725372437213719371837173714370c370b370a370736ff36fe36fd36fa47d740c50037371f3712370536f847d640c43855371e3711370436f70d2d38540c6b0c6a0e6c08993846385301c701be0e6a0e6b089a3845385201c801bf0e790e6800de3840384d01c901c00e6e0e5e0036384438433842383f38513850384f384c01ca01c10e6f0e5f4685383d384a001c001b0e700e604684383c384936f636e90e710e610c8436f536e80019001702a836f436e70f220ed002a936f336e60f210ecf02aa36ee36e10f1f0f1d0f200ecd0ecc0ece003536f236f136f0
        else
          if p < 3 then
            0x37f2377037cb379737b1373c377d372f00e102cd37f637f537f437f1377437733772376f37cf37ce37cd37ca379b379a3799379637b537b437b337b03740373f373e373b37813780377f377c373337323731372e28da02ce37ef376d37c8379437ae3739377a372c28d9003937ee376c37c7379337ad37383779372b28d728d628d8386f0c6f0c6e0c6d0c6c28d5386e01eb01e201d901d028cb386d01ec01e301da01d128cc386c01ed01e401db01d200e0386701ee01e501dc01d328b9386b386a386938660020001f001e001d28b83864372a371d3710370328b628b528b740cf38633729371c370f370228b440ce0c863728371b370e370128aa40cd02ba
          else
            0x382a38293828382537dc37db37da37d737a837a737a637a337c237c137c037bd3753378e378d378c3789374602d738230f4237d537a137bb375237873745003a38220f400f3e0f4137d437a037ba0c7137860c70387c0c7f0f3f0c7c0c780c7a01fd0c7601f4387b027b0f340260023c024e01fe022a01f5387a027c0f350261023d024f01ff022b01f63879027d0f360262023e02500200022c01f7387400300026002d0029002b002200270021387838773876387337fa377837d3379f37b9374437853737387137f9377737d2379e37b8374337843736387037f8377637d1379d37b73742378337350c8837f7377537d0379c37b637413782373448ab02cc
      else
        if p < 6 then
          if p < 5 then
            0x385c385937e937e837e737e4389238913890388d3810380f380e380b109d00bc38d338d238d138ce38c638c538c438c1385737e2388b3809109b109c479138cc38bf385637e1388a10aa38081099479038cb38be0c830c7d0c790c7b109f0c77108f0c8e029f02690245025710a002331090030202a0026a0246025810a102341091030302a1026b02470259002402350023003f0034002e002a002c375e00283751003b382e37e037ac37c6375d37923750468f382d37df37ab37c5375c3791374f468e382c37de37aa37c4375b3790374e0c89382b37dd37a937c33756378f374902d5382637d837a437be375a375937583755378a374d374c374b374802d6
          else
            0x37fc389838a5078f3f3b3f2e390739063905390238fa38f938f838f500da38ed38ec38eb38e838e038df38de38db37fb389738a407903f3a3f2d390038f347cd38e638d90c870c7e0c8b0c8100c03f353f2838ff38f247cc38e538d802c3027202e7028d00bd3f393f383f373f343f2c3f2b3f2a3f270c900c8f02c4027302e8028e47933f323f250314030b02c5027402e9028f47923f313f240315030c0038002f003c00320d0b00410040386237ed389638140f24076738d738ca386137ec389538130f25076838d638c9386037eb389438120f26076938d538c8385f37ea389338110025076a38d438c7385a37e5388e380c109e076b38cf38c2385e385d
        else
          if p < 7 then
            0x2fa00c43f693f5c241624060c940c93409a0c920c91028602f202fb00c13f6d3f6c3f6b3f683f603f5f3f5e3f5b241724070338032f283640990326031d0031003d003e479b3f663f592418240803390330283740940327031e380738a338b0479a3f653f58241924090045004400db409840974096409300430042380638a238af0d0f241a240a390b38fe47cf409138f138e4380538a138ae078b241b240b390a38fd47ce409038f038e3380438a038ad078c00bf00be390938fc0d2938ef38e237ff389b38a8078d3f3d3f30390838fb087538ee38e138033802380137fe389f389e389d389a38ac38ab38aa38a7078e3f3c3f2f390338f6087638e938dc
          else
            0x3b2039f539183fde3f83249a248a3e8638bc3d9c413741033b1f39f439173fe23fe13fe03fdd3f873f863f853f82249b248b3e8538bb3d9b413641023b1e39f3391647bd3fdb3f8000c300c23e8438ba3d9a413541013b1d39f2391547bc3fda3f7f3f713f643e7f38b53d95413040fc3b1839ed39100d133f703f633e833e823e813e7e38b938b838b738b43d993d983d973d94413441334132412f410040ff40fe40fb3b1c3b1b3b1a3b1739f139f039ef39ec391439133912390f0c800c8c0c8d07af3f6f3f62241224133e7c38b23d92412d40f93b1539ea390d028402f002f907b03f6e3f61242124103e7b38b13d91412c40f83b1439e9390c028502f1
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x6f037a0047250f255000b23eaa3ea93ea83ea53e9d3e9c3e9b3e981efa1ef81efb29b429301a28004c150025102551477d3ea33e961ef900e700e31a2715b514ff25112552477c3ea23e951eee29a0291c1a251a241a2615b414fd14fc14fe251225530d001eef299f291b1a2315b215b015b314fb2513255407041ef0299d299c299e29192918291a1a1915b114f12514255507051ef1299b29171a1a15a614f200cc00c507061ef22991290d1a1b15a714f33fe63f8b07071ef32992290e1a1c15a814f43fe53f8a249807081ef42993290f1a1d15a914f53fe43f892496249700b1009f00e600e2006e005700463fe33f8824a524943e873d9d41384104
          else
            0x3b373b440063396b39d3392f393c2574235122ad229d060129e529613b323b3f0054396f396e396d396a39d739d639d539d2392a39372575235222ae229e060200e800e43b363b353b343b313b433b423b413b3e46c1396839d0392e392d392c3929393b393a393939362576235300b400b3060329c1293d3b2f3b3c46c0396739cf3927393400c623543eae3ea1060429c0293c3b2e3b3b0c9b39263933251c255f23553ead3ea0060529be29bd29bf293a2939293b0cbe03770c96251a2519251b255e23563eac3e9f009429bc293804b20378034a2518255c255b255d23573eab3e9e1efd29b2292e04b30379034b250e255a00b53ea63e991efc29b3292f
        else
          if p < 11 then
            0x2a361a2904e0005803811501155425970732066d3d1929f52a371a2a04e1174103821502155500c70733066e3d1829f62a381a2b04e217400383150315562580073400a03d1300e900e51a2c04e3173e173c173f038415041557257f00b6009c3d173d163d153d1229f2296e1a2d0074173d004d15051558257d257c257e235f47513d1029f1296d007000711732397300480049257b235e22a747503d0f29ef29ed29f0296b2969296c3b3a3b47173339723932393f2571235c235a235d22b622a50ce329ee296a3b393b461734397139d93931393e2572235b22ab229b05ff29e3295f3b383b451735397039d83930393d2573235022ac229c060029e42960
          else
            0x2a162bc305243b783bc646d93a0439a4397d259e259d259f3edf3ed200a43dc93dbc06092a172bc405253b733bc146d83a03399f3978259c3eda3ecd00a13dcd3dcc3dcb3dc83dc03dbf3dbe3dbb060a00ea00ec007b3b773b763b753b723bc53bc43bc33bc00ca739a339a239a1399e397c397b397a397725923ede3edd3edc3ed93ed13ed03ecf3ecc475b3dc63db9060b2a032a45470f3b703bbe03e3399c397525933ed73eca475a3dc53db8060c2a022a44470e3b6f3bbd03e4399b397425943ed63ec90cef00952a0029ff2a012a422a412a430cc303e50c9c1560155f156125950d05066b3d1b29fe2a4004df03e60380155e25960731066c3d1a29f4
      else
        if p < 14 then
          if p < 13 then
            0x206d3d4d3d262a482a690cca04ed04500059166f15fc3fb33fc023b823a83ddf207e206e3d4c3d2500eb00f8051e04ee04513a0f167015fd0d1723b923a90cf3207f206f3d473d202a242bd1051f04ef04523a0e167115fe07d323ba23aa068f00a300a23d4b3d4a3d493d463d243d233d223d1f2a232bd00520007504533a0d0051004e07d400b800b706903dd13dc43d443d1d2a212a202a222bce2bcd2bcf05213b7b04543a0c39a7398000c83ee23ed506913dd03dc33d433d1c2a1f2bcc05223b7a00643a0739a6397f25a13ee13ed406923dcf3dc20ce42a152bc205233b793bc700603a0b3a0a3a093a0639a5397e25a03ee03ed306933dce3dc10608
          else
            0x167a16073fbe3fcb23be23ad3dea207620771fb61f432a753c073bd304e800653ac13ac03abf3abc3ab43ab33ab23aaf03ec1678167616791605160416063fbd3fca23b323a33de9208520741fb71f442a732a712a743c023bce04e946e33aba3aad03ed167716033fbc3fc923b423a43de8207a206a009900962a723c063c053c043c013bd23bd13bd03bcd04ea46e23ab93aac03ee166c15f93fb73fc423b523a53de3207b206b3d4f3d282a462a673bff3bcb04eb0cb303ef166d15fa3fbb3fba3fb93fb63fc83fc73fc63fc323b623a63de73de63de53de2207c206c3d4e3d272a472a683bfe3bca04ec044f03f0166e15fb3fb43fc123b723a73de0207d
        else
          if p < 15 then
            0x18c218b23a413a1a16f0039325a425f7234621431fc31f500d3c1c7c1be83bb93b850475006700663a403a1916f1039425a525f8234721441fc21f4f09201c7d1be93bb43b8004763ac53ab83a3b3a1416f2039525a625f900b921451fc01fbe1fc11f4d1f4c1f4e09210080007c3bb83bb73bb63bb33b843b833b823b7f04773ac43ab73a3f3a3e3a3d3a3a3a183a173a163a1316f3039625a725fa23b221461fbf1f4b09223c0a3bd63bb13b7d04783ac33ab63a383a110052004f00c900ca23b100a51fb41f4100ed3c093bd53bb03b7c04793ac23ab53a373a10167b16083fbf3fcc23af23b03deb20781fb51f422a763c083bd40cc400683abd3ab00ca8
          else
            0x3af33af03ae83ae73ae63ae318c918b817fd178a39bd39bc39bb39b8399639953994399126032341214c214a214d203b061b098e419d41f81c8a1bf61ad11b2446eb3aee3ae118be18ae17fe178b39b6398f2601260026022342214b203c061c00f9419841f31c891bf5007a007646ea3aed3ae018bf18af005d005a39b5398e25ff23432140203d061d00f5419c419b419a419741f741f641f541f21c871c851c881bf31bf21bf43bbc3b880cb718c018b03a433a1c16fc16fa0c9e25a225f523442141203e061e4803419541f01c861bf13bbb3b87047318c118b13a423a1b16fb039225a325f623452142009a00974802419441ef1c7b1be73bba3b860474
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x53005007f106a53d613d3a42454244424342404238423742364233092c0cd205331adc1b2f19e83af93aec17f8178539c1399a07f206a6204420423d653d643d633d603d3e3d3d3d3c3d39423e4231092d056605341ada1ad81adb1b2d1b2c1b2e19e93af83aeb17f9178639c0399907f306a720433d5e3d37423d423000ee056705351ad91b2b19ea3af73aea17fa178739bf399807f400a620383d5d3d360d4841a0056805361ace1b2119eb3af63ae918bc17fb178839be399700cb214f20390ce6098c419f008305371acf1b22006c3af13ae418ba18bb17fc178939b9399226042340214e203a061a098d419e41f90081007d1ad01b2300693af53af4
          else
            0x41a741a43c3d3bf93bf83bf73bf43bec3beb3bea3be704fd194d193c187e04011609159647bb3ff53fe83df91f541ee100fb00fa41c941a23c3c3bf23be504fe19421932187f0402160a159747ba3ff43fe70cf5009b00984249423c41c841a13c3b3bf13be404ff19431933005e005b160b15980d1a06a13d693d424248423b0d3d3c360ccc05001944193418071794160c159907ee06a23d683d414247423a09293c3a3c393c383c35053005011945193518061793160d159a07ef06a33d673d4042464239092a3c330531007719461936180418021805179117901792160e159b07f006a43d663d3f42414234092b3c3205321b3019e7006b006a1803178f
        else
          if p < 19 then
            0x3e0542a0429f429e429b4279427842774274425242514250424d00f200ef1d03007f007e3ba43b973a523a2b47bf40003ff33e0442994272424b41d441ad1d043bfd3bf03ba33b96188a3a513a2a47be3fff3ff23e0342984271424a41d341ac1d053bfc3bef0cc61888188618890caa0d203ffe3ff13e020d4a0d4941d241ab1d063bfb3bee04fa188703fe08243ffd3ff03dfd1f511ede099e099541d141aa00843bfa3bed04fb1940187c03ff08253ff83feb3e013e003dff3dfc1f521edf099f099641cc41a53c3e3bf53be804fc193e193f187d040000d13ffc3ffb3ffa3ff73fef3fee3fed3fea3dfa1f531ee009a0099741d041cf41ce41cb41a941a8
          else
            0x83f2683251e0cf609e009c509aa2b3b2ac81d0d00790078005f005c08402679251f06aa010200ff00fc2b392b372b3a2ac62ac52ac71d0b1d091d0c3baf3ba23a5d3a360841267a252006ab42a4427d42562b382ac41d0a1bb13bae3ba13a5c3a350842267b252106ac42a3427c42552b2d2aba1cff1bc01baf3bad3ba03a5b3a340843267c252206ad42a2427b42542b2e2abb1d001bb51ba53bac3b9f3a5a3a330844267d252306ae42a1427a42532b2f2abc1d011bb61ba63ba73b9a3a553a2e00d4267e252400a7429c4275424e2b302abd1d021bb71ba73bab3baa3ba93ba63b9e3b9d3b9c3b993a593a583a573a543a323a313a303a2d00d300ce00cd
      else
        if p < 22 then
          if p < 21 then
            0x426c426b426a4267425f425e425d425a093b47343c593c4c1795172227d440724065269e3e373e1042b342a6428c427f482342654258093c0cd41aeb1796172300d8406d4060269f3e363e0f42b242a5428b427e4822426442572bb1093d05781afa1ae91797172400d540714070406f406c406440634062405f00cf3e313e0a0d510d4e0d4b2bb2093e05791aef1adf1798172547c3406a405d26883e353e343e333e303e0e3e0d3e0c3e0909dd09c209a72bb3093f057a1af01ae01799172647c24069405c26873e2e3e0709de09c309a800f300f000851af11ae1179a17270d232685268426863e2d3e0609df09c409a92b3c2ac91d0e1af21ae2179b1728
          else
            0xd9272e271e26a626a526a706d106b642be42b14297428a09fc4270426341e641bf05dd3c633c5627e2272f271f26a406d206b742bd42b04296428909fd426f426241ea41e941e841e541c341c241c141be05de3c623c5527e100d700d6269a06d306b842bc42af4295428809fe426e426141e341bc00903c5d3c5027df27dd27e040754068269b00ab00a842bb42ae4294428709ff426d426041e241bb008e3c613c603c5f3c5c3c543c533c523c4f27de40744067269c3e393e1242b642a9428f42820a004268425b0d3f47353c5a3c4d27d340734066269d3e383e1142ba42b942b842b542ad42ac42ab42a8429342924291428e42864285428442810105
        else
          if p < 23 then
            0x3e4f3e4e3e4d3e4a3e1b3e1a3e193e162d1f2d0f2cba2caa482548392c562c462acc2a593cf93cec0cd60cd526083e483e142d202d102cbb2cab482448382c572c472acd2a5a3cfd3cfc3cfb3cf83cf03cef3cee3ceb058a058126093e473e132d212d112cbc2cac0d542c582c4800f400f13cf63ce9058b0582260a0cfa0cf72d222d122cbd2cad09f82c592c4941ee41c73cf53ce8058c0583272c00d006ce06b32d232d132cbe2cae09f92c5a2c4a41ed41c60cdf00870086272a272b26a906cf06b42d242d142cbf2caf09fa2c5b2c4b41ec41c505db3c653c5848ac2739272826a806d006b5010401030101010009fb00fe00fd41eb41c405dc3c643c57
          else
            0x2de22f2c1e6b1e5b1dca1d99224a06bc2de32f2d1e6c1e5c1dcb1d9a224b06bd2de42f2e1e6d1e5d1dcc1d9b224c06be010701111e6e1e5e00890088224d06bf2dd02f1a1e6f1e5f3c7f3c72224e06c02dcf2f191e701e603c7e3c7100ad00a92dcd2dcb2dce2f172f152f181e711e613c7d3c703e533e1f2d182dcc2f16009300923c7c3c6f3e523e1e2d272d162dc12f0b3d013cf43c773c6a3e513e1d2d1c2d0c2cb52dc22f0c3d003cf33c7b3c7a3c793c763c6e3c6d3c6c3c6926053e503e1c2d1d2d0d2cc42cb32dc32f0d2c522aca2a573cff3cf23c743c6726063e4b3e172d1e2d0e2cb92ca9010601102c612c502acb2a583cfe3cf13c733c662607
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x1de30cfb0cf92e142f6e1df11de006d706c52e152f6f1de61dd606d806c62e162f701de71dd706d906c7010901131de81dd806da06c82e022f5c1de91dd906db06c92e012f5b1dea1dda06dc06ca2dff2dfe2e002f592f572f5a008b008a00ac00aa2dfd2f581dd41da33e463e2c2df32f4d1dd31da23e453e2b2df42f4e1dd11dcf1dd21da01d9f1da13e443e2a2df52f4f1dd01d9e3e433e29010801121dc51d943e3e3e242df12f3b1e681dc61d95225422523e423e413e403e3d3e283e273e263e232df02f3a1e661e671dc71d9622533e3b3e212dee2dec2def2f382f362f391e751e641dc81d9722483e3a3e202ded2f371e6a1e5a1dc91d9822490cf8
          else
            0x2ec52ec42ec6301f301d30202ec3301e2eb930132eba30142ebb3015010e01182ea730012ea630002ea42ea32ea52ffe2ffc2fff2ea22ffd2e982ff22e992ff32e9a2ff4010d01172e962fe02e952fdf2e932e912e942fdd2fdb2fde2e922fdc2e872fd12e882fd22e892fd3010c01162e752faf2e742fae2e722e702e732fac2fab2fad2e712faa2e662fa02e672fa12e682fa2010b01152e542f8e1cef2e532f8d1cf02e512e4f2e522f8b2f8a2f8c1cf12e502f891cf22e452f7f1cf32e462f801cf42e472f811cf53df5010a01141cf63df02e232f7d008c3df43df33df23def2e222f7c1de53ded2e202e1f2e212f7a2f782f7b1de43dec2e1e2f791de2
        else
          if p < 27 then
            0x45ab45aa45a7454445434542453f44dc44db44da44d730a20c4f461544c845a5453d44d530970c50461044c745a4453c44d430980147461446134612460f0d7b0d7a309948a7460d0b570b4e011c48a6460c0b580b4f30850d950b590b5030840c41012c012b3082308030830c4244c644b930810c4344c544b830760c4444c444b730770c4544c344b630780c4644be44b1011b014644c244c144c044bd44b544b444b344b0305448a544bb44ae305348a444ba44ad3051305030520d79304f0b4530450b4630460b473047012a011a32433033324230323240323f32413030302f3031323e302e323430243235302532363026010f01192ec830222ec73021
          else
            0x30e60c540d8d488b4557454a013144f644f544f444f144e944e844e744e430e40c550bf9488a45564549487b44ef44e230d90c560bfa0d85487a44ee44e130da0c570bfb0bb10d7d30db0c580bfc0bb20b69011e0c59462332440bfd0bb30b6a30c70c5a462232450bfe0bb40b6b30c60c5b461d32460bff0bb50b6c30c430c230c5014846214620461f461c32470c000bb60b6d30c348a9461a32480c010bb70b6e30b848a84619012d013e0136012e30b90d9644d345b0454844e030ba0c4a44d245af454744df011d0c4b44d145ae454644de30a60c4c44d045ad454544dd30a50c4d44cb45a8454044d830a330a130a40c4e461644cf44ce44cd44ca45ac
      else
        if p < 30 then
          if p < 29 then
            0x457845774576457333d233c24526450c32c932b931063104310746300d9045ca45bd458b457133d333c3452a4529452845254510450f450e450b32ca32ba3105462f0c1445c945bc458a4570013801374523450932cb32bb30fa462a0c1545c845bb0d8845624555452245080130012f30fb462e462d462c46290c1645c745ba0bcc456145540d8044fa44ed30fc46270c1745c245b50bcd456045530b8444f944ec011f4626014145c645c545c445c145b945b845b745b40bce455f45520b8544f844eb30e80d97489b45bf45b20bcf455a454d0b8644f744ea30e70c53489a45be45b10139455e455d455c455945514550454f454c0b8744f244e530e530e3
          else
            0x33bc33693368336a312d35c4357234b8346633ba3367312e35c5357334b9346733af335d012135c6357434ba346833b0335e311a35c7357534bb346933b1335f31190144014234bc346a33b2336031173116311845fe45e434bd346b33b33361311545fd45e334d4013c013a33b43362310b45fc45e234e334d24596457c01340132310c45fb45e134d834c84595457b33cc452e4514310d45f645dc34d934c94594457a33db33ca452d451332c4012045fa45f945f845f545e045df45de45db34da34ca4593457933d033c0452c451232d332c2310945f345d934db34cb458e457433d133c1452b451132c832b8310845f245d80140013f459245914590458d
        else
          if p < 31 then
            0x12531ae31ad31ab31a931ac31aa319f31a031a10124317d317c317a3179317b3178316e35373538316f354635353170353b352b0123353c352c316c353d352d342f3430316b353e352e343e342d31693167316a353f352f34333423332733283168014501433434342433363325315d35ce357c34353425332b331b315e35cd357b34363426332c331c315f35cb35c935cc35793578357a34373427332d331d012235ca3577013d013b332e331e313b35bf356d34c63474332f331f313a35c0356e34c534730135013331383137313935c1356f34c334c134c434713470347233be336c313635c2357034c2346f33bd336b312c35c3357134b7346533bb33b9
          else
            0x12932223221321f321e3220321d32133214321501283201320031fe31fd31ff31fc31f231f331f4012731e031df31dd31dc31de31db31d131d231d3012631cf31ce31cc31ca31cd31cb31c031c131c2

private def classNumber (q : Fin (original.states + 1)) : Nat :=
  Nat.shiftRight (classPage (q.val / 128)) (12 * (q.val % 128)) % 4096

private abbrev live (q : Fin (original.states + 1)) : Prop := classNumber q < 4008

private def image (q : Fin (original.states + 1)) : Fin 4008 :=
  if h : live q then ⟨classNumber q, h⟩ else 0

private def representative (c : Fin 4008) : Fin (original.states + 1) :=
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
private theorem allRows : Checked 0 18605 :=
  (join 0 9280 9325
    (join 0 4608 4672
      (join 0 2304 2304
        (join 0 1152 1152
          (join 0 576 576
            (join 0 256 320
              (join 0 128 128
                (join 0 64 64
                  (block 0 64 (by decide +kernel))
                  (block 64 64 (by decide +kernel)))
                (join 128 64 64
                  (block 128 64 (by decide +kernel))
                  (block 192 64 (by decide +kernel))))
              (join 256 128 192
                (join 256 64 64
                  (block 256 64 (by decide +kernel))
                  (block 320 64 (by decide +kernel)))
                (join 384 64 128
                  (block 384 64 (by decide +kernel))
                  (join 448 64 64
                    (block 448 64 (by decide +kernel))
                    (block 512 64 (by decide +kernel))))))
            (join 576 256 320
              (join 576 128 128
                (join 576 64 64
                  (block 576 64 (by decide +kernel))
                  (block 640 64 (by decide +kernel)))
                (join 704 64 64
                  (block 704 64 (by decide +kernel))
                  (block 768 64 (by decide +kernel))))
              (join 832 128 192
                (join 832 64 64
                  (block 832 64 (by decide +kernel))
                  (block 896 64 (by decide +kernel)))
                (join 960 64 128
                  (block 960 64 (by decide +kernel))
                  (join 1024 64 64
                    (block 1024 64 (by decide +kernel))
                    (block 1088 64 (by decide +kernel)))))))
          (join 1152 576 576
            (join 1152 256 320
              (join 1152 128 128
                (join 1152 64 64
                  (block 1152 64 (by decide +kernel))
                  (block 1216 64 (by decide +kernel)))
                (join 1280 64 64
                  (block 1280 64 (by decide +kernel))
                  (block 1344 64 (by decide +kernel))))
              (join 1408 128 192
                (join 1408 64 64
                  (block 1408 64 (by decide +kernel))
                  (block 1472 64 (by decide +kernel)))
                (join 1536 64 128
                  (block 1536 64 (by decide +kernel))
                  (join 1600 64 64
                    (block 1600 64 (by decide +kernel))
                    (block 1664 64 (by decide +kernel))))))
            (join 1728 256 320
              (join 1728 128 128
                (join 1728 64 64
                  (block 1728 64 (by decide +kernel))
                  (block 1792 64 (by decide +kernel)))
                (join 1856 64 64
                  (block 1856 64 (by decide +kernel))
                  (block 1920 64 (by decide +kernel))))
              (join 1984 128 192
                (join 1984 64 64
                  (block 1984 64 (by decide +kernel))
                  (block 2048 64 (by decide +kernel)))
                (join 2112 64 128
                  (block 2112 64 (by decide +kernel))
                  (join 2176 64 64
                    (block 2176 64 (by decide +kernel))
                    (block 2240 64 (by decide +kernel))))))))
        (join 2304 1152 1152
          (join 2304 576 576
            (join 2304 256 320
              (join 2304 128 128
                (join 2304 64 64
                  (block 2304 64 (by decide +kernel))
                  (block 2368 64 (by decide +kernel)))
                (join 2432 64 64
                  (block 2432 64 (by decide +kernel))
                  (block 2496 64 (by decide +kernel))))
              (join 2560 128 192
                (join 2560 64 64
                  (block 2560 64 (by decide +kernel))
                  (block 2624 64 (by decide +kernel)))
                (join 2688 64 128
                  (block 2688 64 (by decide +kernel))
                  (join 2752 64 64
                    (block 2752 64 (by decide +kernel))
                    (block 2816 64 (by decide +kernel))))))
            (join 2880 256 320
              (join 2880 128 128
                (join 2880 64 64
                  (block 2880 64 (by decide +kernel))
                  (block 2944 64 (by decide +kernel)))
                (join 3008 64 64
                  (block 3008 64 (by decide +kernel))
                  (block 3072 64 (by decide +kernel))))
              (join 3136 128 192
                (join 3136 64 64
                  (block 3136 64 (by decide +kernel))
                  (block 3200 64 (by decide +kernel)))
                (join 3264 64 128
                  (block 3264 64 (by decide +kernel))
                  (join 3328 64 64
                    (block 3328 64 (by decide +kernel))
                    (block 3392 64 (by decide +kernel)))))))
          (join 3456 576 576
            (join 3456 256 320
              (join 3456 128 128
                (join 3456 64 64
                  (block 3456 64 (by decide +kernel))
                  (block 3520 64 (by decide +kernel)))
                (join 3584 64 64
                  (block 3584 64 (by decide +kernel))
                  (block 3648 64 (by decide +kernel))))
              (join 3712 128 192
                (join 3712 64 64
                  (block 3712 64 (by decide +kernel))
                  (block 3776 64 (by decide +kernel)))
                (join 3840 64 128
                  (block 3840 64 (by decide +kernel))
                  (join 3904 64 64
                    (block 3904 64 (by decide +kernel))
                    (block 3968 64 (by decide +kernel))))))
            (join 4032 256 320
              (join 4032 128 128
                (join 4032 64 64
                  (block 4032 64 (by decide +kernel))
                  (block 4096 64 (by decide +kernel)))
                (join 4160 64 64
                  (block 4160 64 (by decide +kernel))
                  (block 4224 64 (by decide +kernel))))
              (join 4288 128 192
                (join 4288 64 64
                  (block 4288 64 (by decide +kernel))
                  (block 4352 64 (by decide +kernel)))
                (join 4416 64 128
                  (block 4416 64 (by decide +kernel))
                  (join 4480 64 64
                    (block 4480 64 (by decide +kernel))
                    (block 4544 64 (by decide +kernel)))))))))
      (join 4608 2304 2368
        (join 4608 1152 1152
          (join 4608 576 576
            (join 4608 256 320
              (join 4608 128 128
                (join 4608 64 64
                  (block 4608 64 (by decide +kernel))
                  (block 4672 64 (by decide +kernel)))
                (join 4736 64 64
                  (block 4736 64 (by decide +kernel))
                  (block 4800 64 (by decide +kernel))))
              (join 4864 128 192
                (join 4864 64 64
                  (block 4864 64 (by decide +kernel))
                  (block 4928 64 (by decide +kernel)))
                (join 4992 64 128
                  (block 4992 64 (by decide +kernel))
                  (join 5056 64 64
                    (block 5056 64 (by decide +kernel))
                    (block 5120 64 (by decide +kernel))))))
            (join 5184 256 320
              (join 5184 128 128
                (join 5184 64 64
                  (block 5184 64 (by decide +kernel))
                  (block 5248 64 (by decide +kernel)))
                (join 5312 64 64
                  (block 5312 64 (by decide +kernel))
                  (block 5376 64 (by decide +kernel))))
              (join 5440 128 192
                (join 5440 64 64
                  (block 5440 64 (by decide +kernel))
                  (block 5504 64 (by decide +kernel)))
                (join 5568 64 128
                  (block 5568 64 (by decide +kernel))
                  (join 5632 64 64
                    (block 5632 64 (by decide +kernel))
                    (block 5696 64 (by decide +kernel)))))))
          (join 5760 576 576
            (join 5760 256 320
              (join 5760 128 128
                (join 5760 64 64
                  (block 5760 64 (by decide +kernel))
                  (block 5824 64 (by decide +kernel)))
                (join 5888 64 64
                  (block 5888 64 (by decide +kernel))
                  (block 5952 64 (by decide +kernel))))
              (join 6016 128 192
                (join 6016 64 64
                  (block 6016 64 (by decide +kernel))
                  (block 6080 64 (by decide +kernel)))
                (join 6144 64 128
                  (block 6144 64 (by decide +kernel))
                  (join 6208 64 64
                    (block 6208 64 (by decide +kernel))
                    (block 6272 64 (by decide +kernel))))))
            (join 6336 256 320
              (join 6336 128 128
                (join 6336 64 64
                  (block 6336 64 (by decide +kernel))
                  (block 6400 64 (by decide +kernel)))
                (join 6464 64 64
                  (block 6464 64 (by decide +kernel))
                  (block 6528 64 (by decide +kernel))))
              (join 6592 128 192
                (join 6592 64 64
                  (block 6592 64 (by decide +kernel))
                  (block 6656 64 (by decide +kernel)))
                (join 6720 64 128
                  (block 6720 64 (by decide +kernel))
                  (join 6784 64 64
                    (block 6784 64 (by decide +kernel))
                    (block 6848 64 (by decide +kernel))))))))
        (join 6912 1152 1216
          (join 6912 576 576
            (join 6912 256 320
              (join 6912 128 128
                (join 6912 64 64
                  (block 6912 64 (by decide +kernel))
                  (block 6976 64 (by decide +kernel)))
                (join 7040 64 64
                  (block 7040 64 (by decide +kernel))
                  (block 7104 64 (by decide +kernel))))
              (join 7168 128 192
                (join 7168 64 64
                  (block 7168 64 (by decide +kernel))
                  (block 7232 64 (by decide +kernel)))
                (join 7296 64 128
                  (block 7296 64 (by decide +kernel))
                  (join 7360 64 64
                    (block 7360 64 (by decide +kernel))
                    (block 7424 64 (by decide +kernel))))))
            (join 7488 256 320
              (join 7488 128 128
                (join 7488 64 64
                  (block 7488 64 (by decide +kernel))
                  (block 7552 64 (by decide +kernel)))
                (join 7616 64 64
                  (block 7616 64 (by decide +kernel))
                  (block 7680 64 (by decide +kernel))))
              (join 7744 128 192
                (join 7744 64 64
                  (block 7744 64 (by decide +kernel))
                  (block 7808 64 (by decide +kernel)))
                (join 7872 64 128
                  (block 7872 64 (by decide +kernel))
                  (join 7936 64 64
                    (block 7936 64 (by decide +kernel))
                    (block 8000 64 (by decide +kernel)))))))
          (join 8064 576 640
            (join 8064 256 320
              (join 8064 128 128
                (join 8064 64 64
                  (block 8064 64 (by decide +kernel))
                  (block 8128 64 (by decide +kernel)))
                (join 8192 64 64
                  (block 8192 64 (by decide +kernel))
                  (block 8256 64 (by decide +kernel))))
              (join 8320 128 192
                (join 8320 64 64
                  (block 8320 64 (by decide +kernel))
                  (block 8384 64 (by decide +kernel)))
                (join 8448 64 128
                  (block 8448 64 (by decide +kernel))
                  (join 8512 64 64
                    (block 8512 64 (by decide +kernel))
                    (block 8576 64 (by decide +kernel))))))
            (join 8640 320 320
              (join 8640 128 192
                (join 8640 64 64
                  (block 8640 64 (by decide +kernel))
                  (block 8704 64 (by decide +kernel)))
                (join 8768 64 128
                  (block 8768 64 (by decide +kernel))
                  (join 8832 64 64
                    (block 8832 64 (by decide +kernel))
                    (block 8896 64 (by decide +kernel)))))
              (join 8960 128 192
                (join 8960 64 64
                  (block 8960 64 (by decide +kernel))
                  (block 9024 64 (by decide +kernel)))
                (join 9088 64 128
                  (block 9088 64 (by decide +kernel))
                  (join 9152 64 64
                    (block 9152 64 (by decide +kernel))
                    (block 9216 64 (by decide +kernel))))))))))
    (join 9280 4672 4653
      (join 9280 2304 2368
        (join 9280 1152 1152
          (join 9280 576 576
            (join 9280 256 320
              (join 9280 128 128
                (join 9280 64 64
                  (block 9280 64 (by decide +kernel))
                  (block 9344 64 (by decide +kernel)))
                (join 9408 64 64
                  (block 9408 64 (by decide +kernel))
                  (block 9472 64 (by decide +kernel))))
              (join 9536 128 192
                (join 9536 64 64
                  (block 9536 64 (by decide +kernel))
                  (block 9600 64 (by decide +kernel)))
                (join 9664 64 128
                  (block 9664 64 (by decide +kernel))
                  (join 9728 64 64
                    (block 9728 64 (by decide +kernel))
                    (block 9792 64 (by decide +kernel))))))
            (join 9856 256 320
              (join 9856 128 128
                (join 9856 64 64
                  (block 9856 64 (by decide +kernel))
                  (block 9920 64 (by decide +kernel)))
                (join 9984 64 64
                  (block 9984 64 (by decide +kernel))
                  (block 10048 64 (by decide +kernel))))
              (join 10112 128 192
                (join 10112 64 64
                  (block 10112 64 (by decide +kernel))
                  (block 10176 64 (by decide +kernel)))
                (join 10240 64 128
                  (block 10240 64 (by decide +kernel))
                  (join 10304 64 64
                    (block 10304 64 (by decide +kernel))
                    (block 10368 64 (by decide +kernel)))))))
          (join 10432 576 576
            (join 10432 256 320
              (join 10432 128 128
                (join 10432 64 64
                  (block 10432 64 (by decide +kernel))
                  (block 10496 64 (by decide +kernel)))
                (join 10560 64 64
                  (block 10560 64 (by decide +kernel))
                  (block 10624 64 (by decide +kernel))))
              (join 10688 128 192
                (join 10688 64 64
                  (block 10688 64 (by decide +kernel))
                  (block 10752 64 (by decide +kernel)))
                (join 10816 64 128
                  (block 10816 64 (by decide +kernel))
                  (join 10880 64 64
                    (block 10880 64 (by decide +kernel))
                    (block 10944 64 (by decide +kernel))))))
            (join 11008 256 320
              (join 11008 128 128
                (join 11008 64 64
                  (block 11008 64 (by decide +kernel))
                  (block 11072 64 (by decide +kernel)))
                (join 11136 64 64
                  (block 11136 64 (by decide +kernel))
                  (block 11200 64 (by decide +kernel))))
              (join 11264 128 192
                (join 11264 64 64
                  (block 11264 64 (by decide +kernel))
                  (block 11328 64 (by decide +kernel)))
                (join 11392 64 128
                  (block 11392 64 (by decide +kernel))
                  (join 11456 64 64
                    (block 11456 64 (by decide +kernel))
                    (block 11520 64 (by decide +kernel))))))))
        (join 11584 1152 1216
          (join 11584 576 576
            (join 11584 256 320
              (join 11584 128 128
                (join 11584 64 64
                  (block 11584 64 (by decide +kernel))
                  (block 11648 64 (by decide +kernel)))
                (join 11712 64 64
                  (block 11712 64 (by decide +kernel))
                  (block 11776 64 (by decide +kernel))))
              (join 11840 128 192
                (join 11840 64 64
                  (block 11840 64 (by decide +kernel))
                  (block 11904 64 (by decide +kernel)))
                (join 11968 64 128
                  (block 11968 64 (by decide +kernel))
                  (join 12032 64 64
                    (block 12032 64 (by decide +kernel))
                    (block 12096 64 (by decide +kernel))))))
            (join 12160 256 320
              (join 12160 128 128
                (join 12160 64 64
                  (block 12160 64 (by decide +kernel))
                  (block 12224 64 (by decide +kernel)))
                (join 12288 64 64
                  (block 12288 64 (by decide +kernel))
                  (block 12352 64 (by decide +kernel))))
              (join 12416 128 192
                (join 12416 64 64
                  (block 12416 64 (by decide +kernel))
                  (block 12480 64 (by decide +kernel)))
                (join 12544 64 128
                  (block 12544 64 (by decide +kernel))
                  (join 12608 64 64
                    (block 12608 64 (by decide +kernel))
                    (block 12672 64 (by decide +kernel)))))))
          (join 12736 576 640
            (join 12736 256 320
              (join 12736 128 128
                (join 12736 64 64
                  (block 12736 64 (by decide +kernel))
                  (block 12800 64 (by decide +kernel)))
                (join 12864 64 64
                  (block 12864 64 (by decide +kernel))
                  (block 12928 64 (by decide +kernel))))
              (join 12992 128 192
                (join 12992 64 64
                  (block 12992 64 (by decide +kernel))
                  (block 13056 64 (by decide +kernel)))
                (join 13120 64 128
                  (block 13120 64 (by decide +kernel))
                  (join 13184 64 64
                    (block 13184 64 (by decide +kernel))
                    (block 13248 64 (by decide +kernel))))))
            (join 13312 320 320
              (join 13312 128 192
                (join 13312 64 64
                  (block 13312 64 (by decide +kernel))
                  (block 13376 64 (by decide +kernel)))
                (join 13440 64 128
                  (block 13440 64 (by decide +kernel))
                  (join 13504 64 64
                    (block 13504 64 (by decide +kernel))
                    (block 13568 64 (by decide +kernel)))))
              (join 13632 128 192
                (join 13632 64 64
                  (block 13632 64 (by decide +kernel))
                  (block 13696 64 (by decide +kernel)))
                (join 13760 64 128
                  (block 13760 64 (by decide +kernel))
                  (join 13824 64 64
                    (block 13824 64 (by decide +kernel))
                    (block 13888 64 (by decide +kernel)))))))))
      (join 13952 2304 2349
        (join 13952 1152 1152
          (join 13952 576 576
            (join 13952 256 320
              (join 13952 128 128
                (join 13952 64 64
                  (block 13952 64 (by decide +kernel))
                  (block 14016 64 (by decide +kernel)))
                (join 14080 64 64
                  (block 14080 64 (by decide +kernel))
                  (block 14144 64 (by decide +kernel))))
              (join 14208 128 192
                (join 14208 64 64
                  (block 14208 64 (by decide +kernel))
                  (block 14272 64 (by decide +kernel)))
                (join 14336 64 128
                  (block 14336 64 (by decide +kernel))
                  (join 14400 64 64
                    (block 14400 64 (by decide +kernel))
                    (block 14464 64 (by decide +kernel))))))
            (join 14528 256 320
              (join 14528 128 128
                (join 14528 64 64
                  (block 14528 64 (by decide +kernel))
                  (block 14592 64 (by decide +kernel)))
                (join 14656 64 64
                  (block 14656 64 (by decide +kernel))
                  (block 14720 64 (by decide +kernel))))
              (join 14784 128 192
                (join 14784 64 64
                  (block 14784 64 (by decide +kernel))
                  (block 14848 64 (by decide +kernel)))
                (join 14912 64 128
                  (block 14912 64 (by decide +kernel))
                  (join 14976 64 64
                    (block 14976 64 (by decide +kernel))
                    (block 15040 64 (by decide +kernel)))))))
          (join 15104 576 576
            (join 15104 256 320
              (join 15104 128 128
                (join 15104 64 64
                  (block 15104 64 (by decide +kernel))
                  (block 15168 64 (by decide +kernel)))
                (join 15232 64 64
                  (block 15232 64 (by decide +kernel))
                  (block 15296 64 (by decide +kernel))))
              (join 15360 128 192
                (join 15360 64 64
                  (block 15360 64 (by decide +kernel))
                  (block 15424 64 (by decide +kernel)))
                (join 15488 64 128
                  (block 15488 64 (by decide +kernel))
                  (join 15552 64 64
                    (block 15552 64 (by decide +kernel))
                    (block 15616 64 (by decide +kernel))))))
            (join 15680 256 320
              (join 15680 128 128
                (join 15680 64 64
                  (block 15680 64 (by decide +kernel))
                  (block 15744 64 (by decide +kernel)))
                (join 15808 64 64
                  (block 15808 64 (by decide +kernel))
                  (block 15872 64 (by decide +kernel))))
              (join 15936 128 192
                (join 15936 64 64
                  (block 15936 64 (by decide +kernel))
                  (block 16000 64 (by decide +kernel)))
                (join 16064 64 128
                  (block 16064 64 (by decide +kernel))
                  (join 16128 64 64
                    (block 16128 64 (by decide +kernel))
                    (block 16192 64 (by decide +kernel))))))))
        (join 16256 1152 1197
          (join 16256 576 576
            (join 16256 256 320
              (join 16256 128 128
                (join 16256 64 64
                  (block 16256 64 (by decide +kernel))
                  (block 16320 64 (by decide +kernel)))
                (join 16384 64 64
                  (block 16384 64 (by decide +kernel))
                  (block 16448 64 (by decide +kernel))))
              (join 16512 128 192
                (join 16512 64 64
                  (block 16512 64 (by decide +kernel))
                  (block 16576 64 (by decide +kernel)))
                (join 16640 64 128
                  (block 16640 64 (by decide +kernel))
                  (join 16704 64 64
                    (block 16704 64 (by decide +kernel))
                    (block 16768 64 (by decide +kernel))))))
            (join 16832 256 320
              (join 16832 128 128
                (join 16832 64 64
                  (block 16832 64 (by decide +kernel))
                  (block 16896 64 (by decide +kernel)))
                (join 16960 64 64
                  (block 16960 64 (by decide +kernel))
                  (block 17024 64 (by decide +kernel))))
              (join 17088 128 192
                (join 17088 64 64
                  (block 17088 64 (by decide +kernel))
                  (block 17152 64 (by decide +kernel)))
                (join 17216 64 128
                  (block 17216 64 (by decide +kernel))
                  (join 17280 64 64
                    (block 17280 64 (by decide +kernel))
                    (block 17344 64 (by decide +kernel)))))))
          (join 17408 576 621
            (join 17408 256 320
              (join 17408 128 128
                (join 17408 64 64
                  (block 17408 64 (by decide +kernel))
                  (block 17472 64 (by decide +kernel)))
                (join 17536 64 64
                  (block 17536 64 (by decide +kernel))
                  (block 17600 64 (by decide +kernel))))
              (join 17664 128 192
                (join 17664 64 64
                  (block 17664 64 (by decide +kernel))
                  (block 17728 64 (by decide +kernel)))
                (join 17792 64 128
                  (block 17792 64 (by decide +kernel))
                  (join 17856 64 64
                    (block 17856 64 (by decide +kernel))
                    (block 17920 64 (by decide +kernel))))))
            (join 17984 320 301
              (join 17984 128 192
                (join 17984 64 64
                  (block 17984 64 (by decide +kernel))
                  (block 18048 64 (by decide +kernel)))
                (join 18112 64 128
                  (block 18112 64 (by decide +kernel))
                  (join 18176 64 64
                    (block 18176 64 (by decide +kernel))
                    (block 18240 64 (by decide +kernel)))))
              (join 18304 128 173
                (join 18304 64 64
                  (block 18304 64 (by decide +kernel))
                  (block 18368 64 (by decide +kernel)))
                (join 18432 64 109
                  (block 18432 64 (by decide +kernel))
                  (join 18496 64 45
                    (block 18496 64 (by decide +kernel))
                    (block 18560 45 (by decide +kernel)))))))))))

private theorem checkedEdge (q : Fin (original.states + 1)) (hq : live q) (a : Symbol) :
    edgeOK q a = true := by
  have hi : q.val < 18605 := q.isLt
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
private def certificate : QuotientTable original where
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

private def compact : Machine := quotientMachine original certificate

private theorem compact_fits : compact.states + 1 ≤ 4096 := by
  change 4008 ≤ 4096
  decide +kernel

def network : WordNetwork.Program 4008 := WordNetwork.compile compact compact_fits

theorem compact_start : network.start = 0 := by decide +kernel

/-- The actual bit loader and all fuel budgets give the same complete
halt, or the same exhaustion, as the uncompressed ordinary compiler. -/
theorem network_run (fuel : Nat) (input : List Bool) :
    WordNetwork.run network fuel (WordNetwork.initial network input) =
      (Complexity.runInput (Complexity.StackCompile.compile checker) fuel input).map
        (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t)) := by
  let encodeResult : Option (Bool × Tape) → Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape)) :=
    fun result => result.map (fun (b, t) => Sum.inr (b, WordNetwork.encodeTape t))
  have initial : WordNetwork.initial network input =
      WordNetwork.encodeConfig compact compact_fits (Complexity.initial compact input) :=
    WordNetwork.initial_encode compact compact_fits input
  have compactRun : Complexity.run compact fuel (Complexity.initial compact input) =
      Complexity.runInput original fuel input :=
    preserve original certificate fuel original.start (Tape.ofInput input) certificate.startLive
  change WordNetwork.run network fuel (WordNetwork.initial network input) =
    encodeResult (Complexity.runInput original fuel input)
  calc
    _ = WordNetwork.run network fuel
        (WordNetwork.encodeConfig compact compact_fits (Complexity.initial compact input)) :=
      congrArg (WordNetwork.run network fuel) initial
    _ = encodeResult (Complexity.run compact fuel (Complexity.initial compact input)) :=
      WordNetwork.run_encode compact compact_fits fuel (Complexity.initial compact input)
    _ = _ := congrArg encodeResult compactRun

/-- Any finite actual stack execution has the same observation on the
fitting word network, with the original single-tape budget and output. -/
theorem stack_to_network (input : List Bool) (steps : Nat)
    (result : Bool × Complexity.StackMachine.Registers checker.stacks)
    (run : Complexity.StackMachine.runInput checker steps input = some result) :
    ∃ fuel tape, fuel ≤ Complexity.StackCompile.budget checker input.length steps ∧
      WordNetwork.run network fuel (WordNetwork.initial network input) =
        some (.inr (result.1, WordNetwork.encodeTape tape)) ∧
      tape.output = result.2 0 ∧ tape.size ≤ input.length + 2 * fuel := by
  obtain ⟨fuel, tape, budget, physical, observed⟩ :=
    Complexity.StackCompile.simulate checker steps input result run
  have space := Complexity.run_size_le (Complexity.StackCompile.compile checker)
    fuel (Complexity.initial _ input) (result.1, tape) physical
  refine ⟨fuel, tape, budget, ?_, observed, ?_⟩
  · simpa only [physical, Option.map_some] using network_run fuel input
  · simpa only [Complexity.initial, Tape.size_ofInput] using space

/-- A missing token or an extra packet is observed as the malformed
result. No inference result can hide a later grammar error. -/
theorem network_malformed (input : List Bool) (invalid : TypedSKCodec.decodeInput input = none) :
    ∃ fuel tape,
      fuel ≤ Complexity.StackCompile.budget checker input.length (22 * input.length + 18) ∧
      WordNetwork.run network fuel (WordNetwork.initial network input) =
        some (.inr (false, WordNetwork.encodeTape tape)) ∧
      tape.output = TypedSKCodec.encodeResult .malformed ∧
      tape.size ≤ input.length + 2 * fuel := by
  obtain ⟨steps, registers, size, source, payload⟩ :=
    TypedSKCheckMachine.checker_malformed input invalid
  obtain ⟨fuel, tape, budget, observation, output, space⟩ :=
    stack_to_network input steps (false, registers) source
  exact ⟨fuel, tape, le_trans budget (Complexity.StackCompile.budget_mono checker _ size),
    observation, output.trans payload, space⟩

/-- Every raw input has a finite execution with the original annotated
checker result. The finite-control network exposes the same code on its
actual terminal tape, including both forms of rejection. -/
theorem checker_network_total (input : List Bool) :
    let result := TypedSKCodec.checkInput input
    let decision := match result with
      | .accepted _ => true
      | .malformed => false
      | .rejected => false
    ∃ steps fuel tape registers,
      Complexity.StackMachine.runInput checker steps input = some (decision, registers) ∧
      fuel ≤ Complexity.StackCompile.budget checker input.length
        (TypedSKCheckMachine.stackBudget input.length) ∧
      WordNetwork.run network fuel (WordNetwork.initial network input) =
        some (.inr (decision, WordNetwork.encodeTape tape)) ∧
      tape.output = TypedSKCodec.encodeResult result ∧
      tape.size ≤ input.length + 2 * fuel := by
  obtain ⟨steps, registers, bound, source, payload⟩ := TypedSKCheckMachine.checker_total input
  obtain ⟨fuel, tape, budget, observation, output, size⟩ := stack_to_network input steps _ source
  have lengthBudget := Complexity.StackCompile.budget_mono checker input.length bound
  exact ⟨steps, fuel, tape, registers, source, le_trans budget lengthBudget,
    observation, output.trans payload, size⟩

/-- All successful observations, at any budget, carry the same codec
decision and result. Fuel exhaustion is a separate observation. -/
theorem checker_network_observation (input : List Bool) (fuel : Nat) (b : Bool) (t : Tape)
    (run : WordNetwork.run network fuel (WordNetwork.initial network input) =
      some (.inr (b, WordNetwork.encodeTape t))) :
    b = (match TypedSKCodec.checkInput input with
      | .accepted _ => true
      | .malformed => false
      | .rejected => false) ∧
    t.output = TypedSKCodec.encodeResult (TypedSKCodec.checkInput input) := by
  obtain ⟨_, enough, actual, _, _, _, done, payload, _⟩ := checker_network_total input
  have first := network_run fuel input
  have second := network_run enough input
  rw [run] at first
  rw [done] at second
  cases firstRun : Complexity.runInput (Complexity.StackCompile.compile checker) fuel input with
  | none => simp [firstRun] at first
  | some firstResult =>
    cases secondRun : Complexity.runInput (Complexity.StackCompile.compile checker) enough input with
    | none => simp [secondRun] at second
    | some secondResult =>
      have same := Complexity.run_deterministic (Complexity.StackCompile.compile checker)
        (Complexity.initial _ input) firstRun secondRun
      rw [firstRun, same, ← secondRun] at first
      rw [← second] at first
      have observed := Sum.inr.inj (Option.some.inj first)
      have tape : WordNetwork.encodeTape t = WordNetwork.encodeTape actual := congrArg Prod.snd observed
      have decoded := congrArg WordNetwork.decodeTape tape
      have equal : t = actual := by simpa only [WordNetwork.decode_encode_tape, Option.some.injEq]
        using decoded
      exact ⟨congrArg Prod.fst observed, (congrArg Tape.output equal).trans payload⟩

end D5.S0.Rewriting.TypedSKCheckNetwork
