# Binary machine supply

The finite binary single-tape model, stack-program algebra, compiler, simulation, numerical polynomial bounds, composition and 3-SAT hardness are licensed content from [RBarish-UTokyo/NPCompleteness-Lean4](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/tree/3e603e795b44fedcf7d6dd65b7d1e30547ead925). The source revision is `3e603e795b44fedcf7d6dd65b7d1e30547ead925`. The full Apache-2.0 license is in `RBarishBinaryMachine-LICENSE.txt`; the immutable archive contains no NOTICE file. Source copyright notices, where present, remain in the corresponding source.

The immutable [source archive](https://codeload.github.com/RBarish-UTokyo/NPCompleteness-Lean4/tar.gz/3e603e795b44fedcf7d6dd65b7d1e30547ead925) has SHA-256 `1c0f46a8ccc32a190cf74266fa0ab81ed91263b7b7d2155cedfe677b7d614230`.

The upstream toolchain is `leanprover/lean4:v4.35.0-rc2`. The repository uses `leanprover/lean4:v4.35.0` and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Unequal toolchain pins rule out a package dependency. These are ordinary content ports. The original proof bodies are preserved in the Cook–Levin and 3-SAT slice. The existing `Reductions` port uses OmegaMath composition with the original transducer and language predicates. Adaptations add repository headers and provenance, and replace the module import prefix `Complexity` by `D5.S0.Computability.BinaryMachine`. The mathematical namespace remains `Complexity`. These supplied proofs carry no claim of new mathematical authorship.

## Replacement contract

At a change to this repository's own toolchain or mathlib pin, inspect that pinned dependency's compiled environment for the finite declaration set in each source module below. A replacement must supply the same finite local-instruction `Machine` semantics, initial binary tape, accepting/rejecting result, contiguous bit output, and uniform polynomial bounds. Candidate declaration types and their recursive definition dependencies must be definitionally equal after the explicit namespace renaming; a compiled Lean equivalence and transport may replace definitional equality. For each matched module, replace every live import and reference by the pinned declaration and remove the corresponding port and its mirror. A merely announced or unmerged upstream submission does not meet this contract. Absence of a match retains the ordinary port; no package, pin or compatibility layer is changed.

The finite declaration set is exactly the author-written declarations of the listed immutable modules, with their original qualified names. The original source hash identifies those names and types, making the presence, type comparison and transport checks decidable against this repository's installed pin. Removal is modulewise only when all its live declarations and downstream semantics are transported.

| Repository module | Original source | Original SHA-256 |
| --- | --- | --- |
| `BinaryMachine/Machine` | `Complexity/Machine.lean` | `9e2a577620b36abac6a312c8c63c91d46086bec3a3e0ce1744cd91672490ef41` |
| `BinaryMachine/StackMachine` | `Complexity/StackMachine.lean` | `3b73fabb61a95b032eea67b5414349f943f0dc909445d1333be9d3eeae9d9c26` |
| `BinaryMachine/StackProgram` | `Complexity/StackProgram.lean` | `beb3a101d59b39fa305c40debbf1e18755e0a841c188d2457f6bdecd5b56698c` |
| `BinaryMachine/StackCompiler` | `Complexity/StackCompiler.lean` | `d234cddf5c523b660aee5ef3b3bb8dcb5ce5068325608ad7e1aa41e243f1f698` |
| `BinaryMachine/TapeEquiv` | `Complexity/TapeEquiv.lean` | `5cde4fd1b96a8ec69f6355ba33dcf915969b525852efd243efdc358e188f3e12` |
| `BinaryMachine/StackPop` | `Complexity/StackPop.lean` | `2b0c1aab9964965d3b30be1367b731c41e13d61b2fc77dc8baf3244f9bbf6767` |
| `BinaryMachine/StackEncoding` | `Complexity/StackEncoding.lean` | `118ecb7ccd674a563185fda627a0b42c70dcf0d97a4bbebf2dd373b1cbb0515e` |
| `BinaryMachine/StackSimulation` | `Complexity/StackSimulation.lean` | `8b09665d32989ccbef3c4675af4bef5ed0e55e59d4f5f86dd203d43b77bde514` |
| `BinaryMachine/StackWords` | `Complexity/StackWords.lean` | `47112ad7b6800f78fde62821096db3bda4888948eda5b2ba475b27012d0eb6ac` |
| `BinaryMachine/TapeToStacks` | `Complexity/TapeToStacks.lean` | `b574b232a57fabe54d9183b552b8ee672447e1754e10a7b74386c4d0893755e6` |
| `BinaryMachine/Classes` | `Complexity/Classes.lean` | `b18405b1a7908525eba48d37cea9efb57d8938c81ae7562dcc1f2cbeca940ab5` |
| `BinaryMachine/Clock` | `Complexity/Clock.lean` | `6cad6280a44151f0a6fdf84cd06c52aacf664c207f7be3aebcfd354b78d95e9b` |
| `BinaryMachine/PolynomialBound` | `Complexity/PolynomialBound.lean` | `00ffd84a688e413e883bc43c152a5d802d141e92d6b05a536739e258273163d5` |
| `BinaryMachine/StackInit` | `Complexity/StackInit.lean` | `49f7d1d4018c3f247e0fdd531bb0206ae7ae3fcffd17079385b44bb736c1438c` |
| `BinaryMachine/StackCompile` | `Complexity/StackCompile.lean` | `470640ff7e2fa43e59164c1f5dba1b7e652b8260661d246235372c666482599f` |
| `BinaryMachine/Composition` | `Complexity/Composition.lean` | `f9d85502b0789772767afa5f87b80f0ec46e9c7a63ef1bd22c22155ab3e68912` |
| `BinaryMachine/Reductions` | `Complexity/Reductions.lean` | `ebbff88f92bf1a9656492bc5e83741ec9316f808f22821f1b24bde16b5d8a4f0` |

## Unary and pair decoding slice

`UnaryWords` retains only `SAT.Word`, `SAT.Parser`, `SAT.writeNat`, `SAT.readNat`, `SAT.readNat_writeNat`, `SAT.readNat_eq_some`, and `SATBounds.writeNat_length`. Their proof bodies are unchanged. `StackParse` imports this slice instead of the full SATBounds module; `StackPair` imports the original StackParse and Classes under their repository module names. These modules supply the unary prefix and its primitive execution. The SAT port reuses the same seven declarations. The replacement contract above includes exactly these seven declarations and all author-written declarations of StackParse and StackPair.

| Original source | Original SHA-256 |
| --- | --- |
| `Complexity/SAT.lean` | `56edf8fccc9aa9186b8f9ac1f5cec071e05be0c5999d22a1352d41e0851f890c` |
| `Complexity/SATBounds.lean` | `c728045b2b275c78b5349f799831b85c5b04e26ed74168afe2c0fcf294d6e91f` |
| `Complexity/StackParse.lean` | `d6d2d6a063be3515c740c77fcd287d700379879abf1d84c93bf821160cc69b04` |
| `Complexity/StackPair.lean` | `3b776d72b75b74fae2e2b07a191033da5106f8544f1c7f0c0eb61596cbd6acda` |

## Cook–Levin and signed 3-SAT hardness

`Complexity.threeSAT_np_hard : Complexity.NPHard Complexity.SAT.ThreeSAT` is the adopted hardness theorem. `ThreeSAT` accepts the precise signed CNF encodings from the pinned source. Formula and clause lengths and variable indices are unary, each literal has a sign bit, and the parser requires complete consumption. Clauses may contain zero to three literals. The empty formula is satisfiable and an empty clause is unsatisfiable.

The port uses the existing `Machine`, `Classes`, `UnaryWords`, `StackParse` and `Reductions` declarations. `SAT` and `SATBounds` omit the exact seven declarations already in `UnaryWords`. `StackThreeSATLiteral` contains the original `StackThreeSAT` declarations before `ClauseLabel`, and `StackThreeSAT` contains the declarations from `ClauseLabel` onward. The `NPCompleteness` slice retains `InNP.polyRed_sat`, `InNP.polyRed_threeSAT` and `threeSAT_np_hard`. The proof bodies of the retained declarations are unchanged.

The finite replacement contract applies to the retained declarations in the following table. For split or sliced modules the retained declaration set is the set present in the repository module, with original qualified names. A replacement must also preserve the exact SAT encoding and language predicates on every Boolean word and use the same polynomial-time reduction predicate.

| Repository module | Original source | Original SHA-256 |
| --- | --- | --- |
| `BinaryMachine/BoundedExecution` | `Complexity/BoundedExecution.lean` | `30256ae8d5c60585331253aee374359394c6db1e068e00bd895cba652fe2ae90` |
| `BinaryMachine/CSPSAT` | `Complexity/CSPSAT.lean` | `30c0bad9fdbdf653de1da22619e1a8ea3a6c61addf6d4d418d7e6ab747925af8` |
| `BinaryMachine/ChainThreeSAT` | `Complexity/ChainThreeSAT.lean` | `5f39489b6635aafebec69460c3f9463ac71aa3eedd96bf3143bef703eb9a32a5` |
| `BinaryMachine/ConstraintEmitter` | `Complexity/ConstraintEmitter.lean` | `535abe49068cddaedb0e6f99e2f0b332d24729d6c5603c9b35cc5d0384fa859f` |
| `BinaryMachine/Constraints` | `Complexity/Constraints.lean` | `1c0ef814d70297a72451eb08b5930f776dc59bfd420ac267923660c404792fe3` |
| `BinaryMachine/CookLevin` | `Complexity/CookLevin.lean` | `20414ef44a9560beacad1a02b3d9cf5ed6708983f43982664e9d03ff03f2a244` |
| `BinaryMachine/CookLevinEmitter` | `Complexity/CookLevinEmitter.lean` | `444735070031dddec6911057ad90c1ff4e3fd9d90f5bf8de10952731e07e6dcb` |
| `BinaryMachine/EmitterTableauTools` | `Complexity/EmitterTableauTools.lean` | `cc214ced94015cffd61f061e3b84f82e1ade307bc8e3707b56f8d812975fbb8b` |
| `BinaryMachine/EmitterTools` | `Complexity/EmitterTools.lean` | `2aab22297fa1c77b38eff67af611f55cba807f4a6a407f04304688dcc1476d36` |
| `BinaryMachine/Execution` | `Complexity/Execution.lean` | `fdd6afe34ef68e9b9c740e33fe7cf996177124ec8e867f4541114fdd780156e6` |
| `BinaryMachine/FinalEmitter` | `Complexity/FinalEmitter.lean` | `0a8e19fe295887812adc83b975301ed94c37ec1a3cccb5ee8f57363ad5ff0614` |
| `BinaryMachine/FiniteRows` | `Complexity/FiniteRows.lean` | `e99ecef084a3771daba7489fc94d8fba44879a2ca5fc19e8cfc69cda24ac9101` |
| `BinaryMachine/InitialEmitter` | `Complexity/InitialEmitter.lean` | `35a18c09aca810ddef748c2f6f5b0873ea638a459030e9fcab738ad6ad7f9937` |
| `BinaryMachine/InitialWord` | `Complexity/InitialWord.lean` | `17d4e310a06ad6c08946799033267d9a6fdcdedcc9e827cba01a4dc4428d4baf` |
| `BinaryMachine/LocalConstraint` | `Complexity/LocalConstraint.lean` | `e44556d491e56e0b10527c46ff03b3f11784624eb44409c9c48b2b2cbc50ff8f` |
| `BinaryMachine/MachineEmitter` | `Complexity/MachineEmitter.lean` | `e0490135da7405f8059256148cb8584e56d93f3574181b61345032604f2439dd` |
| `BinaryMachine/NPCompleteness` | `Complexity/NPCompleteness.lean` | `e98f205a013148d3fc50b509603a1baa82e2a9c286d3c34596f9c492ec313600` |
| `BinaryMachine/OneHotEmitter` | `Complexity/OneHotEmitter.lean` | `80dee5a3fa042f62986545ab67eb48b051e96bbea4e48b30b0e43ca317e63faf` |
| `BinaryMachine/RawConstraint` | `Complexity/RawConstraint.lean` | `687e68ed3253400897072eae39393d852a37a35b93ae096fd1aee90ed1fcca02` |
| `BinaryMachine/SAT` | `Complexity/SAT.lean` | `56edf8fccc9aa9186b8f9ac1f5cec071e05be0c5999d22a1352d41e0851f890c` |
| `BinaryMachine/SATBounds` | `Complexity/SATBounds.lean` | `c728045b2b275c78b5349f799831b85c5b04e26ed74168afe2c0fcf294d6e91f` |
| `BinaryMachine/StackTableauArithmetic` | `Complexity/StackTableauArithmetic.lean` | `351b7175be3c056b478c85f966605d26323035e6cdb8ea73da3297ad29cfeb3b` |
| `BinaryMachine/StackTableauBodyBoundedSpec` | `Complexity/StackTableauBodyBoundedSpec.lean` | `54258743cb2762809479961b31893af32002a212dd58b98ae51d18cf5a0bc7f0` |
| `BinaryMachine/StackTableauBodyBounds` | `Complexity/StackTableauBodyBounds.lean` | `b14f48556767c2951a9f9b57d820f4604996546330dcf1371185c6c502e6ec46` |
| `BinaryMachine/StackTableauBodySpec` | `Complexity/StackTableauBodySpec.lean` | `3eff2e8437a0d29c3e97001d4693a421a957a3687e68e39543dc23d6dae32649` |
| `BinaryMachine/StackTableauBounds` | `Complexity/StackTableauBounds.lean` | `f42a485cc5f212f3b50f1c25f1af50d1b9544a07c8732d30bd52f73f5b78e081` |
| `BinaryMachine/StackTableauBranchBounds` | `Complexity/StackTableauBranchBounds.lean` | `f87e39a3fa01e7719ecf5eacd33ee954d76f5d01b8b00ecf9bb8f7a65342b4d6` |
| `BinaryMachine/StackTableauBranchCorrect` | `Complexity/StackTableauBranchCorrect.lean` | `f1c0ed8c555cc0b638da2d14d0b4cbc1aa51865b6a3c558ab58d40822a2e0fce` |
| `BinaryMachine/StackTableauEmitter` | `Complexity/StackTableauEmitter.lean` | `287a883059aec23cae403d3fe253a0cf16b96320833a9629ed89121c886b342e` |
| `BinaryMachine/StackTableauEmitterCompile` | `Complexity/StackTableauEmitterCompile.lean` | `efba37662b34a1c363ad81c233ae107d22f2d5466a195b551a0a7782480e2947` |
| `BinaryMachine/StackTableauEmitterCorrect` | `Complexity/StackTableauEmitterCorrect.lean` | `9ef5a421ef0af45378a617ce9e8ae64ccd432209afcfa68133d75456e6ee1b31` |
| `BinaryMachine/StackTableauFits` | `Complexity/StackTableauFits.lean` | `d535c242924b3f119c42351a8e6eeae3bbff17c7e875470b1353862c44ab5512` |
| `BinaryMachine/StackTableauLiteralBounds` | `Complexity/StackTableauLiteralBounds.lean` | `6fb5a1c878ca4dcc2ed80ae5862f55fac1ddd7359e85bfe7a1560114641388fe` |
| `BinaryMachine/StackTableauLiteralCorrect` | `Complexity/StackTableauLiteralCorrect.lean` | `86bf17f8346c9e90949b6761d5536f3fb6a236b949a7d5b3f9965e7194d2a81b` |
| `BinaryMachine/StackTableauLoopBounds` | `Complexity/StackTableauLoopBounds.lean` | `fa446f7ec253064bbc83c21156191fb5c9e63e005c8690e90f278ede541a4bf7` |
| `BinaryMachine/StackTableauLoopCorrect` | `Complexity/StackTableauLoopCorrect.lean` | `235a8f996664c0a565fbceca7b873760c061a278c0834b9bfb2d54765fc9d873` |
| `BinaryMachine/StackTableauMachineBounds` | `Complexity/StackTableauMachineBounds.lean` | `3692d2964b5c3be5ce2c5f22084cf213e57e63b2990e97a6b73617ad09b4ebba` |
| `BinaryMachine/StackTableauNumBounds` | `Complexity/StackTableauNumBounds.lean` | `5d087760eb12e49f4fee4b4a214fb2b358a6534cab1f013219d48addc0967c2e` |
| `BinaryMachine/StackTableauNumCorrect` | `Complexity/StackTableauNumCorrect.lean` | `5a669571aab3702cce108676914d1625fe2acd5d9a35a6605b831600aba773c6` |
| `BinaryMachine/StackTableauProgram` | `Complexity/StackTableauProgram.lean` | `b57c0843d657e92aef87ae083ca2b7f923f7597c88cc6353ed099fe39486d3a6` |
| `BinaryMachine/StackThreeSAT` | `Complexity/StackThreeSAT.lean` | `73998e218b59c5134fb4ada651d6c7a845313871ec50c2dd02281fb9b4994229` |
| `BinaryMachine/StackThreeSATLiteral` | `Complexity/StackThreeSAT.lean` | `73998e218b59c5134fb4ada651d6c7a845313871ec50c2dd02281fb9b4994229` |
| `BinaryMachine/StackThreeSATReduction` | `Complexity/StackThreeSATReduction.lean` | `38bbe4d77597c06f0095e739d7d97e23eeb022ba31994ae04a831f51d29bbbc9` |
| `BinaryMachine/StackThreeSATSemantics` | `Complexity/StackThreeSATSemantics.lean` | `0de910075578006d8d7945cd33b6af09e748be388997de22d4cbbb233b54ea1c` |
| `BinaryMachine/Tableau` | `Complexity/Tableau.lean` | `5eb6b469d8f37ab3587f7056d3ae334059790afd423aad07c2fd51946a705bbc` |
| `BinaryMachine/ThreeSAT` | `Complexity/ThreeSAT.lean` | `a36e0bdbbf019a7cb7132e5b95445e5a5d07f5942d162a55c0a8ea85582de037` |
| `BinaryMachine/TransitionEmitter` | `Complexity/TransitionEmitter.lean` | `e38cb988e3ce41acd40c5883680e5f5acd1f8291cbd256263a05939e46b21598` |
| `BinaryMachine/WordShape` | `Complexity/WordShape.lean` | `e7da00bf09c7639fc1410c36ec5249fbec468165866e35cd1cf5623703512db9` |
