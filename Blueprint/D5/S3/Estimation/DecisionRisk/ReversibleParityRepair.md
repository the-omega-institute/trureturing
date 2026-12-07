# Optimal reversible repair of two trigram parities

## Abstract

Two trigram parities classify 64 addresses into three screens. Require the edited address and one saved bit to determine the original word. At most 32 inputs can then reach either horizontal screen. With strictly ordered losses the slope changes at 16 edits, and the minimum is constant from 32 edits onward. The same formula covers tied losses.

**Theorem 1.1 (The one-bit loss frontier).**

$$L_{min} = (32-t)V + (16+t-r)W + (16+r)S$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/ReversibleParityRepair.reversible_parity_repair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split a six-bit address into two triples. Equal parities select the vertical screen (32 words). The two orders of unequal parity select the two horizontal screens (16 words each). Designate either horizontal screen as cheap. Write V ≥ W ≥ S for the real losses of the vertical, other horizontal, and cheap screens respectively.

An encoder sends each input to an edited six-bit word and one saved bit. The joint output must determine the input. Its edit cost adds the physical six-coordinate Hamming distances over all 64 inputs. Its loss adds the loss of the edited word over those same inputs. For every natural budget K let r=min(K,16) and t=min(K,32). The displayed minimum is over all injective encoders using at most K edits. The explicit encoder uses exactly t edits and attains it. Equal losses are allowed.

Each source parity class has sixteen words. Fix one pivot bit per triple, and index the words in each class using the four nonpivot bits. Move the first r words of one vertical parity class onto the cheap screen. Move the first t−r words of the other vertical class onto the other horizontal screen. Each move flips the pivot of exactly one triple. Record whether a move occurred. In a marked output the horizontal class identifies the original vertical class, and its parity determines which pivot to restore. Unmarked words read back unchanged.

For every injective encoder, the cheap screen has sixteen output words and two labels per word, giving at most 32 cheap outputs. A changed screen costs at least one edit. Thus at least 48−r outputs are noncheap and at least 32−t are vertical. Writing the loss as 64S plus W−S times the noncheap count plus V−W times the vertical count gives the lower bound. The explicit encoder attains both count bounds simultaneously, even when some losses coincide.

With losses (3,2,1) and budget 32, the optimum is 96. The marked outputs allow all vertical inputs to move. Half of the 64 inputs still reach the other horizontal screen. A readout assigning both horizontal screens the cheap loss would report 64 for the same optimal encoder.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/ReversibleParityRepair.reversible_parity_repair`
