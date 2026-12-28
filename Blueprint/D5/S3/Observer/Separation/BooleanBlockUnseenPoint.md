# Learning the answer at one unseen input

## Abstract

One Boolean summary per block can force the answer at an unseen input from four point labels, exactly when a block has at least three values and a different block has at least two.

The domain is a full Cartesian product. Each block sends one Boolean value to an arbitrary common output table. For a fixed query, the possible answers are the outputs of all realized functions agreeing with the observed labels. The output type has at least two values.

**Theorem 1.1 (At most three samples leave two answers).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.three_samples_ambiguous`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.three_samples_ambiguous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every realizable sample of size at most three omitting the query leaves at least two possible answers there. If a coordinate value of the query is absent from the sample, its bit can vary. When both resulting addresses are occupied with the same label, giving all the sampled values the same bit in that coordinate frees an address for the query. At most one sample remains outside those two occupied addresses.

When each coordinate value of the query occurs somewhere, encode each input by the coordinates where it differs from the query. If two different labels share this address, the remaining sample agrees with the query on those coordinates. Splitting a coordinate on which the first two samples differ then permits either of their labels at the query. Empty samples are included.

**Theorem 1.2 (When every sample omitting the query is ambiguous).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.ambiguous_without_forcing_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.ambiguous_without_forcing_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every block has at most two values, its Boolean encoder can be injective and the missing answer is arbitrary. Otherwise, in the absence of the required pair of blocks, only one block can vary. A realizable sample then has at most two distinct labels. Its missing answer can take either label if both occur. With a constant sample label, an isolated query address can take any label. This applies also to infinite samples and to the singleton product with no blocks.

**Theorem 1.3 (The exact forcing budget).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.sharp_point_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.sharp_point_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any query and any output label. Some sample omitting the query forces that label within a budget exactly when the budget is at least four and a block has at least three values and a different block has at least two. No finiteness of the block family or the individual alphabets is needed.

Choose three values of the first block, including the query value. In the alternate context provided by the second block, assign matching labels to the query value and one other value, and a different label to the third. The two inequalities force the matching pair to share a Boolean summary. The fourth example gives the desired label for the other member of that pair in the query context. These points and labels are jointly realizable.

## References

- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.ambiguous_without_forcing_blocks`
- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.sharp_point_budget`
- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockUnseenPoint.three_samples_ambiguous`
- Dependency: [D5/S3/Observer/Separation/FixedBlockBoolean](FixedBlockBoolean.md)
