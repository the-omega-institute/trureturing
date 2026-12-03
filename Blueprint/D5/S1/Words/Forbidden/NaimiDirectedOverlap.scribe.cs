using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Forbidden;

internal sealed class NaimiDirectedOverlapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Forbidden/NaimiDirectedOverlap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/naimi2026swapping");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directed borders characterize exact positional replacement of patterns in finite linear hosts.",
        H("Directed borders and cyclic replacement"),
        Blocks(
            Describe.Lean(DescribeId.Create("naimi-directed-overlap"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A criterion for positional cyclic replacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Section 8 of Ramin Naimi's Swapping Compatible Words "
                        + "asks about bijective replacement "
                        + "without extra occurrences in a cycle of at least three labels. "
                        + "The positional reading applies the two-pattern swap convention of "
                        + "Section 2.3 to that cycle. Section 8 leaves distinctness unspecified. "
                        + "https://arxiv.org/html/2610.31967v2#S8.p1 "
                        + "https://arxiv.org/html/2610.31967v2#S2.SS3.p4.1")),
                    Paragraph(Text("The Lean theorem takes a finite alphabet and c labels "
                        + "carrying words of common length m. Both c and m may be zero, and "
                        + "labels can carry repeated words. It asks for a bijection on all hosts of "
                        + "each finite length L, including zero. At each fitting zero-based "
                        + "start s, with s + m ≤ L, each input occurrence is equivalent to "
                        + "the output occurrence of its successor at the same start. This "
                        + "preserves both occurrences and absences. The windows are contiguous "
                        + "and have no wraparound.")),
                    Paragraph(Text("For the finite linear question in Section 8, take c ≥ 3. "
                        + "The equal self-border sets in either proposal force a common length. "
                        + "For m > 0, the fitting windows are precisely the nonempty "
                        + "contiguous intervals of length m in Section 2.1. The theorem also "
                        + "covers the original distinct-pattern specialization. "
                        + "https://arxiv.org/html/2610.31967v2#S2.SS1")),
                    Paragraph(Text("For c = 0 the label conditions are vacuous and the "
                        + "identity works at every host length. For m = 0 Lean marks every "
                        + "cut as an occurrence for each label by empty quantification, including "
                        + "the single cut of the empty host. Section 2.1 uses nonempty occurrence "
                        + "intervals, so under the paper's convention the all-empty family has "
                        + "no occurrences. The identity works under either convention and the "
                        + "border table is constant across labels. Circular and infinite hosts "
                        + "are outside the criterion.")),
                    Paragraph(Text("A directed border length from one pattern to another "
                        + "is a length at which a suffix of the first equals a prefix of "
                        + "the second. The table includes every ordered pair, the diagonal, "
                        + "length zero, and full length. The full-length entry detects "
                        + "equal words at a coincident start. The bijection exists exactly when "
                        + "advancing both labels leaves every directed border set unchanged.")),
                    Paragraph(Text("To see necessity, glue two patterns along any common "
                        + "suffix and prefix. The forward map carries the two occurrences "
                        + "to the same starts for the successor patterns. Gluing the "
                        + "successor patterns and applying the inverse proves the reverse "
                        + "inclusion of border sets.")),
                    Paragraph(Text("For sufficiency, check each overlap in a partial record. "
                        + "If its letters agree, the coordinates outside the union of its "
                        + "windows can be filled freely. Otherwise the count is zero. "
                        + "The border table preserves these counts under relabeling. "
                        + "Finite inclusion–exclusion enforces absence at all other "
                        + "fitting label–start pairs, giving equal exact fiber sizes.")),
                    Paragraph(Text("Order the alphabet and pair the two exact fibers by "
                        + "lexicographic rank. The inverse keeps that rank and rotates "
                        + "labels backward. The rank and record return after one circuit "
                        + "of the labels. This construction enumerates words of the given "
                        + "length and can change letters outside the prescribed windows. "
                        + "When L < m there are no fitting starts, so there is just one "
                        + "exact fiber and same-rank pairing fixes each host. For m = 2 this "
                        + "includes both the empty host and every one-letter host."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("naimi-cyclic-permutation"),
                DeclarationHandle.Create(Prefix + "cyclicPermutation"),
                H("The lengthwise permutation and its inverse"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("With a finite enumeration, decidable equality, and an "
                    + "alphabet order, the certified map uses the underlying equivalence for "
                    + "each length. Its certificate gives the occurrence biconditional and "
                    + "shows that iterating the map c times gives the identity."))),
                DescribeRole.Definition),
            Paragraph(Text("Section 8 first asks about adjacent compatibility, which requires "
                + "equal self-border sets and agreement of the two directed border sets on "
                + "each adjacent pair. Its alternative requires equal self-border sets and "
                + "one common directed border set along all forward edges. Both include "
                + "the closing edge. Each corresponding universal sufficiency assertion "
                + "fails, so their disjunction is false. The cycle of length-two words "
                + "01, 34, 12, 56 satisfies both hypotheses. Each self-border set is {0, 2} "
                + "and the directed sets on adjacent pairs are {0} in both directions. "
                + "On host 012, the exact record consists of 01 at start 0 and 12 at "
                + "start 1. Prescribing their successors 34 and 56 at the same starts "
                + "forces 4 and 5 at coordinate 1. "
                + "https://arxiv.org/html/2610.31967v2#S8.p1")),
            Paragraph(Text("The cycle 001, 002, 011, 021 also satisfies both hypotheses. "
                + "Each self-border set is {0, 3}, and each directed border set along "
                + "an adjacent edge is {0} in both directions. On host 0021, the occurrences "
                + "of 002 at start 0 and 021 at start 1 share the length-two border 02. "
                + "Their successors 011 and 001 disagree at output coordinate 1, "
                + "where the first forces 1 and the second forces 0. "
                + "This is the obstruction in NaimiCyclicWordReplacement.result.")))));
}
