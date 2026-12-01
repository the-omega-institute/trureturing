using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Forbidden;

internal sealed class NaimiDirectedOverlapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Forbidden/NaimiDirectedOverlap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/naimi2026swapping");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directed borders characterize exact positional replacement of distinct words in a finite label cycle.",
        H("Directed borders and cyclic replacement"),
        Blocks(
            Describe.Lean(DescribeId.Create("naimi-directed-overlap"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A criterion for positional cyclic replacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Section 8 of Naimi's paper asks about bijective replacement "
                        + "without extra occurrences in a cycle of at least three labels. "
                        + "The positional reading applies the two-pattern swap convention of "
                        + "Section 2.3 to that cycle. Section 8 leaves distinctness unspecified. "
                        + "https://arxiv.org/html/2610.31967v2#S8.p1 "
                        + "https://arxiv.org/html/2610.31967v2#S2.SS3.p4.1")),
                    Paragraph(Text("The registered Lean theorem takes a finite alphabet and "
                        + "at least three labels with injectively assigned pattern words of "
                        + "common positive length m. It asks for a bijection on all hosts of "
                        + "each finite length L, including zero. At each fitting zero-based "
                        + "start s, with s + m ≤ L, each input occurrence is equivalent to "
                        + "the output occurrence of its successor at the same start. This "
                        + "preserves both occurrences and absences. The windows are contiguous "
                        + "and have no wraparound.")),
                    Paragraph(Text("A directed border length from one pattern to another "
                        + "is a length at which a suffix of the first equals a prefix of "
                        + "the second. The table includes every ordered pair, the diagonal, "
                        + "length zero, and full length. The bijection exists exactly when "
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
                        + "includes both the empty host and every one-letter host.")),
                    Paragraph(Text("Issue #33746 records the full criterion and counting "
                        + "proof, including repeated pattern words. "
                        + "https://github.com/the-omega-institute/trureturing/issues/33746"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("naimi-cyclic-permutation"),
                DeclarationHandle.Create(Prefix + "cyclicPermutation"),
                H("The lengthwise permutation and its inverse"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("With a finite enumeration, decidable equality, and an "
                    + "alphabet order, the certified map uses the underlying equivalence for "
                    + "each length. Its certificate gives the occurrence biconditional and "
                    + "the cycle-length period."))),
                DescribeRole.Definition),
            Paragraph(Text("Section 8 first asks about adjacent compatibility, which requires "
                + "equal self-border sets and agreement of the two directed border sets on "
                + "each adjacent pair. Its alternative requires equal self-border sets and "
                + "one common directed border set along all forward edges. Both include "
                + "the closing edge. Each corresponding universal sufficiency assertion "
                + "fails, so their disjunction is false. The length-two cycle 01, 34, 12, 56 "
                + "from #37346 satisfies both hypotheses. Each self-border set is {0, 2} "
                + "and the directed sets on adjacent pairs are {0} in both directions. "
                + "On host 012, the exact record consists of 01 at start 0 and 12 at "
                + "start 1. Prescribing their successors 34 and 56 at the same starts "
                + "forces 4 and 5 at coordinate 1. "
                + "https://arxiv.org/html/2610.31967v2#S8.p1 "
                + "https://github.com/the-omega-institute/trureturing/issues/37346")),
            Paragraph(Text("The earlier #33746 witness uses the cycle 001, 002, 011, 021 "
                + "and host 0021. Its adjacent border sets are {0} in both directions "
                + "and its self-border sets are {0, 3}, so it also satisfies the forward-edge "
                + "condition. PR #33757 formalizes and freezes the adjacent-compatibility "
                + "refutation using that witness. "
                + "https://github.com/the-omega-institute/trureturing/issues/33746 "
                + "https://github.com/the-omega-institute/trureturing/pull/33757")))));
}
