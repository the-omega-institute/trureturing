using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Forbidden;

internal sealed class NaimiDirectedOverlapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Forbidden/NaimiDirectedOverlap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/naimi2026swapping");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directed borders characterize bijective cyclic replacement at the same positions.",
        H("Directed borders and cyclic replacement"),
        Blocks(
            Describe.Lean(DescribeId.Create("naimi-directed-overlap"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A criterion for positional cyclic replacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take a finite alphabet and a cycle of at least three "
                        + "distinct patterns of common positive length. An occurrence compares "
                        + "the whole pattern with the window at a fitting zero-based start. "
                        + "The domain contains all finite linear hosts, including the empty word. "
                        + "The replacement is a bijection on each host length. For every "
                        + "start and label, the input has that occurrence exactly when "
                        + "the output has the successor occurrence at the same start.")),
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
                        + "length and can change letters outside the prescribed windows."))),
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
                DescribeRole.Definition))));
}
