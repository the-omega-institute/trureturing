using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;

internal sealed class FerreriMartinezLuckyPatternCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/ferrerimartinez2026parkingpatterns");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact recurrence for Ferreri and Martinez's arbitrary lucky-set pattern count.",
        H("Pattern avoidance with an arbitrary lucky set"),
        Blocks(
            Describe.Lean(DescribeId.Create("avoiding-outcomes"),
                DeclarationHandle.Create(Prefix + "AvoidingOutcomes"),
                H("Parking outcomes with prescribed luck and avoidance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The first car in the outcome belongs to I, every descent bottom belongs to I, "
                    + "and no increasing choice of positions has relative order π. Definition 3.1 gives these "
                    + "conditions for nonempty sizes. Lean uses zero-based labels and allows empty sizes."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("residual-word-count"),
                DeclarationHandle.Create(Prefix + "outcomeCount"),
                H("The recurrence on seen labels and forbidden suffixes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use k = |I| labels. Initially no label has been seen. The initial forbidden "
                        + "words are the length-m words z for which the keys (z at π(j), π(j)) increase with j, "
                        + "where m is the pattern length. At the current value a, sum over unseen labels if a "
                        + "belongs to I and seen labels otherwise.")),
                    Paragraph(Text("For each choice, insert the label in the seen set and delete the first letter "
                        + "of each forbidden suffix whose first letter agrees with the chosen label. Keep all "
                        + "other suffixes. Without values left, return 1 if the empty suffix is absent and 0 otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("arbitrary-lucky-set-pattern-count"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The recurrence gives the exact cardinality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every n, m, I contained in [n], and pattern π in S_m, the cardinality "
                        + "of the prescribed outcome class equals the recurrence count. For positive n and m "
                        + "and an admissible lucky set, this is the count asked for in Section 5.")),
                    Paragraph(Text("Cut the outcome immediately before every member of I. Each block is increasing. "
                        + "Read the block labels in increasing value order. Their first occurrences are exactly I, "
                        + "and sorting values by block label and then by value recovers the permutation. The cut "
                        + "decomposition was used in earlier unrestricted counting by Ferreri, Harris, Martinez, and Swartz.")),
                    Paragraph(Text("For the selected values in any classical occurrence, their order in the "
                        + "outcome is their lexicographic order by block label and value. This gives exactly the "
                        + "forbidden key test in both directions. The recurrence then partitions valid "
                        + "continuations disjointly by their next letter. The result gives an exact recurrence "
                        + "with arbitrary pattern length. Closed forms and accelerated counts have separate proof obligations."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ferreri-martinez-2026-arbitrary-lucky-set-pattern-count"), ResolutionKind.Proved))), []));
}
