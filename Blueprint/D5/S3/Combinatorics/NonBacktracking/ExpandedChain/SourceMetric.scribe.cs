using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class SourceMetricDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equations (2.3) and (2.4) define the directed-edge nonbacktracking chain and its mean first hitting time. Subdivision geometry identifies its actual darts with expanded states.",
        H("The source metric on a graph subdivision"),
        Blocks(
            Describe.Lean(DescribeId.Create("dart-kemeny"),
                DeclarationHandle.Create(Prefix + "dartKemeny"), H("Directed-edge Kemeny constant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Use the existing TailHittingTime transition and the uniform double average of first-hit means with zero self-hitting time."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("first-hit-relabel"),
                DeclarationHandle.Create(Prefix + "first_hit_relabel"), H("First-hit invariance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An equivalence of state spaces intertwining kernels preserves first-hit means by induction on censored horizons."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-kemeny-relabel"),
                DeclarationHandle.Create(Prefix + "uniform_kemeny_relabel"), H("Kemeny invariance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The same equivalence preserves the uniform double average."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dart-kemeny-of-subdivision"),
                DeclarationHandle.Create(Prefix + "dart_kemeny_of_subdivision"), H("Metric and edge count of a subdivision"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exact internal and terminal successor laws identify the two Markov kernels and yield the edge count and length quadratic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unique-next-at-degree-two"),
                DeclarationHandle.Create(Prefix + "unique_next_at_degree_two"), H("Unique nonreversing continuation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At a degree-two head, the two outgoing darts include the reverse, leaving exactly one possible nonreversing next dart."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dart-kemeny-of-strands"),
                DeclarationHandle.Create(Prefix + "dart_kemeny_of_strands"), H("Metric from strand geometry"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Entry, exit, internal steps, disjoint branch and internal positions, and reversal give the successor laws required for the subdivision identity."))), DescribeRole.Theorem))));
}
