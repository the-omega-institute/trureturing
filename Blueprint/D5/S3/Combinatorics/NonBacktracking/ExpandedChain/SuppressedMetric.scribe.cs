using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class SuppressedMetricDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual core transition allows every outgoing strand at the head except the reverse, with the original branch degree determining the probability.",
        H("The suppressed graph metric"),
        Blocks(
            Describe.Lean(DescribeId.Create("core-transition-stochastic"),
                DeclarationHandle.Create(Prefix + "coreTransition_stochastic"), H("Core balance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Both the rows and columns sum to one by counting incident strands and excluding the reverse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-transition-irreducible"),
                DeclarationHandle.Create(Prefix + "coreTransition_irreducible"), H("Core irreducibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The actual connected graph gives weak support connectivity, and balance converts it into positive directed reachability."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-start-at"),
                DeclarationHandle.Create(Prefix + "exists_start_at"), H("A strand at every branch"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every branch has an outgoing oriented strand."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-connected"),
                DeclarationHandle.Create(Prefix + "core_connected"), H("Connected branch support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The core strands connect all branch vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-crosses-cut"),
                DeclarationHandle.Create(Prefix + "core_crosses_cut"), H("Crossing a branch cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If two branches have different colors, an actual unoriented core edge has differently colored endpoints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dart-kemeny-suppressed"),
                DeclarationHandle.Create(Prefix + "dart_kemeny_suppressed"), H("Exact suppression identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a finite connected simple graph of minimum degree at least two with a branch, K + 1/2 equals the actual core edge-length quadratic divided by twice the original edge count."))), DescribeRole.Theorem))));
}
