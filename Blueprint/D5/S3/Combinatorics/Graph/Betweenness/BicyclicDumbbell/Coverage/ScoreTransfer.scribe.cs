using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage;

internal sealed class ScoreTransferDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Endpoint and budget certificates reduce the surviving four- and six-core graphs to explicit lists of representatives.",
        H("Certified coverage of four- and six-core subdivisions"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Coverage/EndpointCertificate.checkRoute_sound"),
                H("Endpoint classification"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("A checked endpoint route either exhibits a cut or identifies a canonical endpoint family by core relabeling, slot order and slot reversal. The transport preserves the relevant endpoint and length conditions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Coverage/PackedBlocks.covered_of_checkPackedMoves"),
                H("Packed move soundness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The budget enumerator covers the admissible extra lengths. A successful packed move check identifies an isomorphic decoded graph in the representative tree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create(Dir + "Coverage/ScoreTransfer.strict_residual4_of_scores"),
                H("Four-core residual score transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For a connected code in the residual four-core cover, strict inequalities for all connected representatives decoded from the 1815 packed keys imply the strict inequality for the code. The coverage and key-list equality are proved locally using the checked endpoint routes and packed moves."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-4"),
                DeclarationHandle.Create(Dir + "Coverage/ScoreTransfer.strict_residual6_of_scores"),
                H("Six-core residual score transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For a connected code in the residual six-core cover, strict inequalities for all connected representatives decoded from the 125 packed keys imply the strict inequality for the code. The coverage and key-list equality are proved locally using the checked endpoint routes and packed moves."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-5"),
                DeclarationHandle.Create(Dir + "Coverage/ScoreTransfer.strict_of_covered"),
                H("Strict score transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("If every connected graph decoded from the keys satisfies the strict count inequality, the same inequality holds for each connected graph covered by the keys. Isomorphism preserves vertex number and the two pair counts."))),
                DescribeRole.Theorem))));
}
