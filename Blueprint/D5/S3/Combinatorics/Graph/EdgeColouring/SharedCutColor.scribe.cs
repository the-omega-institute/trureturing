using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring;

internal sealed class SharedCutColorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All the selected product matchings together form one matching on the finite rows.",
        H("The shared cut color"),
        Blocks(
            Describe.Lean(DescribeId.Create("shared-cuts"), DeclarationHandle.Create(Owner + "sharedCuts"),
                H("The shared matching"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the union of the native cut matchings over the Walecki row cycles."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shared-cuts-coverage"), DeclarationHandle.Create(Owner + "sharedCuts_coverage"),
                H("Exact shared color incidence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vertex off the unmatched row has exactly one incident cut edge. A vertex on the " +
                    "unmatched row has none."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shared-cuts-disjoint-base"), DeclarationHandle.Create(Owner + "sharedCuts_disjoint_base"),
                H("Shared cuts avoid the base"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every edge of the shared matching lies outside the base factor."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shared-cuts-residual"), DeclarationHandle.Create(Owner + "sharedCuts_residual_iff"),
                H("Shared cuts in a residual factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A residual edge is in the shared matching exactly when it belongs to the cut matching of " +
                    "its own row cycle."))),
                DescribeRole.Theorem))));
}
