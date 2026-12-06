using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.EqualWeightDesign;

internal sealed class EqualWeightDesignExistenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/EqualWeightDesign/Existence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eventual equal-weight zero sums in bounded path-connected sets.",
        H("Equal Weight Design Existence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("equalweightdesignexistence-eventual-zero-sum-of-span-eq-top"),
                DeclarationHandle.Create(Prefix + "eventual_zero_sum_of_span_eq_top"),
                H("eventual_zero_sum_of_span_eq_top"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A bounded path-connected set with a zero-sum spanning list admits equal-weight zero sums at all sufficiently large counts."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("equalweightdesignexistence-eventual-zero-sum"),
                DeclarationHandle.Create(Prefix + "eventual_zero_sum"),
                H("eventual_zero_sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same existence conclusion holds in the span of the set inside the ambient finite-dimensional space."))),
                DescribeRole.Theorem))));
}
