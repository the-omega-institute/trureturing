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
                Blocks(Paragraph(Text("A bounded path-connected set in a finite-dimensional real inner product space that contains a finite zero-sum list spanning the whole space admits a zero-sum tuple of points of the set at every sufficiently large count. Repetitions are allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("equalweightdesignexistence-eventual-zero-sum"),
                DeclarationHandle.Create(Prefix + "eventual_zero_sum"),
                H("eventual_zero_sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the finite zero-sum list in the bounded path-connected set spans the real linear span of the set, then at every sufficiently large count there is a zero-sum tuple whose entries belong to the original set."))),
                DescribeRole.Theorem))));
}
