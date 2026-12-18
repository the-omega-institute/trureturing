using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes.ProductMarks;

internal sealed class LayerTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent rank transport for literal independent mark odds",
        H("Adjacent rank transport for literal independent mark odds"), Blocks(
            Describe.Lean(DescribeId.Create("actual-adjacent-coupling"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport.actual_adjacent_coupling"),
                H("Actual adjacent product-rank coupling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two stated marginals are the literal normalized rank slices of independent configurations. The three-branch law is nonnegative and supported on adding a single coordinate, including boundary ranks. The classical stochastic-covering principle is used to supply the weighted Walsh consumer in the paired module."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coefficient-is-slice-mass"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport.coefficient_is_slice_mass"),
                H("Rank coefficients are actual slice weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The recurrence for each coefficient is the exact finite sum of the product weights over that rank, not a definition of an assumed conditional law."))), DescribeRole.Theorem))));
}
