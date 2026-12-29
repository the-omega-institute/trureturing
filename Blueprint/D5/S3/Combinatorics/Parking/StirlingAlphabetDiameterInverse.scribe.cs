using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingAlphabetDiameterInverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingAlphabetDiameterInverse", H("Exact growing-alphabet Stirling fibre inverse"), Blocks(
            Paragraph(Text("Prefix saturation forces the complete suffix. The fixed prefix multiset and bridge order determine the first six preferences, then the remaining bridge chain is fixed. The fibre consists exactly of the two displayed actual Stirling permutations at every order at least five.")),
            Describe.Lean(DescribeId.Create("diameter-bridge-projection"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_bridge_projection"),
                H("Exact ascending prefix bridge chain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Deleting the two closed pairs from every fibre prefix gives the prescribed increasing chain."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diameter-fibre-exact"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_fibre_exact"),
                H("Complete two-word fibre at every order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual Stirling predicate and exact displacement formula characterize precisely word A and word B without bounded-order testing."))), DescribeRole.Theorem)
        )));
}
