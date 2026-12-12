using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveFifthPrefixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounds on the fifth spectral prefix of a real product-flat positive semidefinite Gram.",
        H("The fifth spectral prefix of a real flat Gram"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-flat-fifth-prefix"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthPrefix.raw_flat_five_by_five_prefix_five"),
                H("The fifth spectral prefix is strictly below 19243/1000"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real positive semidefinite Gram with identity readout on real products, " +
                    "the five largest raw eigenvalues sum to less than 19243/1000. " +
                    "The aligned singular-slice bound combines with the squared-trace estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("real-flat-fifth-prefix-leading-tie"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthPrefix.raw_flat_five_by_five_prefix_five_of_leading_tie"),
                H("A tie of the two leading eigenvalues sharpens the bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the same Gram hypotheses, equality of the two leading eigenvalues " +
                    "bounds the raw fifth prefix by 95681/5019."))),
                DescribeRole.Theorem))));
}
