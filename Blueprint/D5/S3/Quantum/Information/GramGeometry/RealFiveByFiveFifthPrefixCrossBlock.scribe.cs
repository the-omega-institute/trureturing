using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveFifthPrefixCrossBlockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bound on the fifth spectral prefix from the cross block of a real product-flat Gram.",
        H("The fifth spectral prefix from a 2+3 split"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-flat-fifth-prefix-cross-block"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthPrefixCrossBlock.flat_psd_prefix_five_le_nineteen_of_coupling"),
                H("A squared singular-value budget gives the fifth-prefix bound 19"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let a real positive semidefinite Gram have exact product flatness in 2+3 split coordinates. " +
                    "If the five largest squared singular values of its cross block sum to at most 36/5, " +
                    "the five largest raw eigenvalues sum to at most 19. " +
                    "The diagonal blocks have Rayleigh bounds 2 and 3. The cross-block spectrum then controls " +
                    "the correction above 3 in each of the five eigenvalue estimates."))),
                DescribeRole.Theorem))));
}
