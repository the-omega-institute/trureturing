using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class ComplexProductCapEndpointDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The reciprocal product cap determines a finite complex Hermitian matrix of trace one.",
        H("Saturation of the complex product cap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("complex-product-cap-unique-state"),
                DeclarationHandle.Create(Owner + "eq_maximallyMixed_of_product_cap"),
                H("Uniqueness at the reciprocal cap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A be Hermitian with trace one on a finite complex product space. " +
                        "Suppose that the real expectation of A on every unit product vector " +
                        "is at most the reciprocal of the joint dimension. " +
                        "Then A is the identity divided by the joint dimension.")),
                    Paragraph(Text(
                        "Extend the two factors of a chosen unit product vector to orthonormal bases. " +
                        "The product basis readings sum to the trace, so each reading reaches the cap. " +
                        "Spectral decompositions extend these readings to trace pairings with every " +
                        "product of Hermitian matrices. Complex local tomography determines A."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complex-product-cap-attained"),
                DeclarationHandle.Create(Owner + "maximallyMixed_feasible"),
                H("Attainment in nonempty dimensions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive local dimensions the scaled identity is Hermitian, has trace one, " +
                    "and satisfies the reciprocal product cap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complex-product-cap-rank-five-readout"),
                DeclarationHandle.Create(Owner + "rank_five_readout_of_product_cap"),
                H("Rank-five readout"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let A be Hermitian with trace one on a complex five-by-five product space. " +
                    "If its real expectation on every unit product vector is at most 1/25, " +
                    "then the trace of AP is 1/5 for each rank-five idempotent P. " +
                    "Here A is the identity divided by 25 and the trace of P equals its rank."))),
                DescribeRole.Theorem))));
}
