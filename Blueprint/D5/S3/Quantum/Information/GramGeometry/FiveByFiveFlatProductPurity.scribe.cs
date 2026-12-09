using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class FiveByFiveFlatProductPurityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The maximum purity for a real density matrix with flat five-by-five product readings is 89/625.",
        H("Sharp purity for real five-by-five flat product readings"),
        Blocks(Describe.Lean(
            DescribeId.Create("sharp-flat-product-purity"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.sharp_normalized_flat_five_by_five_purity"),
            H("The maximum purity is attained"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let B be a real positive semidefinite matrix of trace one on the tensor " +
                    "product of two five-dimensional real spaces. Assume the expectation on " +
                    "every product vector is the product of the squared norms divided by 25. " +
                    "The largest possible trace of B squared is 89/625.")),
                Paragraph(Text(
                    "A positive semidefinite square root reduces the upper bound to a " +
                    "norm composition with raw covariance trace 25. The leading eigenvalue " +
                    "bounds and the two tail prefix inequalities bound the sum of squared " +
                    "eigenvalues by 89. Restricting octonion multiplication to the first five " +
                    "basis vectors in each input realizes equality. Its nonzero raw spectrum " +
                    "is 5, 4, 4, 4, 2, 2, 2, 2."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("raw-spectrum-at-maximal-purity"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.raw_spectrum_of_maximal_flat_purity"),
                H("Equality fixes the ordered spectrum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A real positive semidefinite matrix in the same flat-product fiber with " +
                        "purity 89/625 has raw eigenvalues 5, 4, 4, 4, 2, 2, 2, 2 followed by " +
                        "seventeen zeros. The raw matrix is 25 times the state. The statement " +
                        "selects each entry in the nonincreasing order.")),
                    Paragraph(Text(
                        "Equality in the squared-sum comparison forces equality in the " +
                        "spectral majorization bound. The leading and fifth-eigenvalue " +
                        "constraints then identify the entire maximizing sequence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("maximal-purity-from-raw-spectrum"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity.maximal_flat_purity_of_raw_spectrum"),
                H("The stated raw spectrum fixes the squared trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a real positive semidefinite matrix, the same ordered spectrum " +
                        "for its 25-fold scaling gives purity 89/625. The eight specified " +
                        "eigenvalues have squared sum 89."))),
                DescribeRole.Theorem))));
}
