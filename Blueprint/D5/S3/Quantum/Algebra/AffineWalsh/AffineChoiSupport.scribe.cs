using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AffineChoiSupportDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AffineChoiSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The affine matrix image constrains the range of a channel's Choi matrix.",
        H("Choi characterization of affine channels"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-kraus-iff-choi"),
                DeclarationHandle.Create(Gid + ".affine_kraus_iff_choi"),
                H("Equivalence of affine Kraus support and affine Choi support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A complex linear map on cell matrices admits a normalized Kraus family "
                        + "in the image of the complex affine coefficient map exactly when its "
                        + "Choi matrix is positive semidefinite, its output partial trace is the "
                        + "identity, and its range lies in the vectorized affine image.")),
                    Paragraph(Text(
                        "The Choi matrix is the Gram product of the matrix whose columns "
                        + "are the vectorized Kraus operators. This product has the same range "
                        + "as the column matrix. In the output-first convention, tracing over "
                        + "the output gives the transpose of the sum of the Kraus adjoint "
                        + "products, which is the identity exactly when that sum is the identity.")),
                    Paragraph(Text(
                        "A positive Choi matrix provides a Kraus family indexed by cell pairs. "
                        + "Each column belongs to the common range, so every operator lies in "
                        + "the affine matrix image. The marginal condition supplies normalization."))),
                DescribeRole.Theorem))));
}
