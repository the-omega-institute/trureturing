using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class FullLabelBlockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The block with all selected eigenlines and one residual slot.",
        H("The full-label continued Cauchy compound block"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-compound-full-label-block"),
            DeclarationHandle.Create("D5/S3/Analytic/Fourier/CauchyCompound/FullLabelBlock.continuedCauchyCompoundOp_fullLabelBlock"),
            H("The full-label block is conjugate to a scalar multiple of the residual"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Given matching biorthogonal right eigenvectors and left eigenfunctionals of the "
                + "scalar operator, the residual is the range of the complementary projection, equivalently "
                + "the joint kernel of the left eigenfunctionals. At degree one more than the number of "
                + "selected lines, the chamber block with all selected labels and one residual slot is "
                + "continuously linearly isomorphic to this residual. The chamber compound becomes the "
                + "restriction of the scalar operator multiplied by the product of the selected eigenvalues. "
                + "The statement holds on the closed parameter interval.")),
                Paragraph(Text(
                    "Insert a residual vector in one reference assignment and sum its signed permutations. "
                    + "The reference projection recovers the inserted product, whose norm is the residual "
                    + "norm times the product of the fixed eigenvector norms. Density extends the reference "
                    + "range description from pure products to the cube. Each assignment in the full-label "
                    + "block comes from one permutation, so antisymmetry reconstructs the block from its "
                    + "reference component. Coordinate action gives the eigenvalue product, and the "
                    + "normalized signed chamber isometry transports the conjugacy."))),
            DescribeRole.Theorem))));
}
