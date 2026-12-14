using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class ScaledLegendreDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact scaled tail Gram and the spatial kernel built from the same Legendre columns.",
        H("Finite Gram of the scaled Legendre tail"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("scaled-legendre-tail-gram"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_readout"),
                H("Scaled tail Gram and positive windows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In Books #10399, equations (3) and (4), the cut ratio a gives the length "
                    + "k²(1 − a). Reflection contributes the diagonal Legendre signs, and the "
                    + "Jacobian gives the factor 1/k in each scaled column. The scaled Gram "
                    + "vanishes at coincident cuts. On a positive window it is positive definite. "
                    + "On a proper window its quadratic form is strictly below the full coefficient "
                    + "energy. The proof uses the frozen Legendre Parseval identity and polynomial "
                    + "uniqueness on both positive intervals."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scaled-legendre-spatial-compression"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.spatial_compression_factorization"),
                H("Spatial compression by the scaled kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On the open window, integrating the finite column kernel gives the sum of "
                    + "rank-one operators from those columns. Their spatial inner products recover "
                    + "the entries of the real scaled Gram. At zero length the spatial operator is zero."))),
                DescribeRole.Theorem))));
}
