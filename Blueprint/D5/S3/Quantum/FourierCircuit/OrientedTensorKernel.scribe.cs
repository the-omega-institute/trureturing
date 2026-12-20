using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class OrientedTensorKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Constructive projective transport from literal paired tensor anchors.",
        H("Constructive projective transport from literal paired tensor anchors"),
        Blocks(
            Describe.Lean(DescribeId.Create("cofactor-invertible"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_cofactor_invertible"),
                H("The actual three-anchor signed cofactor has nonzero determinant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three pairs with all pairwise source wedges and all pairwise companion wedges nonzero, their literal tensor-row signed cofactors form a nonzero bilinear annihilator with nonzero two-by-two determinant. The mixed anchor row contracts the cofactors to a nonzero product of four actual wedges."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rank-three-cofactor-transport"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.rank_three_cofactor_transport"),
                H("Rank at most three supplies the actual invertible projective map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal tensor rows of the three paired anchors are independent by mixed wedge contractions. If the span of the entire row family has dimension at most three, those anchor rows span it. For every nonzero source vector the corresponding companion is a scalar multiple of its image under the invertible transport derived from the anchor cofactors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raw-phase-wedge-ratios"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios"),
                H("Raw wedge ratios force unit moduli across the family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a supplied common transport with scalar multiplier of unit modulus at one anchor, the common nonzero squared-wedge factor on all three nonparallel anchor edges and one tested edge oriented from each other index to an anchor with nonzero source wedge, including indices that repeat an anchor ray, prove the transport invertible and every scalar’s squared modulus equal to one. The common factor equals the squared modulus of the transport determinant."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-metric-readout"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_readout"),
                H("Exact quadratic readout of the normalized metric"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized metric evaluated on a source vector is the sum of the squared moduli of the two transported coordinates divided by the determinant magnitude. The equality uses Lean's total division; the subsequent determinant and positivity theorem assumes an invertible transport."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-metric-actual"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_actual"),
                H("The actual normalized transport Gram is positive with determinant one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit Hermitian coefficients describe the Gram of the invertible transport divided by its determinant magnitude. Its determinant is one and the quadratic readout is strictly positive on every nonzero source vector."))), DescribeRole.Theorem))));
}
