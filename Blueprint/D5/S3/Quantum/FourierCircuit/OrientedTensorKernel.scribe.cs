using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class OrientedTensorKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The oriented tensor kernel constructs a projective spinor map",
        H("The oriented tensor kernel constructs a projective spinor map"), Blocks(
            Describe.Lean(DescribeId.Create("rt-tensor-signed-minors"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_anchor_minors"),
                H("Three tensor rows annihilate their signed minor covector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The covector has four tensor coordinates, not one coordinate for each data record. A third pair of rays distinct from both anchors makes the covector nonzero in the two anchor bases. This is a constructive consumer of the four-ray residual, not another residual formula."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-anchored-tensor-invertibility"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.tensor_annihilator_invertible"),
                H("A rank-one covector cannot cover three distinct paired rays"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every nonzero singular bilinear form factors into two nonzero linear forms. Each kills at most one anchor on its side. Therefore an annihilator of all three paired distinct anchors is invertible."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-projective-tensor-consumer"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.exact_projective_consumer"),
                H("The same covector gives the exact projective spinor transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rotate the transposed covector by the alternating matrix. The vanishing pairing is exactly the zero wedge with that transported source. The endpoint uses the literal two-component vectors without an intensity parametrization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-positive-determinant-one-metric"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_det_one"),
                H("The reconstructed Hermitian Gram normalizes to determinant one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The real determinant of the actual two-column Gram equals the squared modulus of the complex determinant. Dividing by the determinant modulus makes that Gram determinant one; the accompanying positivity endpoint checks the quadratic readout on every nonzero source."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-raw-wedge-unit-phase"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios"),
                H("Three anchor edges and one edge per further ray suffice for unit phases"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After one anchor fixes the overall projective scale, the three nonparallel anchor edges fix both remaining moduli and the determinant scale. Each further ray needs just one nonparallel edge to an anchor. The equations are cross-multiplied and do not mistake a projective match for a raw-intensity match. Stationarity and general recovery are not inferred."))), DescribeRole.Theorem))));
}
