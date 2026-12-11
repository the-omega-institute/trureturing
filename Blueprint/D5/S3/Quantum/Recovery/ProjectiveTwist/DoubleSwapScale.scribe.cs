using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class DoubleSwapScaleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Double-swap reflection: exact signal and nonzero scale polynomial",
        H("Double-swap reflection: exact signal and nonzero scale polynomial"), Blocks(
            Describe.Lean(DescribeId.Create("double-swap-signal"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.reflectedSignal_recovery"),
                H("The four reflected phase deficits recover the coherent signal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The denominator factors as twice the signal times the square of the difference of the real parts of the two conjugate phase pairs. Thus actual distinct pairs give a positive denominator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-swap-scale"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo"),
                H("The literal four-lane deficit equation has at most two scales"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The source overlaps obey the exact reflected chord identity. Vanishing of all three scalar coefficients first forces the product of the two within-pair overlaps above one third, then a positive square identity gives a contradiction. The native at-most-two theorem starts from the stated scalar hypotheses; the spinor transport and free-ratio classification are separate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-swap-line"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.detDirection_neg"),
                H("An intensity-line direction has strictly negative determinant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nonzero direction orthogonal to a real positive definite intensity has negative determinant. Consequently a real affine line of fixed intensities meets determinant one in at most two points."))), DescribeRole.Theorem))));
}
