using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class OrientedAnchorFeasibilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact oriented three-anchor feasibility",
        H("Exact oriented three-anchor feasibility"), Blocks(
            Describe.Lean(DescribeId.Create("rt-oriented-triangle-candidate-unique"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_candidate_unique"),
                H("The oriented anchor triangle fixes the only possible metric"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The intensity of the sum fixes the real off-diagonal coordinate. The imaginary oriented product is the determinant times the imaginary coordinate, allowing exact reconstruction on the positive determinant chart."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-oriented-triangle-positive"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_positive"),
                H("The metric is positive on every nonzero complex spinor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complete two real squares. The remaining coefficient is the determinant divided by the first positive diagonal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-oriented-triangle-feasible-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.anchor_feasibility_iff"),
                H("Three exact residual checks certify the complete signed signature"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Once the first squared edge gives a positive determinant and the rank-two real-cycle relation holds, only the determinant and the other two squared edges need checking at the explicit candidate. The real oriented product then follows. No fourth-ray gauge or stationarity is claimed."))), DescribeRole.Theorem))));
}
