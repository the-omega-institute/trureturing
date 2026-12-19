using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class QubitPivotDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One oriented triangle transports physical qubit phase data",
        H("One oriented triangle transports physical qubit phase data"), Blocks(
            Describe.Lean(DescribeId.Create("rt-qubit-pivot-full-triangle-readout"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout"),
                H("One maximal pivot and all pair probabilities give every ordered triangle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The input consists of two actual families of normalized complex two-component spinors, not raw target quotient entries. Equal squared overlaps give equal real Bloch Gram matrices. A mixed three-by-three minor factors as sixteen times the product of the two imaginary Bargmann cycles. Therefore matching one oriented triangle with maximal principal minor supplies all the other imaginary parts; when the maximal minor vanishes the two families have real triangles. In both cases the pair table fixes the real parts. This includes orthogonal pairs and does not assume stationarity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-qubit-pivot-maximal-fixed-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.pivot_noAmplification"),
                H("A maximal principal minor does not amplify the oriented readout"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The absolute mixed minor is bounded above by the chosen principal minor. Thus exact transport at fixed pair data has multiplier of magnitude at most one for a nonzero pivot. This is not a bound under perturbations of the pair data."))), DescribeRole.Theorem))));
}
