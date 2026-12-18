using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class SharpArrowheadBoundaryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp scalar boundary for the cyclic arrowhead Bell trace gate",
        H("A sharp scalar boundary for the cyclic arrowhead Bell trace gate"), Blocks(
            Describe.Lean(DescribeId.Create("exact-scalar-window"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SharpArrowheadBoundary.exact_scalar_window"),
                H("Exact feasibility of the three scalar constraints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the cyclic arrowhead chart, put u equal to a times (3 minus a). The row normalizations, total planar energy of two, and the active and total row-energy identities force a unique inactive row. Square completion bounds four times u times the squared shear above by the square of (3 minus u). With those row hypotheses and orthogonality to the inactive row, each active row has planar energy two thirds. For zero < u ≤ 9/4, the squared shear can meet the sharp bound, strict rank-three Schur bound and polynomial Bell trace gate together exactly when u is at most nine minus three times the square root of six. The converse constructs a squared shear satisfying these scalar constraints."))), DescribeRole.Theorem))));
}
