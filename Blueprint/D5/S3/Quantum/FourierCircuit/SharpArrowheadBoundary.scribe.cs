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
                Blocks(Paragraph(Text("In the cyclic arrowhead chart, put u equal to a times (3 minus a). The literal row-energy identities force a unique inactive row. Square completion bounds four times u times the squared shear above by the square of (3 minus u). Orthogonality to this inactive row fixes the planar energy of every remaining row at two thirds. The squared shear can meet the sharp bound, strict rank-three Schur bound and polynomial Bell trace gate together exactly when u is at most nine minus three times the square root of six. The converse refers only to these scalar constraints, not to the existence of a physical Bell complement. The raw matrix-to-row-energy derivation is separate, as is unrestricted MUB extraction."))), DescribeRole.Theorem))));
}
