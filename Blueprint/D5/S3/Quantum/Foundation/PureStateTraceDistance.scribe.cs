using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class PureStateTraceDistanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Foundation/PureStateTraceDistance.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace distance to pure states",
        H("Trace distance to pure states"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pure-state-distance-scalar-upper-bound"),
                DeclarationHandle.Create(Module + "scalar_upper_bound_forces_distance"),
                H("A scalar spectral cap bounds the distance to each pure state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive trace-one projector P is a pure state. If the density rho is bounded above by c times the identity, the two-outcome measurement of P gives a trace distance of at least 1 − c."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nearest-pure-state-top-eigenvalue"),
                DeclarationHandle.Create(Module + "top_projection_minimizes_trace_distance"),
                H("A top eigenvector gives a nearest pure state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose a projector onto a top eigenvector of a positive trace-one density matrix. The spectral remainder is positive and orthogonal to the projector. The distance to that projector is one minus the largest eigenvalue, which also bounds the distance to every pure state from below."))),
                DescribeRole.Theorem))));
}
