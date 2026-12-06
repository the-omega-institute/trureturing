using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class CenteredEinsteinCauchyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered Hamiltonian cancellation and gauge propagation from four initial slices.",
        H("Centered Einstein Cauchy identities in three spatial dimensions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("centered-einstein-cauchy"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/CenteredEinsteinCauchy.centered_einstein_cauchy"),
                H("The Hamiltonian symbol and propagation of the gauge constraint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For three complex spatial difference symbols and a complex time symbol, the time-time component of the centered trace-reversed Einstein symbol on a symmetric tensor is the spatial Laplacian term plus the double spatial divergence.")),
                    Paragraph(Text("For a sequence of compact-variable tensors K indexed by integer time, prescribe the four initial slices using the two indicated source slices. If K obeys the centered sourced wave recurrence and the source has zero scaled gauge divergence at each time, every K slice has zero scaled gauge divergence. The temporal width in the assertion is an algebraic parameter.")),
                    Paragraph(Text("The proof calculates the divergence of the spatial numerator, cancels the constraints at all four initial slices, and propagates them in both directions by the homogeneous stride-two recurrence."))),
                DescribeRole.Theorem)
        ), []));
}
