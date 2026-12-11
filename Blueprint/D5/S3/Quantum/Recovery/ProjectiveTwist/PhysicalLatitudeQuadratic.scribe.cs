using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class PhysicalLatitudeQuadraticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The physical balanced-latitude threshold has a quadratic upper envelope",
        H("The physical balanced-latitude threshold has a quadratic upper envelope"), Blocks(
            Describe.Lean(DescribeId.Create("physical-latitude-quadratic-feasible"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeQuadratic.quadratic_feasible"),
                H("A literal rank-two companion achieves the quadratic upper envelope"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the two odd Fourier spinors. Allocate their probabilities so the even nonconstant Fourier coefficient vanishes exactly; the other nonconstant coefficients are strictly positive. The all-ones coefficient then determines the explicit sufficient threshold. The antipodal lower envelope from the separate reflection theorem gives zero first derivative at the balanced point."))), DescribeRole.Theorem))));
}
