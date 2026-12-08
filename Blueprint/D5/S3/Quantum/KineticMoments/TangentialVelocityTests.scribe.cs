using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.KineticMoments;

internal sealed class TangentialVelocityTestsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two tangent derivatives select the quadratic velocity response.",
        H("Weighted velocity tests for a shear stress"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-tangent-velocity-tests"),
                DeclarationHandle.Create("D5/S3/Quantum/KineticMoments/TangentialVelocityTests.weighted_tests"),
                H("Two velocity derivatives of the mass, current, and stress tests"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Both derivations kill the common scalar weight. Their values on the velocity coordinates are scalars in the base ring. Applying the two derivations successively gives zero for the mass and current tests and a weighted symmetric product of the two directions for the stress test.")),
                    Paragraph(Text("For free transport the Fourier phase depends on the projection of velocity onto the spatial wave vector. Derivatives perpendicular to that vector kill this weight. The identities supply the differentiated tests in two integrations by parts. The independent replay checks this application through exact moment integrals for compact nonnegative inputs. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1907"))),
                DescribeRole.Theorem)), []));
}
