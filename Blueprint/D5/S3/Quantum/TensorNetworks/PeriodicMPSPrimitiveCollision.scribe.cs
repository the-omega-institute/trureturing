using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks;

internal sealed class PeriodicMPSPrimitiveCollisionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPSPrimitiveCollision";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-site ambiguity at primitive periodic matrix product states",
        H("Two-site ambiguity at primitive periodic matrix product states"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsprimitivecollision-primitive-two-site-collision"),
                DeclarationHandle.Create(Module + ".primitive_two_site_collision"),
                H("Two-site ambiguity at primitive periodic matrix product states"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Geometry/critchmorton2014mps")),
                Blocks(Paragraph(Text("For each length at least seven, the two explicit trace states are nonzero and nonproportional and share a positive definite trace-one adjacent marginal. Both cores have length-two spanning and strict two-step transfer positivity, and their marginal Jacobians have rank eight."))),
                DescribeRole.Theorem))));
}
