using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class PeriodicMPSFullTraceReflectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceReflection";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective invariants at a collective antiunitary fixed state",
        H("Projective invariants at a collective antiunitary fixed state"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsfulltracereflection-weighted-invariants-of-collectivereflection-fixed"),
                DeclarationHandle.Create(Module + ".weighted_invariants_of_collectiveReflection_fixed"),
                H("Invariant constraints at a fixed ray"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At length n ≥ 6, for a length-two spanning core and a unit Bloch normal, a collectively reflected projector that equals its original projector satisfies the weighted invariant equations. The scale has unit norm."))),
                DescribeRole.Theorem))));
}
