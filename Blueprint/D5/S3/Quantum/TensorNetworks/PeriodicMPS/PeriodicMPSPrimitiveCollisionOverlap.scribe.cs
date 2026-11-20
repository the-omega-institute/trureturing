using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS;

internal sealed class PeriodicMPSPrimitiveCollisionOverlapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/PeriodicMPSPrimitiveCollisionOverlap";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exponential overlap rate in a primitive collision",
        H("The exponential overlap rate in a primitive collision"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsprimitivecollisionoverlap-collision-overlap-sharp-rate"),
                DeclarationHandle.Create(Module + ".collision_overlap_sharp_rate"),
                H("The exponential overlap rate in a primitive collision"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nth root of the normalized overlap magnitude tends to (3+√41)/10. The same construction gives the cross-contraction formula and an explicit exponential entrywise bound after tracing out the complement of the observed pair."))),
                DescribeRole.Theorem))));
}
