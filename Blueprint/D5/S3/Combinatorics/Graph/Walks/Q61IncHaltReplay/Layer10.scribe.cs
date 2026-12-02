using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay;

internal sealed class Layer10Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer10";
    private const string Digest =
        "Kernel replay of layer 10 of the guarded increment-halt certificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Checked increment–halt successors at layer 10"),
        Blocks(
            Paragraph(Text("The Lean kernel checks each bounded interval. Joining the intervals proves the "
                    + "checker result for each phase bucket.")),
            Describe.Lean(
                DescribeId.Create("concretelayer10"),
                DeclarationHandle.Create(Module + ".concreteLayer10"),
                H("The full layer passes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The checker accepts the transition from layer 10 to layer 11."))),
                DescribeRole.Theorem))));
}
