using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay;

internal sealed class Layer14Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer14";
    private const string Digest =
        "Kernel replay of layer 14 of the guarded increment-halt certificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Checked increment–halt successors at layer 14"),
        Blocks(
            Paragraph(Text("The Lean kernel checks each bounded interval. Joining the intervals proves the "
                    + "checker result for each phase bucket.")),
            Describe.Lean(
                DescribeId.Create("concretelayer14"),
                DeclarationHandle.Create(Module + ".concreteLayer14"),
                H("The full layer passes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The checker accepts the transition from layer 14 to layer 15."))),
                DescribeRole.Theorem))));
}
