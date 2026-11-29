using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay;

internal sealed class Layer12Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer12";
    private const string Digest =
        "Kernel replay of layer 12 of the guarded increment-halt certificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Checked increment–halt successors at layer 12"),
        Blocks(
            Paragraph(Text("The Lean kernel checks each bounded interval. Joining the intervals proves the "
                    + "checker result for each phase bucket.")),
            Describe.Lean(
                DescribeId.Create("concretelayer12"),
                DeclarationHandle.Create(Module + ".concreteLayer12"),
                H("The full layer passes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The checker accepts the transition from layer 12 to layer 13."))),
                DescribeRole.Theorem))));
}
