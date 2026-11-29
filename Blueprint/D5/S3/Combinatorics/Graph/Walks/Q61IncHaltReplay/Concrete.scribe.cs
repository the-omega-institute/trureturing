using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay;

internal sealed class Q61IncHaltConcreteDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Concrete";
    private const string Digest =
        "Discharge the finite upper check for the literal increment-halt compiler.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("The concrete short-return upper certificate"),
        Blocks(
            Paragraph(Text("The initial frontier is the stipulated one. The eighteen layer proofs validate the "
                    + "successors required by the independent checker.")),
            Describe.Lean(
                DescribeId.Create("finiteuppercheck"),
                DeclarationHandle.Create(Module + ".finiteUpperCheck"),
                H("The concrete data satisfy the finite upper check"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The packed frontiers and hints witness the existence of a certificate accepted at "
                    + "every elapsed layer before eighteen."))),
                DescribeRole.Theorem))));
}
