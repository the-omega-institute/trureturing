using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.K3DirectProduct;

internal sealed class K3DirectProductFoundationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three-row direct product on a cyclic column set.",
        H("The three-row complete graph direct product"),
        Blocks(
            Describe.Lean(DescribeId.Create("direct-product"), DeclarationHandle.Create(Owner + "directProduct"),
                H("Product adjacency"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On Fin 3 × ZMod n, two vertices are adjacent exactly when both coordinates differ."))),
                DescribeRole.Definition))));
}
