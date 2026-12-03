using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class ComponentOrientationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/ComponentOrientations";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Component flips organize the hook sums into marked subsets of the larger sides.",
        H("Component flips and the hook sign"),
        Blocks(
            Describe.Lean(DescribeId.Create("graphhookbinomial-sign"),
                DeclarationHandle.Create(Owner + ".graphHookBinomial_sign"),
                H("Marked complements of singleton leaves"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("Flipping a component changes the center size by the difference of its side sizes. For fixed singleton leaves, unions of available marked blocks give a subfamily of complements containing the full set. Their cardinality multiplicities satisfy the bounds needed for the alternating Stirling theorem."))),
                DescribeRole.Theorem))));
}
