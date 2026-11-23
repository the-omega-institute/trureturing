using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic;

internal sealed class RootedEnumerationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/mukherjeeray2026connected");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two child recurrences enumerate rooted selections by their number of initially colored vertices.",
        H("The two rooted states"),
        Blocks(
            Node("computed-root-state", "computedRootState", "One state for each omission flag",
                "A selection of the rooted tree contains the root and is closed under taking parents. At every selected vertex at most one child can be omitted. An omitted child's rooted subtree must be a path, with at most one child at each vertex. The false flag requires every child of the root to be selected. The true flag requires exactly one omitted path child. Both states multiply by X for the root. The false state multiplies the total child polynomials. The true state sums, over eligible omitted children, the product of the total polynomials of all other children."),
            Node("computed-root", "computedRoot", "Total at a vertex",
                "The total polynomial adds the two states. Starting from zero, each round uses the previous round's values at the children. A number of rounds greater than the forest's maximum depth minus the depth of the vertex yields the rooted enumerator. At a leaf the empty product gives X in the false state and the empty sum gives zero in the true state. Restriction to child subtrees and disjoint union with the root preserve the labels and total size."))));

    private static DocumentBlock Node(string id, string declaration, string title, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Definition);
}
