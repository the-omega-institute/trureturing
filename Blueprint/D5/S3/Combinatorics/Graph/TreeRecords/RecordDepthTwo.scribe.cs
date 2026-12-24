using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.TreeRecords;

internal sealed class RecordDepthTwoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/lillorosastrandafir2025recordenumeration");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The second column of Lillo, Rosas and Trandafir's Table 4 counts two-component forests on the positive labels. The index n counts those labels, with the distinguished root represented by 0.",
        H("Two-component forests from the sum of record depths"),
        Blocks(
            Node("graph-depth-sum", "Sum of record depths", "graphDepthSum",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                "On the graph tree, a positive vertex is a record if its label exceeds every strict ancestor on the unique path to 0. Sum the graph distances to 0 over exactly these vertices. Path length counts edges."),
            Node("trees", "Rooted graph trees of record-depth sum two", "Trees",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source),
                "Take connected acyclic simple graphs on the labels 0 through n with the fixed root 0 and record-depth sum equal to two."),
            Node("forests", "Labelled forests with two connected components", "Forests",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source),
                "Take acyclic simple graphs on the positive labels 1 through n. The type of connected components has cardinality two. Isolated vertices count, and the two components are unordered and carry no root data. In Lean, Fin n embeds in Fin (n + 1) by sending x to x.succ."),
            Node("equiv", "Delete the root and reattach at the maxima", "recordDepthTwoEquiv",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source),
                "Every root child contributes one. A deeper record and its root-child ancestor contribute at least three together. Hence a tree of record-depth sum two has exactly two root children and all records are root children. After deleting 0, the components are the two record blocks, headed by their maximum labels.",
                "The forward map restricts adjacency to the positive labels. The inverse adds 0 and joins it to precisely the maximum label of each component. It preserves every edge and non-edge between positive labels. The maxima are the two root children and the only positive records in the reconstructed tree.",
                "Deleting the added root returns the original labelled forest. Reattaching a deleted root restores exactly the original incident edges. All positive-label edges agree in both round trips, so the round trips are equalities of the labelled graphs."),
            Describe.Lean(DescribeId.Create("card-eq"), DeclarationHandle.Create(Prefix + "card_eq"),
                H("The depth-two column counts two-component forests"),
                StatementSource.FromAuthor(CardinalityFormula()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Taking the cardinality of each side of the labelled graph equivalence gives the equality for every natural n. The Table 4 range is n at least one. At n equal to one both classes are empty."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lillo-rosas-trandafir-2025-table-4-record-depth-two"), ResolutionKind.Proved))), []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, AssessedProvenance provenance, params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), provenance,
            Blocks(System.Array.ConvertAll(paragraphs, p => Paragraph(Text(p)))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula CardinalityFormula()
    {
        Formula n = F.Id("n");
        return Disp(Seq(Forall, Sp, Open, n, Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            Sp, Call("card", Call("Trees", n)), Sp, F.Eq, Sp, Call("card", Call("Forests", n))));
    }
}
