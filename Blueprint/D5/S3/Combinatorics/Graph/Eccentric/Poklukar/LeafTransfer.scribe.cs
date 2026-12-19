using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarLeafTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A transfer to a diametral endpoint preserves the tree and exact maximum degree while strictly increasing the inverse index when a nonleaf lies off the diametral path.",
        H("Strict index gain by transferring leaves"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-leaftransfer-exists-tree-maxdegree-eq-and-score-lt-of-off"),
                DeclarationHandle.Create(Prefix + "exists_tree_maxDegree_eq_and_score_lt_of_off_diametral_nonleaf"), H("Improvement at exact maximum degree"),
                StatementSource.FromAuthor(Disp(exists_tree_maxDegree_eq_and_score_lt_of_off_diametral_nonleaf())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let T be a tree on a finite carrier V with a simple path P between vertices at distance diam(T). Assume there is a vertex outside P of degree greater than one. Graph(V) denotes simple graphs on V. Choose a farthest nonleaf off the path. Move its pendant neighbors to a suitable endpoint. The surviving distances stay fixed, and the degree swap preserves the maximum degree. The local contribution gain and the lower bounds for every other contribution give a strict global gain."))), DescribeRole.Theorem)
        ), []));

    private static Formula exists_tree_maxDegree_eq_and_score_lt_of_off_diametral_nonleaf() => Seq(
        Exists, Sp, F.Id("H"), InMacro, Sp, Seq(Operatorname, Grp(F.Id("Graph"))),
        Open, F.Id("V"), Close, Comma, Seq(Operatorname, Grp(F.Id("Tree"))), Open,
        F.Id("H"), Close, Land, Sp, Seq(Operatorname, Grp(F.Id("maxDegree"))), Open,
        F.Id("H"), Close, Eq, Seq(Operatorname, Grp(F.Id("maxDegree"))), Open, F.Id("T"),
        Close, Land, Sp, Seq(Operatorname, Grp(F.Id("index"))), Open, F.Id("T"),
        Close, Lt, Seq(Operatorname, Grp(F.Id("index"))), Open, F.Id("H"), Close);
}
