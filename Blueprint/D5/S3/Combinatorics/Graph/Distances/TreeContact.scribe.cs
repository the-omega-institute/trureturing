using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class TreeContactDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Distances/TreeContact.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unique path from a vertex to a spine meets it first at a contact vertex. Distances to other spine vertices then add along the spine.",
        H("Distances along a tree path"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-treecontact-exists-first-contact"),
                DeclarationHandle.Create(Prefix + "exists_first_contact"), H("First contact with the spine"),
                StatementSource.FromAuthor(Disp(exists_first_contact())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let T be a tree on any carrier V, p a simple path from a to b, x any vertex, and q the unique tree path from x to a. The expression p(i) denotes the vertex at position i, and natDist is the absolute natural distance between positions. The path to a spine endpoint first meets the given path at a uniquely positioned vertex. The theorem supplies a contact and the distance formula at every position."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("poklukar-treecontact-eccent-eq-max-edist-of-diametral"),
                DeclarationHandle.Create(Prefix + "eccent_eq_max_edist_of_diametral"), H("Eccentricity from a diametral pair"),
                StatementSource.FromAuthor(Disp(eccent_eq_max_edist_of_diametral())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Let T be a tree on a finite carrier and let a and b be vertices whose distance equals the diameter. The identity holds for every vertex v. The distances and eccentricity in the equation are extended natural numbers. Lemma 2.1 gives the maximum-distance identity."))), DescribeRole.Theorem)
        ), []));

    private static Formula exists_first_contact() => Seq(
        Exists, Sp, F.Id("i"), InMacro, Sp, Seq(Operatorname, Grp(F.Id("Fin"))),
        Open, Seq(Operatorname, Grp(F.Id("length"))), Open, F.Id("p"), Close, Plus,
        D(1), Close, Comma, Exists, Sp, F.Id("k"),
        InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, F.Id("k"), Le,
        Sp, Seq(Operatorname, Grp(F.Id("length"))), Open, F.Id("q"), Close, Land,
        Sp, F.Id("q"), Open, F.Id("k"), Close, Eq,
        F.Id("p"), Open, F.Id("i"), Close, Land, Sp,
        Open, Forall, Sp, F.Id("l"), Lt, F.Id("k"),
        Comma, Neg, Sp, Open, F.Id("q"), Open,
        F.Id("l"), Close, InMacro, Sp, Seq(Operatorname, Grp(F.Id("support"))), Open,
        F.Id("p"), Close, Close, Close, Land, Sp,
        Open, Forall, Sp, F.Id("j"), InMacro, Sp,
        Seq(Operatorname, Grp(F.Id("Fin"))), Open, Seq(Operatorname, Grp(F.Id("length"))), Open, F.Id("p"), Close,
        Plus, D(1), Close, Comma, Seq(Operatorname, Grp(F.Id("dist"))), Open,
        F.Id("x"), Comma, F.Id("p"), Open, F.Id("j"), Close,
        Close, Eq, Seq(Operatorname, Grp(F.Id("dist"))), Open, F.Id("x"), Comma,
        F.Id("p"), Open, F.Id("i"), Close, Close, Plus,
        Seq(Operatorname, Grp(F.Id("natDist"))), Open, F.Id("i"), Comma, F.Id("j"), Close,
        Close);

    private static Formula eccent_eq_max_edist_of_diametral() => Seq(
        Seq(Operatorname, Grp(F.Id("ecc"))), Open, F.Id("T"), Comma, F.Id("v"), Close,
        Eq, Seq(Operatorname, Grp(F.Id("max"))), Open, Seq(Operatorname, Grp(F.Id("edist"))), Open, F.Id("T"),
        Comma, F.Id("v"), Comma, F.Id("a"), Close, Comma,
        Seq(Operatorname, Grp(F.Id("edist"))), Open, F.Id("T"), Comma, F.Id("v"), Comma,
        F.Id("b"), Close, Close);
}
