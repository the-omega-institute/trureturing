using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarCaterpillarModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarModel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The vertices off a diametral path partition into leaf fibers indexed by their unique parent on the path.",
        H("The caterpillar of a tree with only leaves off its spine"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-caterpillarmodel-exists-caterpillar-model"),
                DeclarationHandle.Create(Prefix + "exists_caterpillar_model"), H("A graph isomorphism and the exact leaf budget"),
                StatementSource.FromAuthor(Disp(exists_caterpillar_model())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let T be a tree of order n and maximum degree c+2 with a simple path p of length diam(T) whose endpoints are at distance diam(T). Assume every vertex outside p has degree one. Counts(m) is the set of natural vectors on Fin m, G(k) is the caterpillar with internal counts k and empty endpoint fibers, and total(k) sums the entries. Map each spine vertex to its index and enumerate the leaf fiber of each parent. The endpoint fibers are empty. The isomorphism and degree computation give the uniform cap, an attained cap and the total number of leaves."))), DescribeRole.Theorem)
        ), []));

    private static Formula exists_caterpillar_model() => Seq(
        Exists, Sp, F.Id("m"), InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))),
        Comma, Exists, Sp, F.Id("k"), InMacro, Sp,
        Seq(Operatorname, Grp(F.Id("Counts"))), Open, F.Id("m"), Close, Comma, F.Id("m"),
        Plus, D(1), Eq, Seq(Operatorname, Grp(F.Id("diam"))), Open, F.Id("T"),
        Close, Land, Sp, F.Id("G"), Open, F.Id("k"),
        Close, Sim, Sp, F.Id("T"), Land, Sp,
        Open, Forall, Sp, F.Id("i"), InMacro, Sp,
        Seq(Operatorname, Grp(F.Id("Fin"))), Open, F.Id("m"), Close, Comma, F.Id("k"),
        Open, F.Id("i"), Close, Le, Sp, F.Id("c"),
        Close, Land, Sp, Open, Exists, Sp,
        F.Id("i"), InMacro, Sp, Seq(Operatorname, Grp(F.Id("Fin"))), Open, F.Id("m"),
        Close, Comma, F.Id("k"), Open, F.Id("i"), Close,
        Eq, F.Id("c"), Close, Land, Sp, Seq(Operatorname, Grp(F.Id("total"))),
        Open, F.Id("k"), Close, Eq, F.Id("n"), Minus,
        Open, F.Id("m"), Plus, D(2), Close);
}
