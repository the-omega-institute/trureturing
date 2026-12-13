using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarMaximizingDiametersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each order and exact maximum degree in the source range, the maximizing tree diameters are exactly the best-scoring candidates obtained by rounding the vertices of residue-class quadratics.",
        H("All maximizing diameters of trees of exact prescribed maximum degree"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-maximizingdiameters-maximizing-diameter-iff"),
                DeclarationHandle.Create(Prefix + "maximizing_diameter_iff"), H("The complete set of maximizing diameters"),
                StatementSource.FromAuthor(Disp(maximizing_diameter_iff())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let n and Δ be natural numbers with 4 ≤ Δ ≤ n−1 and let d be any integer. Put c = Δ−2. Graph(Fin(n)) is the set of simple graphs on Fin n. IsMaximizer compares the inverse index with that of every tree on the same carrier of the same exact maximum degree. Natural diameters are cast to integers. Section 7 asks for an explicit classification in the exact-degree range from four through one less than the order. Set c to the degree minus two. At a feasible diameter d, there are n−1−d extra leaves, at least c and at most c(d−1). Every tree maximizer has a canonical caterpillar model. At each candidate the theorem compares the exact rational score with every other candidate and retains equality. Each winning diameter is realized by an actual maximizing tree on Fin n. The 2(Δ−2) residue classes contribute at most two diameters each, so at most 4(Δ−2) distinct candidate scores suffice to find all winners."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("poklukar-2026-inverse-eccentricity-maximizing-diameters"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("poklukar-maximizingdiameters-maximizer-iff"),
                DeclarationHandle.Create(Prefix + "maximizer_iff"), H("Classification of maximizing trees on any finite carrier"),
                StatementSource.FromAuthor(Disp(maximizer_iff())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let T be any tree on a finite carrier of order n with exact maximum degree Δ, where 4 ≤ Δ ≤ n−1 and c = Δ−2. The symbol for graph isomorphism denotes existence of an isomorphism. The candidate comparison uses the integer cast of the diameter. The inverse index sums eccentricity divided by degree over all vertices. The strict transfer theorem and the fixed-diameter equality classification give a canonical caterpillar up to graph isomorphism. The candidate comparison then determines exactly which canonical caterpillars maximize the index."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("poklukar-maximizingdiameters-exists-maximizer-with-score"),
                DeclarationHandle.Create(Prefix + "exists_maximizer_with_score"), H("Existence and the winning index"),
                StatementSource.FromAuthor(Disp(exists_maximizer_with_score())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For all natural n and Δ with 4 ≤ Δ ≤ n−1, put c = Δ−2. MaximizesScore compares with all feasible diameters. The feasible endpoint yields a tree of the required order and exact maximum degree. A maximum exists in the finite class on Fin n. Its index equals the published score at its diameter."))), DescribeRole.Theorem)
        ), []));

    private static Formula maximizing_diameter_iff() => Seq(
        Open, Exists, Sp, F.Id("T"), InMacro, Sp,
        Seq(Operatorname, Grp(F.Id("Graph"))), Open, Seq(Operatorname, Grp(F.Id("Fin"))), Open, F.Id("n"), Close,
        Close, Comma, Seq(Operatorname, Grp(F.Id("Tree"))), Open, F.Id("T"), Close,
        Land, Sp, Seq(Operatorname, Grp(F.Id("maxDegree"))), Open, F.Id("T"), Close,
        Eq, Delta, Sp, Land, Sp, Seq(Operatorname, Grp(F.Id("diam"))),
        Open, F.Id("T"), Close, Eq, F.Id("d"), Land,
        Sp, Seq(Operatorname, Grp(F.Id("IsMaximizer"))), Open, F.Id("T"), Close, Close,
        Leftrightarrow, Sp, F.Id("d"), InMacro, Sp, Seq(Operatorname, Grp(F.Id("Candidates"))),
        Open, F.Id("n"), Comma, F.Id("c"), Close, Land,
        Sp, Open, Forall, Sp, F.Id("e"), InMacro,
        Sp, Seq(Operatorname, Grp(F.Id("Candidates"))), Open, F.Id("n"), Comma, F.Id("c"),
        Close, Comma, Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("n"), Comma,
        F.Id("c"), Comma, F.Id("e"), Close, Le, Sp,
        Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("n"), Comma, F.Id("c"), Comma,
        F.Id("d"), Close, Close);

    private static Formula maximizer_iff() => Seq(
        Seq(Operatorname, Grp(F.Id("IsMaximizer"))), Open, F.Id("T"), Close, Leftrightarrow, Sp,
        F.Id("T"), Sim, Sp, Seq(Operatorname, Grp(F.Id("canonicalCaterpillar"))), Open, F.Id("n"),
        Comma, F.Id("c"), Comma, Seq(Operatorname, Grp(F.Id("diam"))), Open, F.Id("T"),
        Close, Close, Land, Sp, Seq(Operatorname, Grp(F.Id("diam"))), Open,
        F.Id("T"), Close, InMacro, Sp, Seq(Operatorname, Grp(F.Id("Candidates"))), Open,
        F.Id("n"), Comma, F.Id("c"), Close, Land, Sp,
        Open, Forall, Sp, F.Id("e"), InMacro, Sp,
        Seq(Operatorname, Grp(F.Id("Candidates"))), Open, F.Id("n"), Comma, F.Id("c"), Close,
        Comma, Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("n"), Comma, F.Id("c"),
        Comma, F.Id("e"), Close, Le, Sp, Seq(Operatorname, Grp(F.Id("score"))),
        Open, F.Id("n"), Comma, F.Id("c"), Comma, Seq(Operatorname, Grp(F.Id("diam"))),
        Open, F.Id("T"), Close, Close, Close);

    private static Formula exists_maximizer_with_score() => Seq(
        Exists, Sp, F.Id("T"), InMacro, Sp, Seq(Operatorname, Grp(F.Id("Graph"))),
        Open, Seq(Operatorname, Grp(F.Id("Fin"))), Open, F.Id("n"), Close, Close,
        Comma, Seq(Operatorname, Grp(F.Id("Tree"))), Open, F.Id("T"), Close, Land,
        Sp, Seq(Operatorname, Grp(F.Id("maxDegree"))), Open, F.Id("T"), Close, Eq,
        Delta, Sp, Land, Sp, Seq(Operatorname, Grp(F.Id("IsMaximizer"))), Open,
        F.Id("T"), Close, Land, Sp, Seq(Operatorname, Grp(F.Id("MaximizesScore"))), Open,
        F.Id("n"), Comma, F.Id("c"), Comma, Seq(Operatorname, Grp(F.Id("diam"))), Open,
        F.Id("T"), Close, Close, Land, Sp, Seq(Operatorname, Grp(F.Id("index"))),
        Open, F.Id("T"), Close, Eq, Seq(Operatorname, Grp(F.Id("score"))), Open,
        F.Id("n"), Comma, F.Id("c"), Comma, Seq(Operatorname, Grp(F.Id("diam"))), Open,
        F.Id("T"), Close, Close);
}
