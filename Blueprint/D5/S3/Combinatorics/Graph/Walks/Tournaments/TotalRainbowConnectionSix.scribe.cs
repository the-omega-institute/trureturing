using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Tournaments;

internal sealed class TotalRainbowConnectionSixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lei2018totalrainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "TotalRainbowConnectionSix", H("Total rainbow connection at six"), Blocks(
            Describe.Lean(DescribeId.Create("directed-path"),
                DeclarationHandle.Create(Owner + ".DirectedPath"), H("Directed paths"),
                StatementSource.FromAuthor(Disp(PathFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A path from u to v consists of the source u followed by a tail t. Consecutive vertices follow the arc relation, the full list has distinct vertices, and its last vertex is v. The path length is the length of t. The empty tail gives the zero-arc path from a vertex to itself. In the formula, getLastOption denotes getLast?."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("total-rainbow-connection-number"),
                DeclarationHandle.Create(Owner + ".totalRainbowConnectionNumber"), H("Total rainbow connection number"),
                StatementSource.FromAuthor(Disp(NumberFormula("totalRainbowConnectionNumber", "TotalRainbowConnected"))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A total colouring assigns a palette colour to every vertex and every arc of R. A path is total rainbow when the colours of its arcs and internal vertices are pairwise distinct. A colouring connects R if it provides such a path for every ordered pair. The number is the natural infimum of the palette sizes admitting such a colouring. The defining set may be empty on general relations. The theorem exhibits attainment on its tournament."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("strong-total-rainbow-connection-number"),
                DeclarationHandle.Create(Owner + ".strongTotalRainbowConnectionNumber"), H("Strong total rainbow connection number"),
                StatementSource.FromAuthor(Disp(NumberFormula("strongTotalRainbowConnectionNumber", "StronglyTotalRainbowConnected"))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A strong total rainbow colouring provides, for each ordered pair, a total rainbow path of minimum length among all directed paths for that pair. The number is the natural infimum over palette sizes admitting such a colouring. It is attained on the tournament in the theorem."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Owner + ".result"), H("Both minima equal six"),
                StatementSource.FromAuthor(Disp(ResultFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("One strongly connected tournament of order eight gives an affirmative answer to both questions in Problem 20. A six-colour assignment gives a total rainbow geodesic for every ordered pair. The path table checks adjacency, distinct vertices, distinct colours on all arcs and internal vertices, and the absence of a shorter directed path.")),
                    Paragraph(Text("With at most five colours, a total rainbow path can have at most three arcs. Six ordered pairs have unique three-arc paths and no shorter paths. Their colour constraints force the pair made of the colour of vertex 3 and the colour of arc 3 to 6 to equal the pair made of the colour of vertex 5 and the colour of arc 5 to 7. The forced path from 3 through 6 and 5 to 7 requires the colour of arc 3 to 6 to differ from both colours in the second pair. This contradiction excludes every palette of size at most five even for ordinary total rainbow connection."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lei-liu-magnant-shi-2017-tournament-total-rainbow"), ResolutionKind.Proved)))));

    private static Formula X(string name) => F.Id(name);
    private static Formula N(int value) => new Formula.Number(value);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(X(name))), [.. args]);
    private static Formula Paren(Formula term) => Seq(Left, Open, term, Right, Close);
    private static Formula RelationType(Formula vertex) => Seq(vertex, Sp, To, Sp, vertex, Sp, To, Sp, X("Prop"));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Is(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula AndF(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula SetOf(string name, Formula type, Formula condition) =>
        Seq(OpenBrace, X(name), Sp, Colon, Sp, type, Sp, Mid, Sp, condition, CloseBrace);

    private static Formula PathFormula()
    {
        Formula v = X("V"), r = X("R"), u = X("u"), w = X("v"), t = X("t");
        Formula full = Paren(Seq(u, Sp, Colon, Colon, Sp, t));
        Formula valid = AndF(Call("IsChain", r, full),
            AndF(Call("Nodup", full), Is(Call("getLastOption", full), Call("some", w))));
        return All("V", X("Type"), All("R", RelationType(v), All("u", v, All("v", v,
            Is(Call("DirectedPath", r, u, w), SetOf("t", Call("List", v), valid))))));
    }

    private static Formula NumberFormula(string name, string connected)
    {
        Formula v = X("V"), r = X("R");
        Formula paletteSizes = SetOf("k", X("Nat"),
            Ex("c", Call("TotalColouring", r, X("k")), Call(connected, X("c"))));
        return All("V", X("Type"), All("R", RelationType(v), Is(Call(name, r), Call("sInf", paletteSizes))));
    }

    private static Formula ResultFormula()
    {
        Formula n = X("n"), k = X("k"), r = X("R"), vertex = Call("Fin", n);
        Formula bound = new Formula.Binary(
            new Formula.Binary(N(2), FormulaBinaryOperator.Multiply, n),
            FormulaBinaryOperator.Subtract, N(4));
        Formula paths = All("u", vertex, All("v", vertex,
            Call("Nonempty", Call("DirectedPath", r, X("u"), X("v")))));
        Formula minima = AndF(Is(Call("totalRainbowConnectionNumber", r), k),
            Is(Call("strongTotalRainbowConnectionNumber", r), k));
        Formula clauses = AndF(Is(n, N(8)),
            AndF(Is(k, N(6)),
            AndF(AtMost(N(4), k),
            AndF(AtMost(k, bound),
            AndF(Call("Even", k),
            AndF(Call("IsTournament", r), AndF(Paren(paths), minima)))))));
        return Ex("n", X("Nat"), Ex("k", X("Nat"), Ex("R", RelationType(vertex), clauses)));
    }
}
