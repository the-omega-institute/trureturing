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
                Blocks(Paragraph(Text("A total colouring assigns a palette colour to every vertex and every arc of R. A path is total rainbow when the colours of its arcs and internal vertices are pairwise distinct. A colouring connects R if it provides such a path for every ordered pair. The number is the natural infimum of the palette sizes admitting such a colouring. The defining set may be empty on general relations. The theorem exhibits attainment on every tournament in the family."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("strong-total-rainbow-connection-number"),
                DeclarationHandle.Create(Owner + ".strongTotalRainbowConnectionNumber"), H("Strong total rainbow connection number"),
                StatementSource.FromAuthor(Disp(NumberFormula("strongTotalRainbowConnectionNumber", "StronglyTotalRainbowConnected"))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A strong total rainbow colouring provides, for each ordered pair, a total rainbow path of minimum length among all directed paths for that pair. The number is the natural infimum over palette sizes admitting such a colouring. It is attained on every tournament in the family."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("family-at-order"),
                DeclarationHandle.Create(Owner + ".TransitiveReplacement.familyAtOrder"), H("Both minima equal six at every order at least eight"),
                StatementSource.FromAuthor(Disp(ResultFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For n ≥ 8 the carrier FamilyVertex (n − 8) is Fin 7 ⊕ Fin ((n − 8) + 1). Replace base vertex 7 by the ordered second summand, with arcs from smaller to larger indices. The existential witness R is familyArc, which inherits the base orientation on every other pair.")),
                    Paragraph(Text("The six-colouring lifts base rainbow geodesics between distinct fibres. A competing path projects to a base path of no greater length after deleting repetitions. Within the ordered fibre, a self pair uses the empty path and an increasing pair uses its direct arc. A decreasing pair uses the rainbow path through base vertices 2 and 5. A two-arc shortcut would require an increasing chain or opposite base arcs between vertex 7 and the same outside vertex.")),
                    Paragraph(Text("With at most five colours, a rainbow path has at most three arcs. The six selected base pairs have distance three and unique three-arc paths with both internal vertices outside the replacement fibre. Fix a representative of vertex 7. Projection cannot shorten any candidate rainbow path for these pairs, so the unique base paths and their singleton internal fibres force the corresponding lifted paths.")),
                    Paragraph(Text("The forced paths equate the pair of colours of vertex 3 and arc 3 to 6 with the pair of colours of vertex 5 and the arc from 5 to the representative of 7. The forced path through 3, 6 and 5 to that representative requires the colour of arc 3 to 6 to differ from both colours of the second pair. Thus six is the least feasible palette size for ordinary and strong connection. It is even and lies between 4 and 2n − 4 throughout the stated range.")),
                    Paragraph(Text("The family admission is tracked at https://github.com/the-omega-institute/trureturing/issues/42068."))),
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
        Formula n = X("n");
        Formula parameter = new Formula.Binary(n, FormulaBinaryOperator.Subtract, N(8));
        Formula vertex = Call("FamilyVertex", Paren(parameter));
        Formula r = X("R");
        Formula paths = All("u", vertex, All("v", vertex,
            Call("Nonempty", Call("DirectedPath", r, X("u"), X("v")))));
        Formula minima = AndF(Is(Call("totalRainbowConnectionNumber", r), N(6)),
            Is(Call("strongTotalRainbowConnectionNumber", r), N(6)));
        Formula clauses = AndF(Is(Call("card", vertex), n),
            AndF(Call("IsTournament", r), AndF(Paren(paths), minima)));
        return All("n", X("Nat"), All("hn", AtMost(N(8), n), Ex("R", RelationType(vertex), clauses)));
    }
}
