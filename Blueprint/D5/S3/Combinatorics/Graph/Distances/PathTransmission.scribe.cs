using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class PathTransmissionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/PathTransmission";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The path maximizes every admissible transmission spread.",
        H("The path maximizes every admissible transmission spread"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("transmissionspread"),
                DeclarationHandle.Create(Module + ".transmissionSpread"),
                H("Difference of the transmission tails"),
                StatementSource.FromAuthor(Disp(SpreadFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "Take the maximum over pairs of vertex selections of size k, with zero as an additional "
                        + "candidate. For 0 < k < the tree order, an antitone ordering realizes it with the two "
                        + "tails."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("transmissionspread-eq-sortedtails"),
                DeclarationHandle.Create(Module + ".transmissionSpread_eq_sortedTails"),
                H("The spread equals the two sorted tails"),
                StatementSource.FromAuthor(Disp(SortedFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "The bijection lists every vertex exactly once in nonincreasing transmission order, "
                        + "preserving repeated values. Its first and last k entries attain the maximum, including "
                        + "ties at a boundary."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tamura-path-maximum"),
                DeclarationHandle.Create(Module + ".tamura_path_maximum"),
                H("Tamura–Palacios–Petojević Conjecture 7.2"),
                StatementSource.FromAuthor(Disp(MaximumFormula())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/EdgeLabeling/tamurapalaciospetojevic2026asymmetry")),
                Blocks(Paragraph(DefinitionDsl.Text(
                        "For every finite simple tree T of order n and each natural index from one through "
                        + "floor(n/2), the gap between its k largest and k smallest transmissions is bounded by "
                        + "the same gap on the path of order n. The centroid charge bounds the tree gap and "
                        + "cancels exactly on the path, whose tail selections give equality in the bound at "
                        + "the two thresholds."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("tamura-palacios-petojevic-conjecture-7-2"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Module + ".transmissionSpread_eq_sortedTails")])))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Named(name), [.. arguments]);
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula V => F.Id("V");
    private static Formula G => F.Id("G");
    private static Formula K => F.Id("k");
    private static Formula Card => Call("card", V);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, variable, Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula FiniteGraph(Formula body) =>
        All(V, Named("Type"), Seq(OpenBracket, Call("Fintype", V), CloseBracket, Sp,
            All(G, Call("SimpleGraph", V), body)));

    private static Formula Spread(Formula graph) => Call("transmissionSpread", graph, K);

    private static Formula MaximumFormula() =>
        FiniteGraph(All(K, N,
            Seq(Call("IsTree", G), Sp, Land, Sp, D(1), Sp, Leq, Sp, K, Sp, Land, Sp,
                K, Sp, Leq, Sp, Lfloor, Seq(Frac, Grp(Card), Grp(D(2))), Rfloor, Sp, Implies, Sp,
                Spread(G), Sp, Leq, Sp, Spread(Call("pathGraph", Card)))));

    private static Formula SortedFormula()
    {
        Formula e = F.Id("e"), j = F.Id("j");
        Formula ranked = Call("transmission", G, new Formula.Apply(e, [j]));
        Formula rankedFunction = Seq(LambdaLower, Sp, j, Dot, Sp, ranked);
        Formula head = new Formula.Subscript(Sum, Grp(j, Sp, Lt, Sp, K));
        Formula tail = new Formula.Subscript(Sum, Grp(j, Sp, Geq, Sp, Card, Minus, K));
        return FiniteGraph(All(K, N, All(e, Seq(Call("Fin", Card), Sp, Equiv, Sp, V),
            Seq(D(0), Sp, Lt, Sp, K, Sp, Land, Sp, K, Sp, Lt, Sp, Card, Sp, Land, Sp,
                Call("Antitone", rankedFunction), Sp, Implies, Sp, Spread(G), Sp, Eq, Sp,
                head, Sp, ranked, Sp, Minus, Sp, tail, Sp, ranked))));
    }

    private static Formula SpreadFormula()
    {
        Formula a = F.Id("A"), b = F.Id("B"), v = F.Id("v");
        Formula sumA = new Formula.Subscript(Sum, Grp(v, Sp, InMacro, Sp, a));
        Formula sumB = new Formula.Subscript(Sum, Grp(v, Sp, InMacro, Sp, b));
        Formula tr = Call("transmission", G, v);
        Formula scores = Seq(OpenBrace, sumA, Sp, tr, Sp, Minus, Sp, sumB, Sp, tr, Sp, Mid, Sp,
            a, Comma, b, Sp, InMacro, Sp, Call("Finset", V), Comma, Sp,
            Call("card", a), Sp, Eq, Sp, Call("card", b), Sp, Eq, Sp, K, CloseBrace);
        return FiniteGraph(All(K, N, Seq(Spread(G), Sp, Eq, Sp,
            Call("max", Seq(OpenBrace, D(0), CloseBrace, Sp, Cup, Sp, scores)))));
    }
}
