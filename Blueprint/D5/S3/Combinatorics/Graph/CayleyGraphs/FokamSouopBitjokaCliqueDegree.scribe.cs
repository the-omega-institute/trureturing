using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FokamSouopBitjokaCliqueDegreeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/fokamsouopbitjoka2026deficiency");
    private const string Problem = "fokam-souop-bitjoka-2026-clique-degree-forcing";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every degree at least three, a clique gives a sharp order bound in finite abelian Cayley hosts.",
        H("Clique degree forcing in finite abelian Cayley graphs"),
        Blocks(Describe.Lean(
            DescribeId.Create("fokam-souop-bitjoka-clique-degree-forcing"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree.result"),
            H("Sharp order bound and attainment"),
            StatementSource.FromAuthor(Disp(ResultStatement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Here K is the complete graph on d vertices, P is ZMod d × ZMod 2, "
                    + "and Cay(A,S) is the simple additive Cayley graph. Admissible(S) means that "
                    + "zero is excluded and the finite connection set is closed under negation. "
                    + "IndEmb denotes existence of an injection preserving and reflecting adjacency. "
                    + "These are the conditions in Definition 2.1. Its degree is the cardinality of S, "
                    + "which equals the degree at each vertex by translation.")),
                Paragraph(Text("Let C be the labels of the clique and B its difference set. Then B contains "
                    + "zero, has size at least d, and lies in S with zero adjoined. For a difference x in B, "
                    + "the clique and its translate by x both fit in a translate of B. Their intersection "
                    + "has at least d − 1 points. Two such intersections in C have a common point since "
                    + "2(d − 1) > d. Subtracting the two corresponding clique labels yields closure of B "
                    + "under subtraction.")),
                Paragraph(Text("If B has size d + 1, all steps stay in B after translating the root to zero. "
                    + "Otherwise B has size d and the only generator outside B is an involution, so the "
                    + "steps stay in B and its translate by that involution. Connectedness places the "
                    + "embedding in a single component as in Lemma 2.3. The host may have other components.")),
                Paragraph(Text("The attaining host takes all nonzero horizontal generators and the vertical "
                    + "generator (0,1). Its zero layer is an induced clique. A horizontal step when needed "
                    + "and a vertical step when needed reach every vertex from zero. The host realizes order "
                    + "2d, so the least excluded order in Problem 3 for K is 2d + 1. The bound concerns d "
                    + "at least three. At degree two the cycle on five vertices contains an induced edge. "
                    + "The separate question about levels above maximum degree plus two is outside this result."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(Problem), ResolutionKind.Proved)))));

    private static Formula ResultStatement()
    {
        Formula d = F.Id("d"), k = F.Id("K"), a = F.Id("A"), s = F.Id("S");
        Formula v = F.Id("V"), g = F.Id("G"), p = F.Id("P");
        Formula order = Seq(D(2), Sp, Times, Sp, d);
        Formula host = Call("Cay", a, s), attaining = Call("Cay", p, s);
        var source = Bind(FormulaQuantifier.ForAll, "V", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", v), CloseBracket, Sp,
            Bind(FormulaQuantifier.ForAll, "G", Call("SimpleGraph", v), Seq(
                Call("Connected", g), Sp, Rightarrow, Sp,
                Call("IndEmb", g, host), Sp, Rightarrow, Sp,
                Call("IndEmb", k, g), Sp, Rightarrow, Sp,
                Call("card", v), Sp, Le, Sp, order))));
        var bound = Bind(FormulaQuantifier.ForAll, "A", F.Id("Type"), Seq(
            OpenBracket, Call("AddCommGroup", a), CloseBracket, Sp,
            OpenBracket, Call("Finite", a), CloseBracket, Sp,
            Bind(FormulaQuantifier.ForAll, "S", Call("Finset", a), Seq(
                Call("Admissible", s), Sp, Rightarrow, Sp,
                Call("card", s), Sp, Eq, Sp, d, Sp, Rightarrow, Sp, source))));
        var sharp = Bind(FormulaQuantifier.Exists, "S", Call("Finset", p), Seq(
            Call("Admissible", s), Sp, Land, Sp, Call("card", s), Sp, Eq, Sp, d, Sp, Land, Sp,
            Call("Connected", attaining), Sp, Land, Sp, Call("Regular", attaining, d), Sp, Land, Sp,
            Call("IndEmb", k, attaining), Sp, Land, Sp, Call("card", p), Sp, Eq, Sp, order));
        return Bind(FormulaQuantifier.ForAll, "d", Seq(Mathbb, Grp(F.Id("N"))), Seq(
            D(3), Sp, Le, Sp, d, Sp, Rightarrow, Sp, Open,
            Call("maxDegree", k), Sp, Eq, Sp, d, Sp, Minus, Sp, D(1), Sp, Land, Sp,
            Open, bound, Close, Sp, Land, Sp, Open, sharp, Close, Close));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
}
