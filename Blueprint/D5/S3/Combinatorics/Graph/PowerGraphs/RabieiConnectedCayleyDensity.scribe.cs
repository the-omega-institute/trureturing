using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class RabieiConnectedCayleyDensityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.";
    private const string ProblemSlug = "rabiei-iranmanesh-2026-connected-cayley-density";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/rabieiiranmanesh2026connectedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The connected intersection density for a rank-two primary group times a coprime cyclic factor is the maximum over explicit order and height layers.",
        H("Connected Cayley intersection density for three cyclic factors"),
        Blocks(
            Node("claim", "The parameter formula", DescribeRole.Definition,
                Paragraph(
                    Text("Printed page 14 reads “Open problem. Let p and q be distinct primes, and let 1 ≤ u ≤ v and a ≥ 1. Find a closed formula for the connected intersection density "),
                    Math(SourceDensity()),
                    Text(" in terms of p, q, u, v, a.”")),
                Paragraph(Text("The cyclic factors have orders pᵘ, pᵛ and qᵃ. Definition 1.4 maximizes the ordinary power-graph intersection density over inverse-closed generating sets omitting zero. AFTD OP-2165 proves the case u = v = 1."))),
            Node("result", "Exact connected intersection density for v ≥ 2", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Proved),
                Paragraph(Text("The formula and candidate bound hold for distinct primes p and q with 1 ≤ u ≤ v, 2 ≤ v and 1 ≤ a. "
                + "AFTD OP-2165 proves u = v = 1, so the two results cover the published parameters.")),
                Paragraph(Text("Two independent directions modulo p are necessary in any generating set. They lie in distinct inverse orbits. "
                + "A primitive involution requires p = 2 and u = 1, and both selected orbits cannot be singletons since their second reductions would vanish. "
                + "The resulting primitive part can be replaced by a standard set of the same cardinality and at least the same total weight. "
                + "At the optimal average, the excess of a weight is its difference from that average. All nonnegative excesses are included by a single threshold. "
                + "The remaining elements have nonpositive excess and can be discarded outside the two selected orbits. "
                + "Conversely, the high set and each standard primitive pattern generate together, giving every candidate as an attained density."))))));

    private static DocumentBlock Node(string selector, string title, DescribeRole role, params DocumentBlock[] prose) =>
        Node(selector, title, role, null, prose);

    private static DocumentBlock Node(string selector, string title, DescribeRole role,
        OpenProblemResolutionClaim? resolution, params DocumentBlock[] prose) =>
        Describe.Lean(DescribeId.Create("rabiei-connected-cayley-density-" + selector),
            DeclarationHandle.Create(Prefix + selector), H(title),
            StatementSource.FromAuthor(Disp(Claim())), AssessedProvenance.FromRepo(Source),
            Blocks(prose), role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula SourceDensity() =>
        new Formula.Apply(new Formula.Subscript(Rho, Seq(Operatorname, Grp(F.Id("gen")))),
            [GroupExpression(F.Id("p"), F.Id("q"), F.Id("u"), F.Id("v"), F.Id("a"))]);

    private static Formula GroupExpression(Formula p, Formula q, Formula u, Formula v, Formula a) =>
        Seq(Open, new Formula.Subscript(F.Id("C"), new Formula.Power(p, u)), Sp, Times, Sp,
            new Formula.Subscript(F.Id("C"), new Formula.Power(p, v)), Close, Sp, Times, Sp,
            new Formula.Subscript(F.Id("C"), new Formula.Power(q, a)));

    private static Formula Claim()
    {
        Formula p = F.Id("p"), q = F.Id("q"), u = F.Id("u"), v = F.Id("v"), a = F.Id("a");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var hypotheses = Seq(Call("Prime", p), Comma, Sp, Call("Prime", q), Comma, Sp,
            new Formula.Relation(p, FormulaRelationOperator.NotEqual, q), Comma, Sp,
            D(1), Sp, Le, Sp, u, Sp, Le, Sp, v, Comma, Sp, D(2), Sp, Le, Sp, v, Comma, Sp, D(1), Sp, Le, Sp, a);
        var group = GroupExpression(p, q, u, v, a);
        var equality = new Formula.Relation(Call("connectedDensity", group),
            FormulaRelationOperator.Equal, Call("closedDensity", p, q, u, v, a));
        var count = Call("card", Call("candidateIndices", p, q, u, v, a));
        var bound = Seq(D(2), Open, D(1), Plus, v, Open, v, Minus, D(1), Close,
            Open, a, Plus, D(1), Close, Close);
        return All("p", nat, All("q", nat, All("u", nat, All("v", nat, All("a", nat,
            Seq(Open, hypotheses, Close, Sp, Rightarrow, Sp, equality, Sp, Land, Sp,
                new Formula.Relation(count, FormulaRelationOperator.LessThanOrEqual, bound)))))));
    }
}
