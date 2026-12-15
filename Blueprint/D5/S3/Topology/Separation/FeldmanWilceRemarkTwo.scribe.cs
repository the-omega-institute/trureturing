using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Separation;

internal sealed class FeldmanWilceRemarkTwoDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Separation/FeldmanWilceRemarkTwo.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/feldmanwilce2026compactnesscliques");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The lower-set topology on the naturals refutes the necessity of omega-limit-point compactness for finite cliques.",
        H("Finite cliques and omega-limit-point compactness in Feldman–Wilce Remark 2"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-clique-property"),
                DeclarationHandle.Create(Owner + "FiniteCliqueProperty"),
                H("The finite clique property"),
                StatementSource.FromAuthor(Disp(FiniteCliqueProperty())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The quantifier ranges over all binary relations on X. A relation must be symmetric, irreflexive and closed as a subset of the entire product X times X, including its diagonal. Every subset A of X whose distinct points are pairwise related must be finite."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("omega-limit-point"),
                DeclarationHandle.Create(Owner + "IsOmegaLimitPoint"),
                H("Omega-limit points"),
                StatementSource.FromAuthor(Disp(OmegaLimitPoint())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Every neighborhood of x in the topology t meets A in infinitely many points. Using all neighborhoods gives the same condition as using open neighborhoods, since each neighborhood contains an open one and infinitude is preserved under supersets."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("omega-limit-point-compactness"),
                DeclarationHandle.Create(Owner + "OmegaLimitPointCompact"),
                H("Omega-limit-point compactness"),
                StatementSource.FromAuthor(Disp(OmegaLimitPointCompactness())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Every infinite subset A of X has an omega-limit point x in the ambient space X. The point may lie outside A."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("remark-two-first-question"),
                DeclarationHandle.Create(Owner + "OmegaLimitPointCompactNecessaryQuestion"),
                H("The necessity question in Remark 2"),
                StatementSource.FromAuthor(Disp(NecessityQuestion())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The first question of Remark 2 asks whether the finite clique property implies omega-limit-point compactness for arbitrary spaces. At each universe level u the proposition quantifies over all carriers in Type u and all topologies on each carrier, with no separation hypothesis."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("remark-two-necessity-refutation"),
                DeclarationHandle.Create(Owner + "not_finiteCliqueProperty_imp_omegaLimitPointCompact"),
                H("The finite clique property does not imply omega-limit-point compactness"),
                StatementSource.FromAuthor(Disp(new Formula.Not(QuestionAt(D(0))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use the natural numbers with the lower-set topology. The initial segment through n is a finite open neighborhood of n. It excludes n as an omega-limit point of the infinite whole space. Distinct natural numbers are separated by the initial segment through the smaller number, so the space is T0. The points zero and one are distinct with zero specializing to one, which rules out T1.")),
                    Paragraph(Text(
                        "If a relation closed in the product contains (i,j), it contains the closure of that singleton. Each coordinate specializes to k, the maximum of i and j, so the diagonal point (k,k) lies in that closure. Irreflexivity forbids (k,k), forcing the relation to be empty. Its cliques therefore have at most one point. This space lies in Type 0 and refutes the universal implication there."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("feldman-wilce-remark-two-omega-limit-point-compactness"),
                    ResolutionKind.Refuted)))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(V(name), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula SpaceAt(Formula level, Formula body) =>
        All("X", Seq(V("Type"), Underscore, Grp(level)),
            All("t", Call("TopologicalSpace", V("X")), body));
    private static Formula InUniverse(Formula body) => All("u", V("UniverseLevel"), body);
    private static Formula QuestionAt(Formula level) =>
        Seq(V("OmegaLimitPointCompactNecessaryQuestion"), Caret, Grp(level));

    private static Formula FiniteCliqueProperty()
    {
        var x = V("X");
        var t = V("t");
        var r = V("R");
        var a = V("A");
        var p = V("p");
        var relationType = new Formula.TypeArrow(x, new Formula.TypeArrow(x, V("Prop")));
        var relationPairs = Seq(OpenBrace, p, Colon, Sp, x, Sp, Times, Sp, x, Sp, Mid, Sp,
            Call("R", Seq(p, Dot, D(1)), Seq(p, Dot, D(2))), CloseBrace);
        var irreflexive = All("y", x, new Formula.Not(Call("R", V("y"), V("y"))));
        var cliques = All("A", Call("Set", x), Imp(Call("Pairwise", a, r), Call("Finite", a)));
        var property = All("R", relationType,
            Imp(Call("Symm", r), Imp(irreflexive, Imp(Call("IsClosed", t, relationPairs), cliques))));
        return InUniverse(SpaceAt(V("u"), Equivalent(Call("FiniteCliqueProperty", x, t), property)));
    }

    private static Formula OmegaLimitPoint()
    {
        var x = V("x");
        var a = V("A");
        var t = V("t");
        var u = V("U");
        var sets = Call("Set", V("X"));
        var neighborhood = new Formula.Relation(u, FormulaRelationOperator.MemberOf, Call("nhds", t, x));
        var test = All("U", sets, Imp(neighborhood, Call("Infinite", Call("inter", u, a))));
        return InUniverse(SpaceAt(V("u"), All("x", V("X"), All("A", sets,
            Equivalent(Call("IsOmegaLimitPoint", t, x, a), test)))));
    }

    private static Formula OmegaLimitPointCompactness()
    {
        var x = V("X");
        var t = V("t");
        var a = V("A");
        var limitPoint = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"), x,
            Call("IsOmegaLimitPoint", t, V("x"), a));
        var test = All("A", Call("Set", x), Imp(Call("Infinite", a), limitPoint));
        return InUniverse(SpaceAt(V("u"), Equivalent(Call("OmegaLimitPointCompact", x, t), test)));
    }

    private static Formula NecessityQuestion()
    {
        var x = V("X");
        var t = V("t");
        var u = V("u");
        var implication = Imp(Call("FiniteCliqueProperty", x, t), Call("OmegaLimitPointCompact", x, t));
        return InUniverse(Equivalent(QuestionAt(u), SpaceAt(u, implication)));
    }
}
