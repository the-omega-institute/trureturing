using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Conductance;

internal sealed class UpperIntervalDocument : IScribeDocumentDefinition
{
    private const string Theorem =
        "D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/bassan2026conductance");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conductance of a finite simple graph with at least two vertices and without isolated vertices avoids the open interval from 5/7 to 3/4.",
        H("The upper conductance interval in Question 1.7"),
        Blocks(Describe.Lean(
            DescribeId.Create("conductance-upper-interval-exclusion"),
            DeclarationHandle.Create(Theorem),
            H("Exclusion of the open interval"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(
                "Michal Bassan, Dániel G. Simon, Fiona Skerman, and Sam Spiro ask about two intervals in §1, Question 1.7, p. 4 of arXiv:2612.13221v1. This theorem treats the upper interval (5/7, 3/4). The lower interval (2/3, 5/7) is outside its scope. The finite simple graph has at least two vertices, and each degree is positive. A nontrivial split has two nonempty sides, and its rational conductance divides the number of edges crossing the split by the smaller degree sum. The cut S is required to attain the minimum over all such splits, which exist by the cardinality condition. Disconnected graphs are included and have conductance zero. A good cut bounds the minimum by 5/7. In the remaining cases the graph is a star, a triangle, or a complete graph on five vertices, with respective minima 1, 1, and 3/4."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("bassan2026-conductance-upper-interval"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var cut = F.Id("S");
        var other = F.Id("T");
        var cutType = Call("Finset", vertex);
        var value = Call("rationalConductance", graph, cut);

        var lower = Lt(new Formula.Fraction(D(5), D(7)), value);
        var upper = Lt(value, new Formula.Fraction(D(3), D(4)));
        var minimum = All("T", cutType, Imp(Call("NontrivialSplit", other),
            Le(value, Call("rationalConductance", graph, other))));
        var split = Call("NontrivialSplit", cut);
        var body = And(split, And(Par(minimum), And(lower, upper)));
        var existential = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("S"), cutType, body);
        var conclusion = new Formula.Not(Par(existential));
        var degree = new Formula.Apply(Member(graph, "degree"), [F.Id("v")]);
        var positiveDegrees = All("v", vertex, Lt(D(0), degree));
        var card = new Formula.Apply(Member(Name("Fintype"), "card"), [vertex]);
        var proof = Imp(positiveDegrees, Imp(Le(D(2), card), conclusion));

        return All("V", F.Id("Type"),
            Instance(Call("Fintype", vertex), Instance(Call("DecidableEq", vertex),
                All("G", Call("SimpleGraph", vertex),
                    Instance(Call("DecidableRel", Member(graph, "Adj")), proof)))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Name(name), [.. arguments]);

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Member(Formula owner, string member) => Seq(owner, Dot, Name(member));

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Sp, body);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(Par(premise), FormulaLogicOperator.Implies, Par(conclusion));

    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
