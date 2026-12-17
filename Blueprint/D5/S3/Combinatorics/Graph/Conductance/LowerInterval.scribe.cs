using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Conductance;

internal sealed class LowerIntervalDocument : IScribeDocumentDefinition
{
    private const string Theorem =
        "D5/S3/Combinatorics/Graph/Conductance/LowerInterval.no_attained_rational_min_in_open_gap";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/bassan2026conductance");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conductance of a finite simple graph with at least two vertices and without isolated vertices avoids the open interval from 2/3 to 5/7.",
        H("The lower conductance interval in Question 1.7"),
        Blocks(Describe.Lean(
            DescribeId.Create("conductance-lower-interval-exclusion"),
            DeclarationHandle.Create(Theorem),
            H("Exclusion of the open interval"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "Michal Bassan, Dániel G. Simon, Fiona Skerman, and Sam Spiro ask about two intervals "
                    + "in §1, Question 1.7, p. 4 of arXiv:2612.13221v1. This theorem treats the lower "
                    + "interval (2/3, 5/7). A nontrivial split has two nonempty sides. Its rational "
                    + "conductance is the number of crossing edges divided by the smaller degree sum. "
                    + "The cut S must attain the minimum over all nontrivial splits. At least two vertices "
                    + "ensure such splits exist, and positive degrees ensure positive denominators.")),
                Paragraph(DefinitionDsl.Text(
                    "A connected component gives a zero cut in a disconnected graph. For connected graphs, "
                    + "the proof lifts cuts from the graph obtained by deleting a leaf and handles stars "
                    + "and the exceptional cores separately. At minimum degree at least two, the absence "
                    + "of a cut of conductance at most 2/3 gives a density bound from an ordering with "
                    + "connected prefixes and suffixes at the half-volume pivot.")),
                Paragraph(DefinitionDsl.Text(
                    "Weighted rounding starts from labels of one half, preserves the half-volume constraint "
                    + "during pair rounding, and uses the variance of the remaining fractional labels to "
                    + "bound the cost of producing a cut. It gives a cut of conductance at most 2/3 when "
                    + "twice the edge count is at least four times the maximum degree plus three times "
                    + "one less than the clique number. When that inequality fails at order at least seven, "
                    + "the density bound gives a finite range of degree profiles. The certificate groups "
                    + "vertices by clique membership and adjacency to a maximum-degree vertex, and "
                    + "the graph correspondence turns the certified prefixes into a cut.")),
                Paragraph(DefinitionDsl.Text(
                    "The remaining graphs are stars, triangles, five-cliques with one edge removed, "
                    + "and five-cliques. Their respective minima are 1, 1, 5/7, and 3/4."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("bassan2026-conductance-lower-interval"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var cut = F.Id("S");
        var other = F.Id("T");
        var cutType = Call("Finset", vertex);
        var value = Call("rationalConductance", graph, cut);

        var lower = Lt(new Formula.Fraction(D(2), D(3)), value);
        var upper = Lt(value, new Formula.Fraction(D(5), D(7)));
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
