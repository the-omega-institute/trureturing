using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class GarridoUpColorDominationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/garrido2025upcolordomination");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A 28-vertex tree has chromatic number two and requires four colors at minimum up-color domination weight eleven.",
        H("Up-color domination with four necessary colors"),
        Blocks(
            Describe.Lean(DescribeId.Create("garrido-up-color-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Garrido and coauthors' Problem 5.4"),
                StatementSource.FromAuthor(Disp(Question())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The vertex type is finite and the graph is simple and undirected. A coloring is proper and uses nonnegative integer labels. The number of colors is the cardinality of its image.")),
                    Paragraph(Text("A set is feasible for a coloring if every selected vertex has positive color and every unselected vertex has an adjacent selected vertex of strictly higher color. The weight is the sum of the labels of the selected vertices. The coloring and both feasibility comparisons use the same graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("garrido-up-color-refutation"),
                DeclarationHandle.Create(Prefix + "problem_5_4_false"), H("The four-color obstruction"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Named("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Join two centers by an edge. Attach three tips and four private leaves to each center. Attach two private leaves to each tip. This gives a 28-vertex tree. The tree has a proper two-coloring and its center edge forces chromatic number two.")),
                    Paragraph(Text("Each center or tip and its private leaves form a block of weight at least one. Omitting a center costs at least four in its block. At total weight at most eleven, the other center and its tips would all have color one, contradicting properness. Giving a center color one forces its four neighboring blocks to cost at least two, which raises the total to at least twelve.")),
                    Paragraph(Text("At weight at most eleven both centers are selected and have distinct labels at least two. The resulting lower bound is eleven. Selecting the eight nonleaves with center labels two and three, tip labels one, and leaf labels zero attains it.")),
                    Paragraph(Text("Equality fixes the center labels to two and three in either order and the tip labels to one. All leaves lie outside the set. A tip leaf has label zero and each center leaf has a smaller label than its center. Every optimal coloring therefore uses exactly the labels zero, one, two, and three."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("garrido-2025-up-color-domination-problem-5-4"),
                    ResolutionKind.Refuted)))));

    private static Formula Question()
    {
        Formula vertex = F.Id("V"), graph = F.Id("G"), coloring = F.Id("c"), set = F.Id("D");
        Formula otherColoring = F.Id("f"), otherSet = F.Id("S");
        Formula coloringType = App("Coloring", graph, Seq(Mathbb, Grp(F.Id("N"))));
        Formula subsetType = App("Finset", vertex);
        Formula feasible = App("UpDominates", graph, coloring, set);
        Formula otherFeasible = App("UpDominates", graph, otherColoring, otherSet);
        Formula weight = App("weight", graph, coloring, set);
        Formula otherWeight = App("weight", graph, otherColoring, otherSet);
        Formula optimal = Bind(Forall, otherColoring, coloringType,
            Bind(Forall, otherSet, subsetType, Logic(otherFeasible, FormulaLogicOperator.Implies,
                Seq(weight, Sp, Leq, Sp, otherWeight))));
        Formula optimalColoring = Bind(Exists, set, subsetType,
            Logic(feasible, FormulaLogicOperator.And, optimal));
        Formula colorCount = Seq(Lvert, Sp, App("colorsUsed", coloring), Sp, Rvert);
        Formula bound = Seq(colorCount, Sp, Lt, Sp, D(2), Sp, Cdot, Sp, App("chromaticNumber", graph));
        Formula question = Bind(Forall, vertex, Named("Type"),
            Seq(OpenBracket, App("Fintype", vertex), CloseBracket, Sp,
                Bind(Forall, graph, App("SimpleGraph", vertex),
                    Bind(Exists, coloring, coloringType,
                        Logic(optimalColoring, FormulaLogicOperator.And, bound)))));
        return Logic(Named("claim"), FormulaLogicOperator.Iff, question);
    }

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula App(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);

    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Open, name, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), op, Seq(Open, right, Close));
}
