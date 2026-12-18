using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class GarridoRomanDominationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/garrido2025upcolordomination");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Roman domination bounds up-color domination on trees. For natural numbers a and b with 2 ≤ a and 2 ≤ b, a finite simple graph has up-color and Roman minima (a, b) exactly when b ≤ 2a.",
        H("Up-color domination and Roman domination"),
        Blocks(
            Paragraph(Text("Garrido-Vizuete, Guevara, Márquez and Robles ask the tree question in Problem 5.6 of arXiv:2502.07248v1, Section 5, printed and PDF page 22. The immediately following paragraph begins “Additionally” and asks for pairs of minima on finite simple graphs. The graph convention in Section 1 permits disconnected graphs. Sections 1–2 define the up-color minima. Section 4, p. 11, gives the Roman definition and the clique values. [Numbered tree question](https://arxiv.org/html/2502.07248v1#S5.Thmtheorem6) · [Adjacent pairs paragraph](https://arxiv.org/html/2502.07248v1#S5.p7.1)")),
            Describe.Lean(DescribeId.Create("up-color-weight"), DeclarationHandle.Create(Owner + "upColorWeight"),
                H("Minimum up-color domination weight"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("A proper coloring assigns nonnegative integers to a finite simple undirected graph. A feasible set contains positive-labeled vertices. Every outside vertex has a neighbor in the set with strictly greater label. The weight is the sum of colors in the set.")),
                    Paragraph(Text("The paper first minimizes over feasible sets for a fixed coloring and then over proper colorings. The Lean definition takes the infimum over all feasible pairs. Distinct positive colors and the entire vertex set supply a feasible pair, so this natural-number infimum is attained."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("roman-domination-number"), DeclarationHandle.Create(Owner + "romanNumber"),
                H("Roman domination number"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A Roman labeling takes values zero, one or two and every zero has a neighbor labeled two. The Roman number minimizes the sum over all vertices. The all-ones labeling makes the set of costs nonempty."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("garrido-roman-tree-bound"),
                DeclarationHandle.Create(Owner + "problem_5_6"), H("Problem 5.6 on trees"),
                StatementSource.FromAuthor(Disp(TreeBound())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In a connected graph with at least two vertices, a Roman optimum can be chosen with a label two. If an optimum has no two, it is all ones. Changing the endpoints of an edge to two and zero preserves the cost and gives the sole zero a two-neighbor.")),
                    Paragraph(Text("GPT Pro supplied the bipartite construction. Orient the bipartition A, B so that A contains a Roman-two vertex. Color A with one, Roman-twos in B with two, and the rest of B with zero. All edges cross the partition, so this is proper. Select every Roman-two vertex, every Roman-one vertex in A, and one neighbor in A for each Roman-one vertex in B. These neighbors exist by connectedness and the presence of at least two vertices.")),
                    Paragraph(Text("An omitted vertex in A has Roman label zero and sees a selected two in B. An omitted zero in B sees a selected Roman-two vertex in A, whose color is one. An omitted Roman-one vertex in B sees its chosen neighbor of color one. Every selected vertex has positive color.")),
                    Paragraph(Text("The cost is the number of distinct selected vertices in A plus twice the number of Roman-twos in B. The chosen neighbors contribute at most the number of Roman-ones in B, even when choices overlap. The construction thus saves one unit per Roman-two vertex in A compared with the Roman optimum. This proves the strict bound on finite nontrivial connected bipartite graphs.")),
                    Paragraph(Text("On a singleton, both minima are one. The sole vertex must have positive Roman label and must also be selected with positive color. A finite tree is connected and bipartite, so the strict case and the singleton case give the displayed inequality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("garrido-2025-up-color-domination-problem-5-6"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("garrido-roman-graph-pairs"),
                DeclarationHandle.Create(Owner + "graph_pairs_iff"), H("Realizable pairs in the adjacent paragraph for a, b ≥ 2"),
                StatementSource.FromAuthor(Disp(GraphPairs())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The standard Roman construction labels an ordinary dominating set by twos and its complement by zeros. An up-color dominating set is an ordinary dominating set and each selected color is at least one. Together these facts bound the Roman minimum by twice the up-color minimum.")),
                    Paragraph(Text("Both minima add over disjoint unions. Restricting a witness to each summand preserves feasibility because every edge stays in its summand. Conversely, witnesses on the summands combine and their costs add.")),
                    Paragraph(Text("Garrido and coauthors give the minima q and two for a complete graph of order q + 1 with q at least one on p. 11. Its colors are distinct and its largest color is at least q. The maximal-color vertex must be selected, and colors zero through q attain cost q by selecting only that vertex. A Roman labeling of weight below two cannot cover a graph with at least two vertices, and one vertex labeled two covers the clique.")),
                    Paragraph(Text("For natural numbers a and b with 2 ≤ a, 2 ≤ b, and b ≤ 2a, the Lean proof combines these components to attain both minima on a single graph. For even b = 2t, the bound gives t ≤ a. Use one clique of order a − t + 2 and t − 1 copies of the two-vertex clique. The component costs sum to a and 2t. For odd b = 2t + 1 the bound gives t ≤ a − 1. Use an even witness for a − 1 and 2t and add one isolated vertex, increasing each minimum by one."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("garrido-2025-up-color-roman-graph-pairs"),
                    ResolutionKind.Proved))),
        anchors: [Anchor.ParseCanonical("lit/garrido2025upcolordomination")]));

    private static Formula TreeBound() =>
        Seq(Forall, Sp, X("T"), Sp, InMacro, Sp, Name("FiniteTrees"), Comma, Sp,
            Le(Call("upColorWeight", X("T")), Call("romanNumber", X("T"))));

    private static Formula GraphPairs()
    {
        Formula a = X("a"), b = X("b"), graph = X("G");
        Formula minima = Logic(
            Eq(Call("upColorWeight", graph), a), FormulaLogicOperator.And,
            Eq(Call("romanNumber", graph), b));
        Formula witness = Seq(Exists, Sp, graph, Sp, InMacro, Sp, Name("FiniteSimpleGraphs"),
            Comma, Sp, minima);
        Formula range = Logic(Le(D(2), a), FormulaLogicOperator.And, Le(D(2), b));
        Formula bound = Le(b, Seq(D(2), Sp, Cdot, Sp, a));
        return Seq(Forall, Sp, a, Comma, Sp, b, Sp, InMacro, Sp, Mathbb, Grp(X("N")), Comma, Sp,
            Logic(range, FormulaLogicOperator.Implies, Logic(witness, FormulaLogicOperator.Iff, bound)));
    }

    private static Formula X(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Call(string name, Formula argument) => new Formula.Apply(Name(name), [argument]);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), op, Seq(Open, b, Close));
}
