using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eulerian;

internal sealed class CirculantArborescenceRatioRefutationDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gilman2026arborescences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-neighbor circulant fails to maximize the ratio of rooted arborescence counts.",
        H("Gilman's circulant arborescence ratio question"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gilman-circulant-ratio-claim"),
                DeclarationHandle.Create(Module + ".extremaClaim"),
                H("Question 4.5"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Does this maximize maxarb(H)/minarb(H) as a function of the number of vertices? "
                    + "Here the simple circulant with steps ±1, ±2 and ±3 is the candidate maximizer. "
                    + "For every n at least seven, the claim compares it "
                    + "with each connected simple graph G on Fin n whose vertex degrees are even. "
                    + "The family O(G) consists of every balanced assignment of one direction "
                    + "to each edge. In a connected graph these assignments are strongly connected. "
                    + "An Euler tour supplies an orientation for each eligible G. Let R(G) be the "
                    + "maximum count divided by the minimum count in that finite inhabited "
                    + "family, with the trees directed toward vertex zero. The paper's fixed-root "
                    + "counts agree between roots for Eulerian orientations. "
                    + "[Question 4.5](https://arxiv.org/html/2612.00800v1#S4.Thmthm5)"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("gilman-circulant-ratio-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("The ratio comparison fails at order 24"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("extremaClaim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take a cycle of twelve junctions, retaining each direct bond and adding "
                        + "a second route through a private midpoint on each bond. The junction "
                        + "degrees are four and the midpoint degrees are two. Both routes forward "
                        + "give 2048 trees and reversing just the midpoint routes gives 12.")),
                    Paragraph(Text(
                        "For each orientation of the order-24 circulant, choosing a parent for "
                        + "each nonroot bounds the count by 3²³. Twice the symmetric part of its "
                        + "grounded out-Laplacian is the grounded undirected Laplacian. Its "
                        + "incidence Gram factor and the Ostrowski–Taussky inequality give the "
                        + "lower bound 5284358088818688 ≤ 2²³ times the rooted count. Three "
                        + "triangular integer certificates compute the undirected cofactor "
                        + "and the two competing rooted counts.")),
                    Paragraph(Text(
                        "The competitor's ratio is at least 512/3, strictly above the circulant's "
                        + "upper bound 9565938/64009. Every root-zero count used for the extrema "
                        + "is positive. The maxima and minima are attained on the finite families, "
                        + "so cross multiplication preserves the strict comparison."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gilman-circulant-arborescence-ratio"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var n = F.Id("n");
        var g = F.Id("G");
        var v = F.Id("v");
        var graph = Call("SimpleGraph", Call("Fin", n));
        var parity = Bind(FormulaQuantifier.ForAll, "v", Call("Fin", n),
            Call("Even", Call("degree", g, v)));
        var eligible = And(Le(D(7), n), And(Call("Connected", g), parity));
        var ratios = Le(Call("R", g), Call("R", Call("C", n)));
        var body = Implies(eligible, Implies(Call("Nonempty", Call("O", g)), ratios));
        return Disp(new Formula.Logic(F.Id("extremaClaim"), FormulaLogicOperator.Iff,
            Bind(FormulaQuantifier.ForAll, "n", Seq(Mathbb, Grp(F.Id("N"))),
                Bind(FormulaQuantifier.ForAll, "G", graph, body))));
    }

    private static Formula Bind(FormulaQuantifier kind, string name, Formula domain, Formula body) =>
        new Formula.BindMany(kind, [new Formula.BoundVariable(FormulaIdentifier.Create(name), domain)], body);

    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);

    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);

    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
