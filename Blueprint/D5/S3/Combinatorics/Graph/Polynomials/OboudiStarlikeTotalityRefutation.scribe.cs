using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class OboudiStarlikeTotalityRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeTotalityRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/oboudi2013starlikeorder");

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Par(Formula value) => Seq(Open, value, Close);

    private static Formula Conditions(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));

    private static Formula Statement()
    {
        Formula n = F.Id("n"), k = F.Id("k"), a = F.Id("a"), b = F.Id("b");
        Formula g = F.Id("G"), h = F.Id("H"), i = F.Id("i");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula indices = Call("Fin", k);
        Formula tuple = new Formula.TypeArrow(indices, nat);
        Formula graphs = Call("SimpleGraph", Call("Fin", n));
        Formula lowerA = All("i", indices,
            new Formula.Relation(Num(2), FormulaRelationOperator.LessThanOrEqual, Call("a", i)));
        Formula lowerB = All("i", indices,
            new Formula.Relation(Num(2), FormulaRelationOperator.LessThanOrEqual, Call("b", i)));
        Formula premises = Conditions(Call("Antitone", a), Call("Antitone", b), Par(lowerA), Par(lowerB),
            Call("IsTree", g), Call("IsTree", h), Equal(Call("maxDegree", g), k),
            Equal(Call("maxDegree", h), k), Call("HasEndpointArms", g, a), Call("HasEndpointArms", h, b));
        Formula comparable = new Formula.Logic(Call("GraphAtLeast", g, h), FormulaLogicOperator.Or,
            Call("GraphAtLeast", h, g));
        Formula implication = new Formula.Logic(Par(premises), FormulaLogicOperator.Implies, Par(comparable));
        Formula claim = All("n", nat, All("k", nat, All("a", tuple, All("b", tuple,
            All("G", graphs, All("H", graphs, implication))))));
        return Disp(new Formula.Not(Par(claim)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two fourteen-vertex starlike trees of maximum degree four are incomparable in Oboudi's weak order.",
        H("Refutation of Oboudi's fixed-order, fixed-degree totality guess"),
        Blocks(Describe.Lean(
            DescribeId.Create("oboudi-starlike-totality-result"),
            DeclarationHandle.Create(Gid + ".result"),
            H("The weak order is not total on every starlike family"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("The totality sentence immediately precedes Conjecture 3 in §6 of "
                    + "arXiv:1303.3222v1, printed p. 13. It asks for at least one weak comparison for "
                    + "each pair in a family of fixed order and maximum degree. Conjecture 3 "
                    + "separately characterizes strict comparison by lexicographic order.")),
                Paragraph(Text("Section 4 defines T(a) by deleting a degree-k center and obtaining paths "
                    + "on a(i) − 1 vertices. The family display in §6 indexes by the tuple sum. "
                    + "The formula above uses n for vertex order, which is the tuple sum minus k plus "
                    + "one. For fixed k, the two indices give the same families. The frozen module "
                    + "OboudiStarlikeOrderRefutation supplies ArmVertex, HasArms and independencePolynomial. "
                    + "HasEndpointArms uses one labeling, requires center adjacency exactly at path position zero, "
                    + "and records the induced adjacency of the remaining paths. "
                    + "The two tuples are weakly decreasing with all entries at least two.")),
                Paragraph(Text("GraphAtLeast(G, H) is the weak order of §3. It requires the independence "
                    + "polynomial of G to be at most that of H throughout the closed interval from "
                    + "the greatest real root of G's polynomial to zero, as in the interval clause "
                    + "of the frozen GraphGreater definition. The coefficient of degree "
                    + "r counts independent vertex subsets of size r.")),
                Paragraph(Text("Let A and B have tuples (8, 3, 3, 3) and (5, 5, 5, 2). Their independence "
                    + "polynomials are obtained by splitting on whether the center belongs to the "
                    + "independent set and multiplying the contributions from the remaining paths. "
                    + "Each polynomial is negative at −1/4 and strictly positive for x ≥ −2/9, "
                    + "placing both greatest real roots in (−1/4, −2/9). The polynomial of B minus "
                    + "that of A is −320/4782969 at −2/9 and 9/78125 at −1/5. These points refute "
                    + "GraphAtLeast(A, B) and GraphAtLeast(B, A), respectively."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("oboudi-2013-starlike-tree-totality"),
                ResolutionKind.Refuted)))));
}
