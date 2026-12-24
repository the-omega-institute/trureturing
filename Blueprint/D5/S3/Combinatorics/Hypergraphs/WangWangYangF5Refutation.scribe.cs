using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class WangWangYangF5RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/wangwangyang2026generalizedtriangle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-color maximum at fixed support gives a five-vertex counterexample to Wang, Wang, and Yang's bound.",
        H("The fixed-support maximum for two F5-free color layers"),
        Blocks(
            Node("copy", "Copies of F5 in exactly two colors", "HasTwoColoredF5",
                "For all natural numbers n and p, let H assign a 3-uniform hypergraph on Fin n to each color in Fin p. "
                + "HasTwoColoredF5(H) holds if and only if there are an injective map f from Fin 5 to Fin n and colors i, j and k in Fin p "
                + "whose set has cardinality two. The map must send the triples 012, 013 and 234 to edges of layers i, j and k, respectively. "
                + "Each triple denotes the set of its three vertices. The same triple can occur in different layers.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("unused", "Edges unused by support copies", "unusedEdges",
                "For every natural number n, every 3-uniform hypergraph U on Fin n and every finite vertex set e in Fin n, "
                + "e belongs to unusedEdges(U) if and only if e is an edge of U and there is no injective map from Fin 5 to Fin n "
                + "that sends all three pattern triples to edges of U with e equal to one of the three image edges.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("maximum", "Exact maximum for a fixed support", "fixedSupportMaximum",
                "For every natural number n and every 3-uniform hypergraph U on Fin n, including the empty support, "
                + "the set of feasible totals consists of the natural numbers m for which there are two 3-uniform layers on Fin n "
                + "whose edge sets have union equal to the edge set of U, whose colored sum has no exactly-two-color F5, "
                + "and whose edge counts sum to m. The number of edges of U plus the number of unused edges of U "
                + "is a feasible total and is at least every feasible total. These are the two clauses of IsGreatest. "
                + "If a support copy has a doubled edge, choose available colors on its other two edges. "
                + "If those colors agree, choose the opposite color on the doubled edge. Otherwise choose either color there. "
                + "The resulting exactly-two-color copy forces the overlap to lie among the unused edges. "
                + "The total is the cardinality of the union plus that of the overlap. "
                + "The pair with all of U in layer 0 and just the unused edges in layer 1 attains the bound. "
                + "Every exactly-two-color copy would have to use a layer 1 edge in a support copy, contradicting its unusedness.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            new DocumentBlock.Section(H("The published conjecture"), Blocks(
                Paragraph(Text(
                    "Wang, Wang, and Yang's Conjecture 23 in Section 5, page 22 of the journal article is Conjecture 5.2 in arXiv v2. "
                    + "It asserts the bound below for every positive natural number n, every natural number p at least two "
                    + "and every family of p layers of triples on the same n vertices whose colored sum contains no exactly-two-color F5. "
                    + "Here H_i is the edge set in layer i, so the sum counts each triple once per layer containing it. "
                    + "The first term in the maximum is the binomial coefficient n choose 3.")),
                new DocumentBlock.DisplayFormula(Disp(ConjectureBound())))),
            new DocumentBlock.Section(H("The repeated star refutes the conjecture"), Blocks(
                Paragraph(Text("Set n to 5 and p to 2. Take U to be the six triples 012, 013, 014, 023, 024, and 034 on vertices 0 through 4. Every vertex occurs. An embedded F5 would have three image edges containing 0. Injectivity would give 0 a single preimage in all three pattern edges. The first two pattern edges intersect in the pair 0, 1, which is disjoint from the third edge 2, 3, 4. Thus every edge of U is unused.")),
                Paragraph(Text("The fixed-support theorem supplies a feasible attaining pair with both layers equal to U. Its total is 6 + 6 = 12. The binomial term is 10 and the floor-product term is 2 × 1 × 2 × 2 = 8. This violates the proposed bound of 10 under the conjecture's hypotheses. For p = 2 and n at least six, the sharp total is n choose 3 by two_layer_maximum in WangWangYangF5TwoLayerMaximum. The large-order bound for p at least three remains open.")))))));

    private static DocumentBlock Node(string id, string title, string declaration,
        string prose, DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("wang-wang-yang-f5-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(prose))), role);

    private static Formula FloorThird(Formula value) => new Formula.Floor(new Formula.Fraction(value, D(3)));

    private static Formula ConjectureBound()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var i = F.Id("i");
        var layer = new Formula.Subscript(F.Id("H"), i);
        var total = Seq(Sum, Underscore, Grp(i, Eq, D(1)), Caret, Grp(p), Sp, new Formula.Absolute(layer));
        var binomial = Seq(Mathrm, Grp(F.Id("choose")), Open, n, Comma, Sp, D(3), Close);
        var product = Seq(p, Sp, Times, Sp, FloorThird(n), Sp, Times, Sp,
            FloorThird(new Formula.Binary(n, FormulaBinaryOperator.Add, D(1))), Sp, Times, Sp,
            FloorThird(new Formula.Binary(n, FormulaBinaryOperator.Add, D(2))));
        return Seq(total, Sp, Leq, Sp, Max, Left, Open, binomial, Comma, Sp, product, Right, Close);
    }
}
