using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class DDMOGSparsest11Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/aceskalortrippergerwilcher2026minimality");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum arc count of a connected DDMOG on eleven vertices is 18.",
        H("Minimum arc count of a connected DDMOG at order 11"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ddmog-connected-minimum-order-11"),
                DeclarationHandle.Create(Prefix + "connectedArcCounts11_isLeast"),
                H("The connected minimum at order 11 is 18"),
                StatementSource.FromAuthor(Disp(Minimum())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks for "
                        + "the connected minimum arc count by order and when it differs from MS(n). "
                        + "Definition 1.13 takes MS(n) over DDMOGs with no isolated vertices. Theorem "
                        + "1.14 and Table 2 give MS(11) = 17. The authors report finding no connected "
                        + "example attaining that value at order 11. The connected minimum of 18 "
                        + "exceeds the published value by one.")),
                    Paragraph(Text("The underlying simple graph U(D) is Digraph.toSimpleGraphInclusive. "
                        + "Asymmetry excludes loops and opposite arcs. In Definitions 1.1 and 1.2, "
                        + "the labeling is a bijection onto 1 through 11 and gives every vertex the "
                        + "same incoming label sum minus outgoing label sum. Multiplying each weight "
                        + "by its vertex label and summing cancels the endpoint products arc by arc. "
                        + "The label sum is positive, so the common weight is zero.")),
                    Paragraph(Text("Connectedness gives positive degree at each vertex. The order-24 "
                        + "degree-sum bound gives 33 at most twice the arc count. Any example with "
                        + "fewer than 18 arcs thus has 17. The pointwise degree bound gives at least "
                        + "three at every vertex, and handshaking gives degree sum 34. Exactly one "
                        + "vertex has degree four and the other ten have degree three.")),
                    Paragraph(Text("Use the consecutive labels as vertex names. In row v, column u "
                        + "has sign +1 for u to v, -1 for v to u, and 0 for no arc. The diagonal is "
                        + "zero and the matrix is skew-symmetric. The number of nonzero entries is "
                        + "four at the exceptional vertex and three elsewhere. The sum of each row's "
                        + "entries multiplied by their column labels is zero. Nonzero entries "
                        + "recover the underlying adjacency relation.")),
                    Paragraph(Text("Completeness ensures that every assignment satisfying these "
                        + "conditions is included. For the degree-four labels 1 through 11, the "
                        + "kernel-checked counts are 0, 28, 0, 20, 0, 20, 0, 20, 0, 16, 0. Each of "
                        + "the 104 assignments has a proper set containing label 1 and closed "
                        + "under nonzero entries. Pull the set back along the labeling. Underlying "
                        + "adjacency preserves membership, so induction along a walk from label 1 "
                        + "keeps every vertex in the set. Connectedness would give a walk to an "
                        + "omitted label, a contradiction.")),
                    Paragraph(Text("For attainment, index the vertices by Fin(11) and label index i "
                        + "by i + 1. Each pair below lists the tail and head in label coordinates.")),
                    Paragraph(Text("(1,2), (1,3), (2,10), (2,11), (3,10), (4,2), (4,6), (5,1), "
                        + "(5,9), (6,11), (7,2), (7,6), (8,4), (8,7), (9,2), (9,3), (10,5), (11,8).")),
                    Paragraph(Text("The 18 arcs are distinct and have no loops or opposites. In "
                        + "label order the incoming and outgoing sums both equal 5, 21, 10, 8, 10, "
                        + "11, 8, 11, 5, 5, 8. The underlying spanning tree is rooted at label 1. "
                        + "Each of the following edges adds its second vertex to the reached set.")),
                    Paragraph(Text("(1,2), (1,3), (1,5), (2,4), (2,7), (2,9), (2,10), (2,11), "
                        + "(4,6), (4,8). This proves attainment at 18. The exclusion of all "
                        + "smaller counts gives leastness."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("aceska-lort-ripperger-wilcher-ddmog-order-11"),
                    ResolutionKind.Proved)))));

    private static Formula Minimum()
    {
        var v = Call("Fin", D(1, 1));
        var graph = F.Id("D");
        var count = F.Id("m");
        var condition = Some("D", Call("Digraph", v),
            Some("f", new Formula.TypeArrow(v, F.Id("Int")),
                And(Call("Asymm", Call("Adj", graph)),
                    And(Call("Connected", Call("U", graph)),
                        And(Call("IsDDMLabeling", graph, F.Id("f")),
                            Equal(Call("edgeCount", graph), count))))));
        var counts = Seq(OpenBrace, count, Sp, Colon, Sp, F.Id("Nat"), Sp, Bar, Sp, condition, CloseBrace);
        return Call("IsLeast", counts, D(1, 8));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
}
