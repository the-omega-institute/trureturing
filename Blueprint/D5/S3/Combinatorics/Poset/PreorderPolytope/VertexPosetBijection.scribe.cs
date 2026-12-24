using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.PreorderPolytope;

internal sealed class VertexPosetBijectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/PreorderPolytope/VertexPosetBijection";
    private const string Problem = "clarke-davis-higashitani-2026-remark-44";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/clarkedavishigashitani2026vertices");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Match two-row preorder polytope vertices with isomorphism classes of graded posets.",
            "external-open-problem-resolution"),
        H("Vertices and graded posets in Clarke–Davis–Higashitani Remark 4.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cdh-vertex-poset-inverse"),
                DeclarationHandle.Create(Module + ".vertexPoset_inverse"),
                H("The vertex and poset maps are inverse"),
                StatementSource.FromAuthor(InverseStatement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Here V(n) is the set of real extreme points of the preorder polytope on "
                        + "the coordinatewise product of the n-element and two-element chains. "
                        + "Its inequalities are coordinate nonnegativity and the bound |I| on "
                        + "the sum over every lower ideal I. P(n) consists of order-isomorphism "
                        + "classes of finite posets with a least element. Every saturated chain "
                        + "from the least element to a given point has the same length. There "
                        + "are two points at each positive rank through n+1, which is the largest "
                        + "rank. A maximal point can occur below rank n+1.")),
                    Paragraph(Text(
                        "Start with the sum of the inequality normals tight at a vertex. "
                        + "Sort its positive weights, take strict unions of principal ideals, "
                        + "and record the successive cardinality increments. Move upper-only "
                        + "steps before lower-only steps within each segment between diagonal "
                        + "steps. The increments distinguish the resulting canonical chains. "
                        + "One letter per column records a blank, an upper endpoint, a lower "
                        + "endpoint, both endpoints, or a diagonal step.")),
                    Paragraph(Text(
                        "A word is accepted from the symmetric state and must end there. "
                        + "A lower letter enters the asymmetric state, a blank preserves the "
                        + "state, and an upper or double endpoint returns to the symmetric "
                        + "state. Diagonal letters are allowed only in the symmetric state. "
                        + "The vertex-side Boolean state corresponds to the cover-side state "
                        + "by false for symmetric and true for asymmetric.")),
                    Paragraph(Text(
                        "In the cover path, digits 0, 1 and 2 from the symmetric state give "
                        + "blank, upper and double endpoint. Digit 3 opens an asymmetric "
                        + "run of digits 4 and 5. An empty run gives a diagonal letter. "
                        + "A nonempty run gives a lower letter, then blanks or lower letters "
                        + "for the nonfinal digits, and an upper or double endpoint for the "
                        + "last digit. The inverse recovers the run from its first lower letter "
                        + "through the first subsequent upper or double endpoint.")),
                    Paragraph(Text(
                        "The normalized cover tables realize the poset by transitive closure "
                        + "with the least element adjoined. An isomorphism changes only labels "
                        + "within each rank. Conversely, reading covers in any two labels per "
                        + "rank and normalizing gives the same path. Decode its column word to "
                        + "the row moves and use their ideal increments as vertex coordinates. "
                        + "At n=0 the empty word pairs the unique empty-grid vertex with the "
                        + "poset consisting of the least point and two incomparable covers."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Problem), ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("cdh-vertex-poset-equiv"),
                DeclarationHandle.Create(Module + ".vertexPosetEquiv"),
                H("The explicit bijection"),
                StatementSource.FromAuthor(TypeStatement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The equivalence has forward map vertexToPoset and inverse map "
                    + "posetToVertex, with the two identities above."))),
                DescribeRole.Definition))));

    private static Formula Apply(string function, params Formula[] args) =>
        new Formula.Apply(F.Id(function), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula InverseStatement()
    {
        var n = F.Id("n");
        var x = F.Id("x");
        var p = F.Id("p");
        var left = All("x", Apply("V", n),
            Equal(Apply("posetToVertex", Apply("vertexToPoset", x)), x));
        var right = All("p", Apply("P", n),
            Equal(Apply("vertexToPoset", Apply("posetToVertex", p)), p));
        return Disp(All("n", Naturals,
            new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.And,
                Seq(Open, right, Close))));
    }

    private static Formula TypeStatement()
    {
        var n = F.Id("n");
        return Disp(All("n", Naturals, Seq(Apply("V", n), Sp, Equiv, Sp, Apply("P", n))));
    }
}
