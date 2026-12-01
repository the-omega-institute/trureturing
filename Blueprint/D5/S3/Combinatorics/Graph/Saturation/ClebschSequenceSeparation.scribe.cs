using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Saturation;

internal sealed class ClebschSequenceSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.";
    private const string Problem = "luczak-polcyn-reiher-conjecture-5-3";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/luczak2024strongbrandtthomasse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sixteen-vertex Clebsch graph is maximal triangle-free and satisfies D3 but fails D4.",
        H("A finite separation for the Brandt–Thomassé sequence conditions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sequence-property"),
                DeclarationHandle.Create(Prefix + "HasD"),
                H("The sequence property"),
                StatementSource.FromAuthor(PropertyFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Definition 1.1 on page 3 quantifies over every sequence of 3m vertices "
                    + "for each positive m at most k. Repeated vertices are allowed. "
                    + "The cardinality counts positions, so each occurrence of a neighbor contributes one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("clebsch-sequence-separation"),
                DeclarationHandle.Create(Prefix + "luczak_polcyn_reiher_conjecture_5_3"),
                H("Łuczak–Polcyn–Reiher Conjecture 5.3"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On Fin 16, two vertices are adjacent when their bitwise XOR "
                        + "is one of 1, 2, 4, 8, 15. The graph has degree five. Its integer "
                        + "adjacency matrix A satisfies A² = 3I − 2A + 2J, with I the identity "
                        + "and J the all-ones matrix. Thus adjacent vertices have no common neighbor "
                        + "and distinct nonadjacent vertices have two. The graph is triangle-free, "
                        + "and adding any missing edge creates a triangle on the same vertex set.")),
                    Paragraph(Text("For any sequence of length 3m, let a record its vertex "
                        + "multiplicities. The coordinate of Aa at a vertex counts adjacent "
                        + "positions. If each count is at most m, the deficit b = m·1 − Aa "
                        + "is nonnegative, sums to m, and satisfies 3a + 2b + Ab = m·1. "
                        + "For m = 1 and m = 2, all multiplicities would vanish. For m = 3, "
                        + "the deficit is the indicator of three vertices. Each has one neighbor "
                        + "in that induced graph, contradicting the even degree sum.")),
                    Paragraph(Text("At m = 4 the sequence is i ↦ i + 4 for i from 0 through 11. "
                        + "The adjacent-position count is three at vertices 0 through 3 and four "
                        + "at vertices 4 through 15. This gives a failure of D4 at the required threshold five."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Problem), ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula PropertyFormula()
    {
        Formula g = F.Id("G"), k = F.Id("k"), m = F.Id("m"), x = F.Id("x");
        Formula i = F.Id("i"), y = F.Id("y"), v = F.Id("V");
        Formula positions = Call("Fin", Seq(D(3), Sp, Times, Sp, m));
        Formula count = Seq(Lvert, OpenBrace, i, Colon, positions, Sp, Mid, Sp,
            Call("Adj", g, y, new Formula.Apply(x, [i])), CloseBrace, Rvert);
        return Disp(Seq(Call("HasD", g, k), Sp, Iff, Sp,
            Forall, Sp, m, Colon, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
            D(1), Sp, Leq, Sp, m, Sp, Leq, Sp, k, Sp, Rightarrow, Sp,
            Forall, Sp, x, Colon, Open, positions, Sp, To, Sp, v, Close, Comma, Sp,
            Exists, Sp, y, Colon, v, Comma, Sp, m, Plus, D(1), Sp, Leq, Sp, count));
    }

    private static Formula ResultFormula()
    {
        Formula g = F.Id("G");
        return Disp(Seq(Exists, Sp, g, Colon, Call("SimpleGraph", Call("Fin", D(1, 6))), Comma, Sp,
            Call("MaximalTriangleFree", g), Sp, Land, Sp, Call("HasD", g, D(3)), Sp,
            Land, Sp, Neg, Call("HasD", g, D(4))));
    }
}
