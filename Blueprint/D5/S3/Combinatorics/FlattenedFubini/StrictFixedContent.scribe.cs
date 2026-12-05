using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FlattenedFubini;

internal sealed class StrictFixedContentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FlattenedFubini/StrictFixedContent";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/barreseelderharrissimpson2026flatfubini");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp fixed-content interval for strict ascents and strictly increasing leaders.",
        H("Fixed content with strict ascents"),
        Blocks(
            Paragraph(Text("Question (6) of Barrese, Elder, Harris and Simpson asks for both extrema. Take m positive and every multiplicity positive. Index occupied ranks from one. A run is a maximal strictly increasing contiguous block, so equality at a junction starts a new run. Its leader is its first entry.")),
            Paragraph(Text("Write S(a,r) for existence of a nonempty competition ranking of reduced content a with r such runs and strictly increasing leaders. Let M be the largest multiplicity. Let T(a,r) be the right-hand numerical test below with the content admissibility condition removed. Here B_t counts all occurrences of labels i at least t.")),
            Node("behs-strict-fixed-content", "realizable_iff", "Exact test for strict-ascent runs",
                Seq(Call("S", "a", "r"), Sp, Iff, Sp,
                    Open, Forall, Sp, V("i"), Comma, Sp, Sub("a", "i"), Sp, Leq, Sp, V("i"),
                    Close, Sp, Land, Sp, V("M"), Sp, Leq, Sp, V("r"), Sp, Leq, Sp, V("m"),
                    Sp, Land, Sp, Open, Forall, Sp, V("t"), Comma, Sp, D(2), Sp, Leq, Sp,
                    V("t"), Sp, Leq, Sp, V("r"), Sp, Implies, Sp, D(2), Open, V("r"), Minus,
                    V("t"), Plus, D(1), Close, Sp, Leq, Sp, Sub("B", "t"), Close),
                "The label i occurs in at most i rows because leaders are distinct and never exceed any entry of their row. It occurs at most once per row. From threshold t onward the leader positions and the preceding endpoint positions are distinct, even if their values coincide. To construct the rows reserve the first r labels as leaders. Nested Hall matching supplies endpoints at least as large as the next leader. Complete each label to its multiplicity in unused eligible rows and sort each row strictly."),
            Node("behs-strict-run-extrema", "fixed_content_run_extrema",
                "The sharp interval for admissible content",
                Seq(Exists, Sp, V("R"), Comma, Sp, Call("T", "a", "R"), Sp, Land, Sp,
                    Open, Forall, Sp, V("s"), Comma, Sp, Call("T", "a", "s"), Sp,
                    Implies, Sp, V("s"), Sp, Leq, Sp, V("R"), Close, Sp, Land, Sp,
                    Call("S", "a", "R"), Sp, Land, Sp,
                    Open, Forall, Sp, V("s"), Comma, Sp, Call("S", "a", "s"), Sp,
                    Iff, Sp, V("M"), Sp, Leq, Sp, V("s"), Sp, Leq, Sp, V("R"), Close),
                "Assume every a_i is at most i. A label of multiplicity M has index at least M, which supplies the occurrences needed for the threshold test at M. Among candidates at least M the test is downward closed. The largest passing R is the minimum of m and the values t-1+floor(B_t/2) for 2 <= t <= m. Theorem 3.2 of Run polynomials of strictly flattened Fubini rankings, in the manuscript published under the GitHub account xieboyan1, gives the same interval."))));

    private static DocumentBlock Node(string id, string declaration, string title,
        Formula formula, string prose) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
        Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula V(string name) => F.Id(name);
    private static Formula Sub(string name, string index) => Seq(V(name), Underscore, Grp(V(index)));
    private static Formula Call(string name, params string[] arguments) =>
        new Formula.Apply(V(name), [.. arguments.Select(V)]);
}
