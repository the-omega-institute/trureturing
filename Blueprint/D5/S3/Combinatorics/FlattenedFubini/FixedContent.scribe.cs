using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FlattenedFubini;

internal sealed class FixedContentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FlattenedFubini/FixedContent";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/barreseelderharrissimpson2026flatfubini");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact fixed-content run counts for weak ascents and strictly increasing leaders.",
        H("Fixed content with weak ascents"),
        Blocks(
            Paragraph(Text("Question (5) of Barrese, Elder, Harris and Simpson asks for the sharp upper bound. Take any nonempty ordered content with positive multiplicities. The index i represents the i-th occupied rank, counted from one. Its displayed competition rank is one plus the sum of the multiplicities of all smaller labels.")),
            Paragraph(Text("A weak-ascent run is a maximal nondecreasing contiguous block. Its leader is its first entry. Write W(a,r) for existence of a nonempty competition ranking of reduced content a with r such runs and strictly increasing leaders. Write F(a,r) for the numerical test on the right below.")),
            Node("behs-weak-fixed-content", "competition_attains_iff",
                "Exact test for weak-ascent runs",
                Seq(Call("W", "a", "r"), Sp, Iff, Sp,
                    D(1), Sp, Leq, Sp, V("r"), Sp, Leq, Sp, V("m"), Sp, Land, Sp,
                    Open, Forall, Sp, V("t"), Comma, Sp, D(2), Sp, Leq, Sp, V("t"), Sp,
                    Leq, Sp, V("r"), Sp, Implies, Sp, D(2), Open, V("r"), Minus, V("t"),
                    Close, Plus, D(1), Sp, Leq, Sp, Sub("A", "t"), Close),
                "Here A_t is the sum of the multiplicities of labels i strictly greater than t. The criterion applies to every natural r and every positive multiplicity function on the ordered alphabet. The ends of runs preceding the leaders from t onward are distinct positions, and their labels are all strictly above t. There are also r-t later leaders above t. For the converse reserve one occurrence of each of the first r labels. Hall matching assigns a distinct remaining occurrence above the next leader to each junction. Sorting the blocks preserves the strict descents, and all unused occurrences can go in the first block."),
            Node("behs-weak-run-spectrum", "competition_run_spectrum",
                "Sharp upper bound and all intermediate counts",
                Seq(Exists, Sp, V("R"), Comma, Sp, Call("F", "a", "R"), Sp, Land, Sp,
                    Open, Forall, Sp, V("s"), Comma, Sp, Call("F", "a", "s"), Sp,
                    Implies, Sp, V("s"), Sp, Leq, Sp, V("R"), Close, Sp, Land, Sp,
                    Open, Forall, Sp, V("s"), Comma, Sp, Call("W", "a", "s"), Sp,
                    Iff, Sp, D(1), Sp, Leq, Sp, V("s"), Sp, Leq, Sp, V("R"), Close),
                "The alphabet size m is positive. One run is always feasible and decreasing a positive candidate count preserves every remaining inequality. The greatest passing count R is the minimum of m and the values t-1+floor((A_t+1)/2) for 2 <= t <= m. When t exceeds a proposed count its corresponding upper bound is automatic."))));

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
