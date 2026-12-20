using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness;

internal sealed class DovzhenokOrientedIrregularityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity";
    private const string Prefix = Owner + ".";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/dovzhenoklukashenkomikhalevfiliuta2026inducedpaths");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Owner,
            "Induced-copy irregularity for every consistently directed path and cycle of order at least three.",
            "external-open-problem-resolution",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.Digraph.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Order.RelIso.Basic")),
        H("Induced oriented path and cycle irregularity"),
        Blocks(
            Describe.Lean(DescribeId.Create("dovzhenok-induced-oriented-existence"),
                DeclarationHandle.Create(Prefix + "exists_irregular_host"),
                H("Positive and distinct induced-copy degrees"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Section 7, page 20 of arXiv:2609.24707v1 poses the existence problem for induced irregular oriented graphs for directed paths and directed cycles, both of order at least three. The Boolean is fixed before the existential host is chosen. The finite instance f supplies both the host order and the finiteness of the degree counts.")),
                    Paragraph(Text("Use independent layers with forward arcs selected by Boolean matrices. For the cyclic host add every last-to-first arc. A copy traverses all layers exactly once. A valid transversal selects one vertex per layer and has all required forward arcs. The correspondence preserves every arc and nonarc and is bijective on vertex sets, and restricts to a bijection at an incident vertex. The incident count is the product of the numbers of valid prefixes and suffixes.")),
                    Paragraph(Text("For orders three, four and five, the layer widths are (3,6,5), (3,6,5,1), and (2,2,2,3,2), respectively. Finite certificates verify the entire degree table and distinctness for each choice of pattern.")),
                    Paragraph(Text("For n = k + 5 with k at least one, use width two and transitions U,L,U repeated k times,L,L, where U has rows (1,1),(0,1) and L is its transpose. The middle degrees at offset i from zero through k are 9(k-i)+3 and 9i+6. The eight exterior degrees are 3k plus 1,2,4,5 and 6k plus 4,5,7,8. Distinct residues separate the middle progressions from each other and the exterior values, and the exterior groups are separated by 3k-1. All degrees are positive. The construction has 2n vertices in this range.")),
                    Paragraph(Text("Dovzhenok, Lukashenko and Filiuta, arXiv:2512.05487v2, Theorem 6, already settle directed triangles, because their ordinary copies are induced in simple oriented hosts. Theorem 3 treats ordinary directed quadrangles and Theorem 7 ordinary directed cycles of every order. Longer cycles can have chords. The transversal correspondence accounts for induced copies in these hosts. The paper's broader conjecture concerns infinite families for connected undirected patterns."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dovzhenok-et-al-2026-induced-oriented-path-cycle-irregularity"), ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        Formula n = F.Id("n"), c = F.Id("c"), hn = F.Id("h");
        Formula v = F.Id("v"), vertices = F.Id("V"), finite = F.Id("f"), g = F.Id("G");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula pat = Call("pattern", hn, c);
        Formula degree = Call("copyDegree", pat, g, v);
        Formula inj = QualifiedCall("Function", "Injective", Call("copyDegree", pat, g));
        Formula positive = Seq(Open, Forall, Sp, v, Colon, Sp, vertices, Comma, Sp,
            D(0), Sp, Lt, Sp, degree, Close);
        Formula condition = Seq(D(2), Sp, Leq, Sp, QualifiedCall("Fintype", "card", vertices),
            Sp, Land, Sp, positive, Sp, Land, Sp, inj);
        return Disp(Bind(Forall, n, nat, Bind(Forall, hn, Seq(D(3), Sp, Leq, Sp, n),
            Bind(Forall, c, Named("Bool"), Bind(Exists, vertices, Named("Type"),
            Bind(Exists, finite, Call("Fintype", vertices),
            Bind(Exists, g, Call("OrientedGraph", vertices), condition)))))));
    }

    private static Formula Bind(Formula q, Formula x, Formula t, Formula body) =>
        Seq(q, Sp, Open, x, Colon, Sp, t, Close, Comma, Sp, body);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula QualifiedCall(string owner, string member, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(owner), Dot, F.Id(member))), [.. arguments]);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Named(name), [.. arguments]);
}
