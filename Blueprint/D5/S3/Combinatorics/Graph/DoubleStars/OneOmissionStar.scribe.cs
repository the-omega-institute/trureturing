using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DoubleStars;

internal sealed class OneOmissionStarDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar.";
    private static readonly LibraryNoteRef DoubleStars =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");
    private static readonly LibraryNoteRef StarThreshold =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehomidi2012generalization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three-color Ramsey threshold with one omitted color for an odd-leaf star.",
        H("One-omission Ramsey thresholds for stars"),
        Blocks(
            Node("three-color-star-forcing", "StarForces", "Star forcing",
                Bind(FormulaQuantifier.ForAll, "k", Naturals,
                    Bind(FormulaQuantifier.ForAll, "n", Naturals,
                        new Formula.Logic(Call("StarForces", F.Id("k"), F.Id("n")),
                            FormulaLogicOperator.Iff, CopyCondition()))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(DoubleStars),
                Paragraph(Text("The target is K with one center and k leaves. Its vertex set V(k) is the disjoint "
                    + "sum of the center and Fin(k). The graph G(chi,c) consists of edges with label c. "
                    + "Every labeling into the three-color palette must admit an injective map that keeps "
                    + "all star edges in the complement of one color graph. A labeling may leave colors unused. "
                    + "Extra edges on the image are allowed."))),
            Node("three-color-star-threshold", "star_threshold", "Exact threshold for an odd number of leaves",
                Bind(FormulaQuantifier.ForAll, "m", Naturals,
                    Call("IsLeast",
                        Seq(OpenBrace, F.Id("n"), Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
                            Call("StarForces", Seq(D(2), F.Id("m"), Plus, D(1)), F.Id("n")), CloseBrace),
                        Seq(D(3), F.Id("m"), Plus, D(2)))),
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(StarThreshold),
                Paragraph(Text("Khamseh–Omidi, Theorem 2.5, gives this threshold with t = 3 and common leaf count "
                    + "k = 2m+1. For m ≥ 1 the two-color threshold is 2k, so k ≤ 2k−1 as required. "
                    + "The sum of the three k−1 terms is 6m, giving x = 3m+1. All three leaf counts are "
                    + "odd, so the theorem gives x+1. For m = 0 a single edge forces the one-leaf star, "
                    + "so the threshold is 2. Khamseh–Omidi cite Chung–Chung–Liu for the earlier case t = 3.")),
                Paragraph(Text("The Lean proof uses the three-part construction recorded in issue #44384. "
                    + "At order 3m+2 the three raw color degrees at a vertex sum to 3m+1. Some color "
                    + "has degree at most m, so its complement supplies at least 2m+1 neighbors. This "
                    + "is the degree argument of Khamseh–Safareh, Lemma 2.1. At order 3m+1, take three parts "
                    + "of size m and one extra vertex. Color edges within a part and from that part to the extra "
                    + "vertex by the part's index. Color edges between two parts by the third index. "
                    + "Every vertex then has degree m in each color, and each omitted-color graph has "
                    + "degree 2m. Restricting this labeling treats every smaller order. "
                    + "[Three-part proof](https://github.com/the-omega-institute/trureturing/issues/44384#issuecomment-7716018707) "
                    + "· [Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1)"))))));

    private static Formula CopyCondition() =>
        Bind(FormulaQuantifier.ForAll, "chi", Call("TopEdgeLabeling", Call("Fin", F.Id("n")), Call("Fin", D(3))),
            Bind(FormulaQuantifier.Exists, "c", Call("Fin", D(3)),
                Bind(FormulaQuantifier.Exists, "f", Call("Embedding", Call("V", F.Id("k")), Call("Fin", F.Id("n"))),
                    new Formula.Relation(
                        Call("map", Call("star", F.Id("k")), F.Id("f")),
                        FormulaRelationOperator.LessThanOrEqual,
                        Call("complement", Call("G", F.Id("chi"), F.Id("c")))))));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Node(string id, string declaration, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params DocumentBlock[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks(commentary), role);
}
