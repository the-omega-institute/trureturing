using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource;

internal sealed class PositiveDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/Positive.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/linpierson2025distinguishability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-source spanning exists at orders eight and nine and is impossible from order ten.",
        H("Lin–Pierson Question 4.3.6"),
        Blocks(
            Resolution(),
            Result("fixed-source-order-eight", "hasSpanningFamily_eight", "Order eight", 3),
            Result("fixed-source-order-nine", "hasSpanningFamily_nine", "Order nine", 4),
            Paragraph(Text("For each target, choose the ordered image of the source edge and the ordered images of the three vertices on one side of the bipartite component. Each remaining vertex maps into the intersection of those three target neighborhoods. The neighborhoods include diagonal adjacency where the target has a loop.")),
            Paragraph(Text("The counts use the multiset of nonempty fiber sizes and one column for every partition of the order. Order the blocks by partition length and by the number of target vertices incident to an edge or loop. A map cannot use an isolated target vertex, so the blocks above the diagonal vanish. On the diagonal, the count uses precisely the maps onto the active target vertices.")),
            Paragraph(Text("The diagonal counts agree with the corresponding blocks of the tabulated matrices. A verified left-inverse product modulo 101 gives a nonzero determinant for each tabulated matrix. The actual fiber-count matrices have the same determinants by block triangularity. The exact H-chromatic coefficient scaling then transfers spanning to the labeling polynomials."))),
        []));

    private static Formula N => F.Id("n");
    private static Formula G => F.Id("G");
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula SourceGraph(Formula order) => Call("LoopedGraph", Call("Fin", order));
    private static Formula Spanning => Call("HasSpanningFamily", G);
    private static Formula ExistsSource(Formula order) =>
        Seq(Exists, Sp, G, Sp, Colon, Sp, SourceGraph(order), Comma, Sp, Spanning);

    private static DocumentBlock Resolution() =>
        Describe.Lean(
            DescribeId.Create("question-four-three-six"),
            DeclarationHandle.Create(Prefix + "result"),
            H("Fixed-source spanning at orders eight through eleven"),
            StatementSource.FromAuthor(Disp(Seq(
                Paren(ExistsSource(D(8))), Sp, Land, Sp, Paren(ExistsSource(D(9))), Sp, Land, Sp,
                Paren(Seq(Forall, Sp, N, Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
                    G, Sp, Colon, Sp, SourceGraph(N), Comma, Sp,
                    D(1, 0), Sp, Le, Sp, N, Sp, Longrightarrow, Sp, Neg, Sp, Spanning))))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Question 4.3.6 asks for one source and a partition-indexed family of targets at each order from eight through eleven. The source and each target have the same order, with symmetric adjacency and permitted loops.")),
                Paragraph(Text("At orders eight and nine a disjoint edge and a complete bipartite component give the sources below. The two-block obstruction rules out every source at orders ten and eleven and at every larger order."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("lin-pierson-2025-fixed-source-h-chromatic-bases"),
                ResolutionKind.Proved));

    private static DocumentBlock Result(string id, string declaration, string title, int rightSize) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(new Formula.Apply(
                Seq(Operatorname, Grp(F.Id("HasSpanningFamily"))),
                [new Formula.Apply(
                    Seq(Operatorname, Grp(F.Id("bipartiteSource"))),
                    [rightSize == 3 ? D(3) : D(4)])]))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text("The source has a disjoint edge and a complete bipartite component with three vertices on one side. The loop-permitted targets have the same order as the source."))),
            DescribeRole.Theorem);
}
