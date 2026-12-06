using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder19;

internal sealed class Optimum19Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The greatest attainable span among all simple graphs of order 19 is 31.",
        H("The maximum interval edge-coloring span at order 19"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder19-optimum19-nocoloring32"),
                DeclarationHandle.Create(Prefix + "noColoring32"), H("The span-32 obstruction"),
                StatementSource.FromAuthor(Disp(Nocoloring32Statement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Lin’s Theorem 1.1 and Lemma 3.6 give the upper bound 31 at order 19. In Lean, a coloring at span 32 would give a cut profile. The comparison table gives an endpoint sum of 44346. The cut-potential theorem would bound this sum by 38836, a contradiction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder19-optimum19-span-le31"),
                DeclarationHandle.Create(Prefix + "span_le31"), H("The bound at every natural span"),
                StatementSource.FromAuthor(Disp(SpanLe31Statement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Lin’s Theorem 1.1 and Lemma 3.6 bound every interval edge-coloring span at order 19. The Lean proof shows that a larger span could be truncated to the first 32 colors on the same vertex set, contradicting the obstruction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder19-optimum19-exactoptimum19"),
                DeclarationHandle.Create(Prefix + "exactOptimum19"), H("The exact order-19 optimum"),
                StatementSource.FromAuthor(Disp(Exactoptimum19Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The checked 152-edge coloring attains 31, and every attainable natural span is at most 31. Labeling any simple graph of order 19 by Fin 19 and sorting the endpoints of each edge preserves the coloring conditions. Lin writes in §11 on printed page 31, “Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15), and determining the remaining non-divisible cases of Mᵣ(n), are natural directions for further work.” This result establishes M(19) = W*(19) and settles the equality question at order 19 only."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-2026-interval-edge-coloring-order-19"), ResolutionKind.Proved)))));

    private static Formula Nocoloring32Statement() =>
        Call("IsEmpty", Call("Coloring", Num(19), Num(32)));

    private static Formula SpanLe31Statement() =>
        All("s", V("Nat"), All("G", Call("Coloring", Num(19), V("s")), Le(V("s"), Num(31))));

    private static Formula Exactoptimum19Statement() =>
        Call("IsGreatest", Seq(OpenBrace, V("s"), Sp, Colon, Sp, V("Nat"), Sp, Mid, Sp,
            Call("Nonempty", Call("Coloring", Num(19), V("s"))), CloseBrace),
            Num(31));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
