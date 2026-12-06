using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Optimum15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The greatest attainable span among all simple graphs of order 15 is 23.",
        H("The maximum interval edge-coloring span at order 15"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder15-optimum15-nocoloring24"),
                DeclarationHandle.Create(Prefix + "noColoring24"), H("The span-24 obstruction"),
                StatementSource.FromAuthor(Disp(Nocoloring24Statement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Lin’s Theorem 1.1 and Lemma 3.6 give the upper bound 23 at order 15. In Lean, a coloring at span 24 would give a cut profile. The comparison table gives an endpoint sum of 62. The cut-potential theorem would bound this sum by 60, a contradiction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder15-optimum15-span-le23"),
                DeclarationHandle.Create(Prefix + "span_le23"), H("The bound at every natural span"),
                StatementSource.FromAuthor(Disp(SpanLe23Statement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Lin’s Theorem 1.1 and Lemma 3.6 bound every interval edge-coloring span at order 15. The Lean proof shows that a larger span could be truncated to the first 24 colors on the same vertex set, contradicting the obstruction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder15-optimum15-exactoptimum15"),
                DeclarationHandle.Create(Prefix + "exactOptimum15"), H("The exact order-15 optimum"),
                StatementSource.FromAuthor(Disp(Exactoptimum15Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The checked 92-edge coloring attains 23, and every attainable natural span is at most 23. Labeling any simple graph of order 15 by Fin 15 and sorting the endpoints of each edge preserves the coloring conditions. Lin writes in §11 on printed page 31, “Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15), and determining the remaining non-divisible cases of Mᵣ(n), are natural directions for further work.” This result establishes M(15) = W*(15) and settles the equality question at order 15 only."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-2026-interval-edge-coloring-order-15"), ResolutionKind.Proved)))));

    private static Formula Nocoloring24Statement() =>
        Call("IsEmpty", Call("Coloring", Num(15), Num(24)));

    private static Formula SpanLe23Statement() =>
        All("s", V("Nat"), All("G", Call("Coloring", Num(15), V("s")), Le(V("s"), Num(23))));

    private static Formula Exactoptimum15Statement() =>
        Call("IsGreatest", Seq(OpenBrace, V("s"), Sp, Colon, Sp, V("Nat"), Sp, Mid, Sp,
            Call("Nonempty", Call("Coloring", Num(15), V("s"))), CloseBrace),
            Num(23));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
