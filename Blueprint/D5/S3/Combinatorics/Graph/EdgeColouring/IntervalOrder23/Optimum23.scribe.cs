using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23;

internal sealed class Optimum23Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Optimum23.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The greatest attainable span among all simple graphs of order 23 is 38.",
        H("The maximum interval edge-coloring span at order 23"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder23-optimum23-span-le38"),
                DeclarationHandle.Create(Prefix + "span_le38"), H("The bound at every natural span"),
                StatementSource.FromAuthor(Disp(SpanLe38Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Any span at least 39 can be truncated to the first 39 colors on the same vertex set, contradicting the span-39 obstruction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder23-optimum23-exactoptimum23"),
                DeclarationHandle.Create(Prefix + "exactOptimum23"), H("The exact order-23 optimum"),
                StatementSource.FromAuthor(Disp(Exactoptimum23Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The checked 232-edge coloring attains 38, and every attainable natural span is at most 38. This settles the order-23 instance of Lin’s odd-order equality question in §11."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-2026-interval-edge-coloring-order-23"), ResolutionKind.Proved)))));


    private static Formula SpanLe38Statement() =>
        All("s", V("Nat"), All("G", Call("Coloring", Num(23), V("s")), Le(V("s"), Num(38))));

    private static Formula Exactoptimum23Statement() =>
        Call("IsGreatest", Seq(OpenBrace, V("s"), Sp, Colon, Sp, V("Nat"), Sp, Mid, Sp,
            Call("Nonempty", Call("Coloring", Num(23), V("s"))), CloseBrace), Num(38));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
