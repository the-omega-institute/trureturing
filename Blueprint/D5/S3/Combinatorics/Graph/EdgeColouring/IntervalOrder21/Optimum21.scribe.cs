using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21;

internal sealed class Optimum21Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The greatest attainable span among all simple graphs of order 21 is 34.",
        H("The maximum interval edge-coloring span at order 21"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder21-optimum21-nocoloring35"),
                DeclarationHandle.Create(Prefix + "noColoring35"), H("The span-35 obstruction"),
                StatementSource.FromAuthor(Disp(Nocoloring35Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The refined event path gives a normalized integer profile with H between 50 and 55. The fourteen certified boxes exclude every profile satisfying the triangular and overlapping-window inequalities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder21-optimum21-span-le34"),
                DeclarationHandle.Create(Prefix + "span_le34"), H("The bound at every natural span"),
                StatementSource.FromAuthor(Disp(SpanLe34Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Any span at least 35 can be truncated to the first 35 colors on the same vertex set, contradicting the certified obstruction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder21-optimum21-exactoptimum21"),
                DeclarationHandle.Create(Prefix + "exactOptimum21"), H("The exact order-21 optimum"),
                StatementSource.FromAuthor(Disp(Exactoptimum21Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The general four-clique attachment construction applied to a color-1 edge of the order-19 witness attains 34. Every attainable natural span is at most 34. Labeling any simple graph of order 21 by Fin 21 and sorting the endpoints preserves the coloring conditions. Lin asks in §11 which odd orders attain W*(n). At order 21 the published upper bound is W*(21)=35, so the equality fails."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-2026-interval-edge-coloring-order-21"), ResolutionKind.Proved)))));

    private static Formula Nocoloring35Statement() =>
        Call("IsEmpty", Call("Coloring", Num(21), Num(35)));

    private static Formula SpanLe34Statement() =>
        All("s", V("Nat"), All("G", Call("Coloring", Num(21), V("s")), Le(V("s"), Num(34))));

    private static Formula Exactoptimum21Statement() =>
        Call("IsGreatest", Seq(OpenBrace, V("s"), Sp, Colon, Sp, V("Nat"), Sp, Mid, Sp,
            Call("Nonempty", Call("Coloring", Num(21), V("s"))), CloseBrace),
            Num(34));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
