using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder23;

internal sealed class Potential23Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder23/Potential23.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A solver-free normalized integer profile excludes span 39 at order 23.",
        H("The order-23 span-39 obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder23-potential23-comparison"),
                DeclarationHandle.Create(Prefix + "comparison"), H("The comparison values"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The table is Lin’s order-23 comparison function scaled by 2047. Its entries at 0 and 23 are zero, and the values are symmetric about the midpoint."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder23-potential23-comparison-diff"),
                DeclarationHandle.Create(Prefix + "comparison_diff"), H("Closed comparison arithmetic"),
                StatementSource.FromAuthor(Disp(ComparisonDiffStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The closed finite check bounds every admissible second difference by 2047 times the step, including zero steps."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalorder23-potential23-nocoloring39"),
                DeclarationHandle.Create(Prefix + "noColoring39"), H("The span-39 obstruction"),
                StatementSource.FromAuthor(Disp(Nocoloring39Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normalized profile has endpoint parameter H equal to 57 or 58. The shared six rows and one terminal row close [8,19] for H = 57 and [4,15] for H = 58. Each window contradiction uses the refined event-cut inequality."))), DescribeRole.Theorem))));

    private static Formula ComparisonDiffStatement() =>
        All("x", V("Nat"), All("w", V("Nat"), Imp(And(Le(V("x"), Num(23)), And(Le(V("w"),
            V("x")), Le(Add(V("x"), V("w")), Num(23)))), Le(Sub(Sub(Mul(Num(2),
            App(V("comparison"), V("x"))), App(V("comparison"), Sub(V("x"), V("w")))),
            App(V("comparison"), Add(V("x"), V("w")))), Mul(Num(2047), Call("Int", V("w")))))));

    private static Formula Nocoloring39Statement() =>
        Call("IsEmpty", Call("Coloring", Num(23), Num(39)));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.And, Seq(Open, b, Close));
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.Implies, Seq(Open, b, Close));
}
