using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder19;

internal sealed class Potential19Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite differences of the comparison table are bounded by 9709 times the step.",
        H("The order-19 integer comparison table"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder19-potential19-comparison"),
                DeclarationHandle.Create(Prefix + "comparison"), H("The comparison values"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The table multiplies the order-19 comparison function in Lin’s §3 by 9709. The values at 0 and 19 are zero. The values at 1 and 18 are both 22173. The definition returns zero outside the table."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder19-potential19-comparison-diff"),
                DeclarationHandle.Create(Prefix + "comparison_diff"), H("All admissible second differences"),
                StatementSource.FromAuthor(Disp(ComparisonDiffStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural x,b with x ≤ 19, b ≤ x and x + b ≤ 19, the second difference is at most 9709b. The finite check covers all 110 admissible pairs, including zero steps."))), DescribeRole.Theorem))));

    private static Formula ComparisonDiffStatement() =>
        All("x", V("Nat"), All("b", V("Nat"), Imp(And(Le(V("x"), Num(19)), And(Le(V("b"),
            V("x")), Le(Add(V("x"), V("b")), Num(19)))), Le(Sub(Sub(Mul(Num(2),
            App(V("comparison"), V("x"))), App(V("comparison"), Sub(V("x"), V("b")))),
            App(V("comparison"), Add(V("x"), V("b")))), Mul(Num(9709), Call("Int",
            V("b")))))));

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
