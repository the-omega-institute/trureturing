using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class IntervalPfaffianPolynomialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonnegative interval Pfaffian coefficients.",
        H("Nonnegative interval Pfaffian coefficients"),
        Blocks(Describe.Lean(
            DescribeId.Create("comparison"),
            DeclarationHandle.Create("D5/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial.coeff_nonneg"),
            H("Nonnegative interval Pfaffian coefficients"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Convexity/johnson2026convexpfaffian")),
            Blocks(Paragraph(Text("Variables correspond to intervals with endpoints 1 ≤ p < q ≤ n. Each upper entry is the sum of variables for intervals that contain both indices. For each natural board size n and each finitely supported exponent vector d on its intervals, the signed sum has a nonnegative integer coefficient at d."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var d = F.Id("d");
        return F.Disp(Le(F.D(0), Call("Coefficient", Call("IntervalPfaffian", n), d)));
    }

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
