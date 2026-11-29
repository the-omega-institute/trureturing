using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.TestFunctions;

internal sealed class DyadicCellKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/TestFunctions/DyadicCellKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dyadic cell matrix minus the identity has one null direction precisely in sizes one modulo four.",
        H("The null mode of the dyadic cell operator"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("geometric-dyadic-cell-action"),
                DeclarationHandle.Create(Prefix + "dyadicToeplitz"),
                H("The geometric cell action"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real q, a natural cell count N and a real sequence x, dyadicToeplitz "
                    + "at natural row i sums q to the power |i − j| times x(j) over the columns "
                    + "0 ≤ j < N. The sum is zero for N = 0. On the first N rows the matrix has "
                    + "unit diagonal, and its fixed vectors are the null vectors of the matrix "
                    + "minus the identity. For q equal to the reciprocal of square root two, the "
                    + "entries are dyadic correlation weights between equally spaced logarithmic "
                    + "source cells."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalized-dyadic-cell-mode"),
                DeclarationHandle.Create(Prefix + "mode"),
                H("The normalized mode"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real q and a natural index i, mode takes the entry indexed by the "
                    + "remainder of i modulo eight in the list 1, q, 0, −q, −1, −q, 0, q, "
                    + "starting at index zero. When q squared is one half, this sequence solves "
                    + "the recurrence x(i+2) = 2q x(i+1) − x(i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("all-size-dyadic-cell-kernel"),
                DeclarationHandle.Create(Prefix + "dyadic_cell_kernel_iff"),
                H("Complete classification in every cell count"),
                StatementSource.FromAuthor(TheoremStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Both signs of q are allowed. All natural cell counts are included, and "
                        + "the coordinates with indices at least N are arbitrary.")),
                    Paragraph(Text(
                        "For N at least two, subtracting q times the adjacent row leaves a single "
                        + "endpoint coefficient. The interior combination has coefficients −q, "
                        + "1 + q² and −q. The resulting tridiagonal matrix is strictly diagonally "
                        + "dominant. Applied to the residual of the original matrix equations, "
                        + "this gives the converse from the two endpoint equations and the "
                        + "interior recurrence. Induction fixes the whole prefix from the first "
                        + "coordinate. The last endpoint equation permits a nonzero first "
                        + "coordinate exactly when N is one modulo four.")),
                    Paragraph(Text(
                        "The empty prefix has only the zero vector, and the one-cell matrix is "
                        + "the identity. In five cells the null direction has entries "
                        + "1, q, 0, −q and −1.")),
                    Paragraph(Text(
                        "The geometric matrix belongs to classical Kac–Murdock–Szego theory. "
                        + "The matrix inverse and related spectral background are described in "
                        + "Nick Higham, What Is the Kac–Murdock–Szego Matrix?, "
                        + "https://nhigham.com/2021/07/06/what-is-the-kac-murdock-szego-matrix/."))),
                DescribeRole.Theorem)),
        []));

    private static Formula TheoremStatement()
    {
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula natural = Seq(Mathbb, Grp(F.Id("N")));
        Formula q = F.Id("q"), n = F.Id("N"), x = F.Id("x"), i = F.Id("i"), a = F.Id("a");
        Formula qSquared = Equal(new Formula.Power(q, D(2)), new Formula.Fraction(D(1), D(2)));
        Formula inPrefix = new Formula.Relation(i, FormulaRelationOperator.LessThan, n);
        Formula coordinate = new Formula.Apply(x, [i]);
        Formula fixedPrefix = ForAll([Bound("i", natural)],
            Implies(inPrefix, Equal(Call("dyadicToeplitz", q, n, x, i), coordinate)));
        Formula amplitude = new Formula.Logic(Equal(a, D(0)), FormulaLogicOperator.Or,
            Equal(new Formula.Modulo(n, D(4)), D(1)));
        Formula modePrefix = ForAll([Bound("i", natural)],
            Implies(inPrefix, Equal(coordinate,
                new Formula.Binary(a, FormulaBinaryOperator.Multiply, Call("mode", q, i)))));
        Formula hasMode = new Formula.BindMany(FormulaQuantifier.Exists, [Bound("a", real)],
            new Formula.Logic(amplitude, FormulaLogicOperator.And, modePrefix));
        Formula classification = new Formula.Logic(fixedPrefix, FormulaLogicOperator.Iff, hasMode);
        return Disp(ForAll([Bound("q", real)], Implies(qSquared,
            ForAll([Bound("N", natural), Bound("x", new Formula.TypeArrow(natural, real))],
                classification))));
    }

    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);
    private static Formula ForAll(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
