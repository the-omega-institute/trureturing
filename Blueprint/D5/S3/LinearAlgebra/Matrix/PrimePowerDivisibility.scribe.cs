using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class PrimePowerDivisibilityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/PrimePowerDivisibility.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single matrix power detects prime-power divisibility throughout the integral spectrum.",
        H("Prime-power divisibility of an integral spectrum"),
        Blocks(Describe.Lean(
            DescribeId.Create("matrix-prime-power-divisibility"),
            DeclarationHandle.Create(Owner + "matrix_prime_power_iff"),
            H("Divisibility of eigenvalues and matrix-power entries"),
            StatementSource.FromAuthor(Disp(Criterion())), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let A be an integer matrix indexed by a nonempty finite type. "
                    + "The matrix complexMatrix(A) is obtained by casting each entry to the complex numbers. "
                    + "Assume that each eigenvalue of this complex matrix is the cast of an integer. "
                    + "For dimension n, prime p and positive exponent r, put m = r(n − 1) + 1 "
                    + "and k = r(m − n + 1). The theorem compares divisibility by the integer "
                    + "prime powers p to the r and p to the k.")),
                Paragraph(Text("For the forward implication set d equal to p to the r and divide "
                    + "the matrix by d. Each complex root of the scaled characteristic polynomial "
                    + "is an integer, so the polynomial lifts to a monic integer polynomial of "
                    + "degree n. Reduce the monomial of degree m modulo this polynomial. "
                    + "Cayley–Hamilton then expresses the scaled matrix power as an integer "
                    + "linear combination of the scaled powers of degree below n. Multiplying "
                    + "by d to the n − 1 clears all denominators. This gives the stated "
                    + "divisibility of every entry.")),
                Paragraph(Text("For the reverse implication divide the matrix power by p to the k. "
                    + "The result is an integer matrix. For each original integer eigenvalue z, "
                    + "its m-th power divided by p to the k is an eigenvalue of the quotient. "
                    + "It is both rational and an algebraic integer, so it is an integer. "
                    + "For nonzero z, this bounds the valuation of its m-th power below by k. "
                    + "The inequality k > (r − 1)m forces the valuation of z to be at least r. "
                    + "The eigenvalue zero is divisible by every prime power."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);

    private static Formula Round(Formula value) => Seq(Open, value, Close);

    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket, Sp);

    private static Formula Criterion()
    {
        var index = F.Id("I");
        var matrix = F.Id("A");
        var p = F.Id("p");
        var r = F.Id("r");
        var a = F.Id("a");
        var z = F.Id("z");
        var x = F.Id("x");
        var y = F.Id("y");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var integers = Seq(Mathbb, Grp(F.Id("Z")));
        var complexes = Seq(Mathbb, Grp(F.Id("C")));
        var n = Call("FintypeCard", index);
        var m = Seq(r, Sp, Times, Sp, Round(Seq(n, Sp, Minus, Sp, D(1))), Sp, Plus, Sp, D(1));
        var k = Seq(r, Sp, Times, Sp,
            Round(Seq(Round(m), Sp, Minus, Sp, n, Sp, Plus, Sp, D(1))));
        var spectrum = Call("spectrum", complexes, Call("complexMatrix", matrix));
        var castEquality = Rel(a, FormulaRelationOperator.Equal, Call("complexCast", z));
        var integral = All("a", complexes, Seq(a, Sp, InMacro, Sp, spectrum, Sp, Rightarrow, Sp,
            Round(Exists("z", integers, castEquality))));
        var primeAsInt = Call("intCast", p);
        var eigenvalues = All("a", complexes, Seq(a, Sp, InMacro, Sp, spectrum, Sp, Rightarrow, Sp,
            Round(Exists("z", integers, new Formula.Logic(
                Rel(new Formula.Power(primeAsInt, r), FormulaRelationOperator.Divides, z),
                FormulaLogicOperator.And, castEquality)))));
        var entry = new Formula.Apply(Round(new Formula.Power(matrix, m)), [x, y]);
        var entries = All("x", index, All("y", index,
            Rel(new Formula.Power(primeAsInt, k), FormulaRelationOperator.Divides, entry)));
        var iff = new Formula.Logic(Round(eigenvalues), FormulaLogicOperator.Iff, Round(entries));
        return All("I", F.Id("Type"), Seq(Instance(Call("Fintype", index)),
            Instance(Call("DecidableEq", index)), Instance(Call("Nonempty", index)),
            All("A", Call("Matrix", index, index, integers), All("p", naturals, All("r", naturals,
                Seq(Instance(Call("Fact", Call("Prime", p))),
                    Rel(D(1), FormulaRelationOperator.LessThanOrEqual, r), Sp, Rightarrow, Sp,
                    Round(integral), Sp, Rightarrow, Sp, Round(iff)))))));
    }
}
