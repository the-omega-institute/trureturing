using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Moonshine;

internal sealed class OriginalWeightSixCompositionSpectrumDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp finite spectral defect forces a positive weight-six composition Gram trace.",
        H("The finite weight-six spectral certificate"),
        Blocks(
            Paragraph(Text("This is a finite algebraic consequence for the positive real form. "
                + "The analytic primary-mode adjunction, sphere commutator and ordinary torus Ward "
                + "extraction are separate inputs. No existence theorem for an original extremal "
                + "unitary holomorphic VOA of central charge 72 is asserted.")),
            Describe.Lean(
                DescribeId.Create("weight-six-finite-spectral-defect"),
                DeclarationHandle.Create(Module + "finite_spectral_defect"),
                H("Sharp defect for every finite spectrum"),
                StatementSource.FromAuthor(ScalarFormula(false)), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an arbitrary finite set and real entries in the closed "
                    + "unit interval, the sum of x times one minus x is bounded below by the "
                    + "same quadratic applied to the fractional part of the total. Finite-set "
                    + "induction uses fractional-part periodicity. The two carry cases leave "
                    + "nonnegative differences 2rx and 2(1-r)(1-x), including the carry equality. "
                    + "A spectrum consisting of zeros, ones and at most one interior entry attains "
                    + "the bound."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-six-c72-spectral-certificate"),
                DeclarationHandle.Create(Module + "c72_spectral_certificate"),
                H("Exact positive central-charge-72 bound"),
                StatementSource.FromAuthor(ScalarFormula(true)), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Only nonnegativity, cap L=147257/27 and trace "
                    + "T=1151936965252974428/3 are assumed. Division gives "
                    + "T/L=85681261878320412/1217, with floor 70403666292785 and fractional "
                    + "part 1067/1217. Multiplying the unit-interval defect by (9/2)L squared "
                    + "gives the exact lower bound 390548675/27, which is strictly positive. "
                    + "The bounded quantity is the sum of (147257/6)k minus (9/2)k squared. "
                    + "The fractional-defect bound is proved, rather than supplied as a premise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-six-c72-matrix-certificate"),
                DeclarationHandle.Create(Module + "c72_matrix_certificate"),
                H("Trace certificate for the Hermitian Gram polynomial"),
                StatementSource.FromAuthor(MatrixFormula(false)), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite real positive semidefinite matrix K, "
                    + "the same spectral cap and exact trace imply the lower bound for the trace "
                    + "of (147257/6)K minus (9/2)K squared. Mathlib supplies Hermitian "
                    + "diagonalization, nonnegative eigenvalues and the first trace identity. "
                    + "Diagonalization also identifies the second trace with the sum of squared "
                    + "eigenvalues. In the VOA application K is M adjoint composed with M, and "
                    + "the composition H=D composed with M has this polynomial as its Gram; "
                    + "those analytic identifications are outside the finite scalar theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-six-c72-composition-nonzero"),
                DeclarationHandle.Create(Module + "c72_composition_nonzero"),
                H("The Gram composition is nonzero"),
                StatementSource.FromAuthor(MatrixFormula(true)), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let K be any finite real positive semidefinite matrix "
                    + "with trace 1151936965252974428/3, and H any rectangular real matrix "
                    + "whose Gram is (147257/6)K minus (9/2)K squared. Positivity of the Gram, "
                    + "transported through Hermitian diagonalization, forces every eigenvalue "
                    + "of K to be at most 147257/27. The scalar certificate then gives the "
                    + "exact positive lower bound for the Gram trace and proves H is nonzero. "
                    + "Neither a spectral cap nor a fractional-defect inequality is assumed "
                    + "in this composition theorem. Applying it to the actual VOA composition "
                    + "still requires the analytic Gram identity and exact trace."))),
                DescribeRole.Theorem))));

    private static Formula N(long n) => new Formula.Number(n);
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) =>
        new Formula.Relation(a, op, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Equal(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Then(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Q(long a, long b) => new Formula.Fraction(N(a), N(b));
    private static Formula Sq(Formula a) => new Formula.Power(a, N(2));
    private static Formula Bracket(Formula a) => Seq(OpenBracket, a, CloseBracket);
    private static Formula SumOn(Formula i, Formula s, Formula term) =>
        Seq(Sum, Underscore, Grp(i, Sp, InMacro, Sp, s), Sp, Seq(Open, term, Close));
    private static Formula Lower => Q(390548675, 27);
    private static Formula TraceValue => Q(1151936965252974428, 3);
    private static Formula Cap => Q(147257, 27);
    private static Formula PositiveBound(Formula value) => And(Le(Lower, value),
        Rel(N(0), FormulaRelationOperator.LessThan, value));

    private static Formula ScalarFormula(bool c72)
    {
        Formula index = F.Id("I"), s = F.Id("s"), x = F.Id("x"), i = F.Id("i");
        var value = Call("apply", x, i);
        var total = SumOn(i, s, value);
        var bounds = All("i", index, Then(Rel(i, FormulaRelationOperator.MemberOf, s),
            And(Le(N(0), value), Le(value, c72 ? Cap : N(1)))));
        Formula conclusion;
        if (c72)
        {
            var polynomial = Sub(Mul(Q(147257, 6), value), Mul(Q(9, 2), Sq(value)));
            conclusion = Then(And(bounds, Equal(total, TraceValue)),
                PositiveBound(SumOn(i, s, polynomial)));
        }
        else
        {
            var fraction = Call("fract", total);
            conclusion = Then(bounds, Le(Mul(fraction, Sub(N(1), fraction)),
                SumOn(i, s, Mul(value, Sub(N(1), value)))));
        }
        return Disp(All("I", Call("Type"), All("s", Call("Finset", index),
            All("x", Seq(index, To, Real), conclusion))));
    }

    private static Formula MatrixFormula(bool composition)
    {
        Formula n = F.Id("n"), m = F.Id("m"), k = F.Id("K"), h = F.Id("H"), i = F.Id("i");
        var polynomial = Sub(Call("smul", Q(147257, 6), k), Call("smul", Q(9, 2), Sq(k)));
        var gram = Mul(Call("conjTranspose", h), h);
        var cap = All("i", n, Le(Call("eigenvalues", k, i), Cap));
        var trace = Equal(Call("trace", k), TraceValue);
        var premise = And(Call("PosSemidef", k), And(trace,
            composition ? Equal(gram, polynomial) : cap));
        var value = Call("trace", composition ? gram : polynomial);
        var conclusion = composition
            ? And(PositiveBound(value), Rel(h, FormulaRelationOperator.NotEqual, N(0)))
            : PositiveBound(value);
        var body = All("K", Call("Matrix", n, n, Real), composition
            ? All("H", Call("Matrix", m, n, Real), Then(premise, conclusion))
            : Then(premise, conclusion));
        var instances = Seq(Bracket(Call("Fintype", n)), Comma, Sp,
            composition ? Seq(Bracket(Call("Fintype", m)), Comma, Sp) : Seq(Sp),
            Bracket(Call("DecidableEq", n)), Comma, Sp, body);
        return Disp(All("n", Call("Type"), composition
            ? All("m", Call("Type"), instances) : instances));
    }
}
