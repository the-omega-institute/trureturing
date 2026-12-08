using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class QPECircularTailThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact inclusive circular QPE thresholds", H("Exact inclusive circular QPE thresholds"), Blocks(
            Result("circular-kernel", "probability_circular_kernel", "Circular form of the QPE kernel", Kernel(),
                "For Q = 2^n, write a for the UnitAddCircle norm of Q times the phase and d for the circular distance to the outcome. The probability at d = 0 is one. At d > 0 it is the square of sin(πa) divided by Q sin(πd). The formula follows from the existing inverse Fourier geometric sum and the invariance of absolute sine under integer shifts of its argument in turns."),
            Result("unit-tail", "circularTail_eq_one_iff", "Exactly when the bad event has all the mass", UnitTail(),
                "The least label distance in grid units is a. Lifting any label to its nearest integer representative gives a lower bound of a. Conversely, reducing the nearest integer to Q times the phase modulo Q supplies a label that realizes a. Its probability is positive by the nearest-grid lower bound. Consequently the inclusive bad event has mass one exactly when Qε ≤ a. For 0 < Qε ≤ 1/2, these offsets give all maximizers."),
            Result("two-label-tail", "circularTail_two", "Exact inclusive tail for two labels", TwoTail(),
                "For Q = 2 the nearest distance is a/2 and the farther distance is (1 − a)/2. The tail is one when both enter, sin²(πa/2) when only the farther label enters, and zero when neither enters. Both tests include equality."),
            Result("two-label-maximum", "circularTail_two_middle", "Two-label radius-boundary maximum", TwoMaximum(),
                "For 1/4 < ε < 1/2 the maximum is sin²(π(1/2 − ε)), achieved exactly when a = 1 − 2ε, for example at phase 1/2 − ε. The sine square is strictly increasing over the relevant folded interval up to that boundary. At ε = 1/3, phase 1/3 has mass 1/4 and the grid midpoint phase 1/4 has mass zero."),
            Result("even-grid-fold", "evenGrid_fold", "Exact ordering of the even-grid labels", null,
                "For Q = 2M with M positive, write Qθ as its rounded integer plus a signed offset of absolute value a ≤ 1/2. Arrange the residues in the order 0, +1, −1, …, +(M − 1), −(M − 1), +M. Negate these residues when the offset is negative and add the rounded integer modulo Q. This gives a permutation of the physical labels. Translation preserves the Fourier amplitude and reflection conjugates it. The circle distances in grid units are a, 1 − a, 1 + a, …, M − a. Distinct ranks tie precisely at consecutive ranks, at a = 0 if the earlier rank is odd and a = 1/2 if it is even. Ranks start at zero."),
            Result("fixed-count-tail", "circularTail_eq_evenGridFixedTail", "Inclusive tail as a fixed-count sum", null,
                "For Q = 2^(n + 1), count the ordered distances in grid units that are strictly below Qε. If this count is N, the actual tail is the Fourier mass of all ranks at least N at phase a/Q. The strict test on good ranks includes every distance equal to Qε in the tail."),
            Result("fixed-count-kernel", "evenGridFixedTail_eq_kernel", "Sine kernel at each retained rank", null,
                "For 0 ≤ a ≤ 1/2 and any N, sum over ranks at least N. At a retained rank of circular distance d, use weight one if d = 0 and the square of sin(πa) divided by Q sin(πd) otherwise. Here d is the corresponding ordered distance in grid units divided by Q."),
            Paragraph(Text("The definitions are the single-eigenphase inverse Fourier probability and the inclusive UnitAddCircle event of Quantum Geometry Appendix K.1. The uniform upper estimate in "), Ref("D5/S3/Quantum/QPECircularTail"), Text(" uses the same event. Chappell et al., arXiv:1102.0108v2, equations (12)–(20), use a strict failure event and a symmetric integer window, with a midpoint calculation based on a Taylor expansion. The two-label radius-boundary maximum concerns the inclusive circular window."))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Quantum/QPECircularTail")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Quantum/ShorCountingMarginal")),
        ]));

    private static DocumentBlock Result(string id, string name, string title, Formula? statement, string detail) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create("D5/S3/Quantum/QPECircularTailThreshold." + name),
            H(title), statement is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(detail))), DescribeRole.Theorem);

    private static Formula N => DefinitionDsl.Id("n");
    private static Formula Theta => DefinitionDsl.Id("theta");
    private static Formula Epsilon => DefinitionDsl.Id("epsilon");
    private static Formula Q => new Formula.Power(Num(2), N);
    private static Formula Half => Div(Num(1), Num(2));
    private static Formula Offset(Formula q) => Call("foldedOffset", q, Theta);
    private static Formula Tail(Formula n) => Call("circularTail", n, Theta, Epsilon);
    private static Formula Sin(Formula x) => Call("sin", Multiply(DefinitionDsl.Id("pi"), x));
    private static Formula Square(Formula x) => new Formula.Power(x, Num(2));
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) =>
        new Formula.Relation(a, op, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThan, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(a, op, b);
    private static Formula All(Formula f, params (string Name, Formula Type)[] xs)
    {
        for (var i = xs.Length - 1; i >= 0; --i)
            f = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(xs[i].Name), xs[i].Type, f);
        return f;
    }
    private static Formula Kernel()
    {
        var label = DefinitionDsl.Id("j");
        var d = Call("circularDistance", Q, Theta, label);
        return All(Equal(Call("probability", Q, Theta, label),
            Call("ite", Equal(d, Num(0)), Num(1), Square(Div(Sin(Offset(Q)), Multiply(Q, Sin(d)))))),
            ("n", DefinitionDsl.Id("Nat")), ("theta", DefinitionDsl.Id("Real")), ("j", Call("Fin", Q)));
    }
    private static Formula UnitTail() => All(Logic(Equal(Tail(N), Num(1)), FormulaLogicOperator.Iff,
        Le(Multiply(Q, Epsilon), Offset(Q))), ("n", DefinitionDsl.Id("Nat")), ("theta", DefinitionDsl.Id("Real")), ("epsilon", DefinitionDsl.Id("Real")));
    private static Formula TwoTail()
    {
        var a = Offset(Num(2));
        var r = Multiply(Num(2), Epsilon);
        return All(Equal(Tail(Num(1)), Call("ite", Le(r, a), Num(1),
            Call("ite", Le(r, Sub(Num(1), a)), Square(Sin(Div(a, Num(2)))), Num(0)))),
            ("theta", DefinitionDsl.Id("Real")), ("epsilon", DefinitionDsl.Id("Real")));
    }
    private static Formula TwoMaximum()
    {
        var mass = Square(Sin(Sub(Half, Epsilon)));
        var tail = Tail(Num(1));
        var a = Offset(Num(2));
        var equality = Logic(Equal(tail, mass), FormulaLogicOperator.Iff,
            Equal(a, Sub(Num(1), Multiply(Num(2), Epsilon))));
        var result = Logic(Le(tail, mass), FormulaLogicOperator.And, equality);
        var bounded = Logic(Lt(Epsilon, Half), FormulaLogicOperator.Implies, result);
        return All(Logic(Lt(Div(Num(1), Num(4)), Epsilon), FormulaLogicOperator.Implies, bounded),
            ("theta", DefinitionDsl.Id("Real")), ("epsilon", DefinitionDsl.Id("Real")));
    }
}
