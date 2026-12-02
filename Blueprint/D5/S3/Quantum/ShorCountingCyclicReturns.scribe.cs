using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class ShorCountingCyclicReturnsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic returns in the Shor counting marginal",
        H("Cyclic returns in the Shor counting marginal"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("counting-marginal-fourier-coefficient"),
                DeclarationHandle.Create("D5/S3/Quantum/ShorCountingCyclicReturns.counting_marginal_fourier_coefficient"),
                H("Fourier coefficients count cyclic returns"),
                StatementSource.FromAuthor(FourierCoefficient()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each lag, the Fourier moment counts the fraction of input indices whose work coordinates agree after a cyclic shift. Split the count into shifts that stay within the control interval and shifts that wrap through zero. The two groups have sizes Q minus the lag and the lag. The orbit labels agree in the first group when the period divides the lag and in the second group when it divides Q minus the lag."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("counting-zero-bias"),
                DeclarationHandle.Create("D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_bias"),
                H("The zero-outcome probability and its bias"),
                StatementSource.FromAuthor(ZeroBias()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At outcome zero, add the amplitudes belonging to the same orbit label before taking a squared norm. The resulting collision count is the sum of the squared sizes of the residue classes. Dividing Q by the order gives the common part of their sizes and a remainder that counts the larger classes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("counting-zero-divisibility"),
                DeclarationHandle.Create("D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_eq_inverse_order_iff_dvd"),
                H("The uniform-residue value detects divisibility"),
                StatementSource.FromAuthor(ZeroDivisibility()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bias vanishes exactly when the remainder is zero. In that case, the order divides the control dimension and the outcome-zero probability is one over the order."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => DefinitionDsl.Id(name);
    private static Formula Call(string name, params Formula[] arguments) => DefinitionDsl.Call(name, arguments);
    private static Formula Q() => new Formula.Power(Num(2), X("n"));
    private static Formula Order() => Call("period", X("c"));
    private static Formula Marginal(Formula y) => Call("normSquared",
        Call("runQPE", Call("modularOperator", X("c")), X("n"), Call("input", X("c")), y));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Square(Formula a) => new Formula.Power(a, Num(2));
    private static Formula Divides(Formula a, Formula b) => Call("divides", a, b);
    private static Formula Indicator(Formula proposition) => Call("indicator", proposition);

    private static Formula ForCountingParameters(Formula statement) => Disp(
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("c"), X("Parameters"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), X("Nat"), statement)));

    private static Formula FourierCoefficient()
    {
        Formula lag = Call("val", X("t"));
        Formula nonWrapping = Sub(Q(), lag);
        Formula moment = Call("sum", X("y"), Call("Fin", Q()),
            Mul(Call("kernel", Q(), X("y"), X("t")), Marginal(X("y"))));
        Formula returning = Add(Mul(nonWrapping, Indicator(Divides(Order(), lag))),
            Mul(lag, Indicator(Divides(Order(), nonWrapping))));
        return ForCountingParameters(new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("t"),
            Call("Fin", Q()), DefinitionDsl.Equal(moment, Div(returning, Q()))));
    }

    private static Formula ZeroBias()
    {
        Formula remainder = Call("mod", Q(), Order());
        return ForCountingParameters(DefinitionDsl.Equal(Mul(Mul(Order(), Square(Q())), Marginal(Num(0))),
            Add(Square(Q()), Mul(remainder, Sub(Order(), remainder)))));
    }

    private static Formula ZeroDivisibility() => ForCountingParameters(new Formula.Logic(
        DefinitionDsl.Equal(Marginal(Num(0)), Div(Num(1), Order())), FormulaLogicOperator.Iff,
        Divides(Order(), Q())));
}
