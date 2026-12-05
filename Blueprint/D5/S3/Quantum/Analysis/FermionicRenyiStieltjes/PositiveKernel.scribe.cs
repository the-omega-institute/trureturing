using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.FermionicRenyiStieltjes;

internal sealed class FermionicRenyiStieltjesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Entropy/camilolandieliens2019renyissa");

    private static Formula X(string name) => name switch
    {
        "α" => Alpha, "l" => LambdaLower, "ν" => Nu, "ι" => Iota, "Ω" => Omega, "θ" => Theta,
        _ => F.Id(name),
    };
    private static Formula Qualified(params string[] parts)
    {
        var items = new List<Formula>();
        foreach (var part in parts)
        {
            if (items.Count > 0) items.Add(Dot);
            items.Add(F.Id(part));
        }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }
    private static Formula At(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Local(string name, params Formula[] args) => At(Qualified(name), args);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Typed(Formula value, Formula type) => Parenthesized(Seq(value, Colon, Sp, type));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula All(string name, Formula body) =>
        Seq(Forall, Sp, Typed(X(name), Reals()), Comma, Sp, Parenthesized(body));
    private static Formula LambdaOf(string name, Formula body) =>
        Seq(LambdaLower, Sp, Typed(X(name), Reals()), Sp, Mapsto, Sp, Parenthesized(body));
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.And, Parenthesized(right));
    private static Formula Equal(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula LT(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula LE(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(Parenthesized(left), FormulaBinaryOperator.Add, Parenthesized(right));
    private static Formula Sub(Formula left, Formula right) => new Formula.Binary(Parenthesized(left), FormulaBinaryOperator.Subtract, Parenthesized(right));
    private static Formula Mul(Formula left, Formula right) => new Formula.Binary(Parenthesized(left), FormulaBinaryOperator.Multiply, Parenthesized(right));
    private static Formula Div(Formula left, Formula right) => new Formula.Fraction(left, right);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(Parenthesized(value), exponent);
    private static Formula LogOf(Formula value) => At(Qualified("Real", "log"), value);
    private static Formula Angle => Mul(Qualified("Real", "pi"), Alpha);
    private static Formula SinAngle => At(Qualified("Real", "sin"), Angle);
    private static Formula CosAngle => At(Qualified("Real", "cos"), Angle);
    private static Formula OrderRange(Formula body) => Imp(LT(D(0), Alpha),
        Imp(LT(Alpha, D(1)), body));
    private static Formula Ioo01 => At(Qualified("Set", "Ioo"), Typed(D(0), Reals()), D(1));
    private static Formula Integrable(Formula function, Formula domain) =>
        At(Qualified("MeasureTheory", "IntegrableOn"), function, domain, Qualified("MeasureTheory", "volume"));
    private static Formula Integral(string variable, Formula domain, Formula body) => Seq(
        new Formula.Subscript(Int, Seq(Typed(X(variable), Reals()), Sp, InMacro, Sp, domain)),
        Sp, Parenthesized(body), Thin, F.Id("d"), X(variable));

    private static Formula FunctionDefinition()
    {
        Formula l = X("l");
        return All("α", All("l", Equal(Typed(Local("renyiFunction", Alpha, l), Reals()),
            Div(LogOf(Add(Pow(Div(Add(D(1), l), D(2)), Alpha),
                Pow(Div(Sub(D(1), l), D(2)), Alpha))), Sub(D(1), Alpha)))));
    }
    private static Formula WeightDefinition()
    {
        Formula x = X("x");
        Formula squareGap = Sub(D(1), Pow(x, D(2)));
        Formula denominator = Mul(Mul(Qualified("Real", "pi"), Sub(D(1), Alpha)),
            Add(Add(Pow(Add(D(1), x), Mul(D(2), Alpha)), Pow(Sub(D(1), x), Mul(D(2), Alpha))),
                Mul(Mul(D(2), Pow(squareGap, Alpha)), CosAngle)));
        Formula numerator = Mul(Mul(Mul(D(2), Alpha), SinAngle), Pow(squareGap, Sub(Alpha, D(1))));
        return All("α", All("x", Equal(Typed(Local("renyiWeight", Alpha, x), Reals()), Div(numerator, denominator))));
    }
    private static Formula WeightPositive() => All("α", All("x", OrderRange(
        Imp(LE(D(0), X("x")), Imp(LT(X("x"), D(1)), LT(D(0), Local("renyiWeight", Alpha, X("x"))))))));
    private static Formula WeightIntegrable() => All("α", OrderRange(Integrable(Local("renyiWeight", Alpha), Ioo01)));
    private static Formula WeightMass() => All("α", OrderRange(
        Equal(Integral("x", Ioo01, Local("renyiWeight", Alpha, X("x"))), Div(Alpha, Mul(D(2), Sub(D(1), Alpha))))));
    private static Formula Representation()
    {
        Formula l = X("l");
        Formula integrand = Mul(Local("renyiWeight", Alpha, X("x")),
            LogOf(Sub(D(1), Mul(Pow(l, D(2)), Pow(X("x"), D(2))))));
        return All("α", All("l", OrderRange(Imp(LE(Local("abs", l), D(1)),
            And(Integrable(LambdaOf("x", integrand), Ioo01),
                Equal(Local("renyiFunction", Alpha, l), Add(LogOf(D(2)), Integral("x", Ioo01, integrand))))))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit positive logarithmic mixture for single-mode fermionic Renyi entropy at every order strictly between zero and one.",
        H("A positive logarithmic representation of fermionic Renyi entropy"),
        Blocks(
            Paragraph(Text("This scalar theorem supplies the kernel needed by the fermionic Gaussian conjecture in Request #1410. It does not assert the matrix strong-subadditivity theorem, the balanced-transfer theorem, or the endpoint orders zero and one. The entropy convention is the single-mode power sum in Section IV.2 of Camilo, Landi and Eliëns. The positive representation below is derived from the repository's bosonic representation; historical priority is not asserted.")),
            Describe.Lean(
                DescribeId.Create("renyi-function"), DeclarationHandle.Create(Module + ".renyiFunction"),
                H("The single-mode entropy"), StatementSource.FromAuthor(Disp(FunctionDefinition())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The physical covariance eigenvalue lies between minus one and one. The two occupation probabilities are (1+λ)/2 and (1−λ)/2. The definition uses their power sum and is even in λ."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("renyi-weight"), DeclarationHandle.Create(Module + ".renyiWeight"),
                H("The explicit logarithmic density"), StatementSource.FromAuthor(Disp(WeightDefinition())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The plus sign before the cosine term distinguishes this density from the bosonic density. Its normalization includes the factor 1/(1−α)."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weight-positive"), DeclarationHandle.Create(Module + ".weight_pos"),
                H("Strict positivity"), StatementSource.FromAuthor(Disp(WeightPositive())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Put a=(1+x)^α and b=(1−x)^α. The final denominator factor is (a+b cos(πα))²+b² sin²(πα). The second summand is positive when 0≤x<1 and 0<α<1."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-integrable"), DeclarationHandle.Create(Module + ".weight_integrable"),
                H("Integrability"), StatementSource.FromAuthor(Disp(WeightIntegrable())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Multiply the bosonic density of order β by β−1. At β=1 this scaled density is zero. The difference of the scaled densities at 2α and α, divided by 1−α, equals the explicit fermionic density. The bosonic integrability theorem therefore applies without excluding α=1/2."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-mass"), DeclarationHandle.Create(Module + ".weight_mass"),
                H("The exact mass"), StatementSource.FromAuthor(Disp(WeightMass())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The scaled bosonic mass is (β−1)/2, including its zero value at β=1. Subtracting the masses at 2α and α and dividing by 1−α gives α/(2(1−α))."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stieltjes-representation"), DeclarationHandle.Create(Module + ".stieltjes_representation"),
                H("The scalar entropy representation"), StatementSource.FromAuthor(Disp(Representation())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For 0<λ≤1 set ν=1/λ, A=(ν+1)/2 and B=(ν−1)/2. The identity A^(2α)−B^(2α)=(A^α−B^α)(A^α+B^α) subtracts the two scaled bosonic logarithmic representations. The density identity follows from the corresponding difference of squares in the Poisson denominators and the double-angle identities. The constants reduce to log 2. Replacing log(ν²−x²) by log(1−λ²x²)−2 log λ shifts the integral by its exact mass and cancels the entropy's logarithmic scale term. The existing bosonic theorem at ν=1 supplies integrability for pure modes. At α=1/2 the order-one scaled identity is identically zero, so no excluded bosonic representation is invoked. At λ=0 the integrand vanishes and the entropy is log 2. Evenness gives negative λ."))), DescribeRole.Theorem))));
}
