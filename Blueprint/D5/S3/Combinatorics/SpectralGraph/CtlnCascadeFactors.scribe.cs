using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCascadeFactorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var k = F.Id("k");
        var i = F.Id("i");
        var j = F.Id("j");
        var x = F.Id("X");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var indices = new Formula.Apply(Op("Fin"), [k]);
        var family = new Formula.TypeArrow(indices, reals);
        var even = Sub(F.Id("E"), k);
        var scale = Sub(F.Id("s"), j);
        var amplifier = Sub(F.Id("M"), k);
        var weight = Sub(F.Id("U"), j);
        var radius = Sub(Rho, i);
        var frequency = Sub(Omega, i);
        var frequencySquared = Pow(frequency, D(2));
        var next = Add(i, D(1));
        var topWeight = Sub(F.Id("U"), Subtract(k, D(1)));
        var maxSquared = Multiply(Multiply(D(1, 6), Pow(k, D(2))), topWeight);
        var imaginary = Multiply(Seq(Mathrm, Grp(F.Id("i"))), frequency);
        var factors = Seq(Sub(Prod, Seq(i, Sp, InMacro, Sp, indices)),
            Open, Subtract(x, imaginary), Close, Open, Add(x, imaginary), Close);

        var statement = new Formula.Aligned([
            Seq(Bind(Forall, k, naturals), D(3), Sp, Leq, Sp, k, Sp, Amp, Longrightarrow, Sp,
                Bind(Exists, Seq(Rho, Comma, Sp, Omega), family)),
            Seq(Amp, Open, Bind(Forall, i, indices),
                Multiply(Fraction(D(3), D(4)), Sub(F.Id("s"), i)), Sp, Lt, Sp, radius, Sp, Lt, Sp,
                Multiply(Fraction(D(5), D(4)), Sub(F.Id("s"), i)), Close, Sp, Land),
            Seq(Amp, Open, Bind(Forall, i, indices), Equal(frequency, Seq(Sqrt, Grp(radius))),
                Sp, Land, Sp, Equal(frequencySquared, radius), Close, Sp, Land),
            Seq(Amp, Open, Bind(Forall, i, indices), D(4), Sp, Lt, Sp, frequency, Close, Sp, Land),
            Seq(Amp, Open, Bind(Forall, i, indices), next, Sp, Lt, Sp, k, Sp, Longrightarrow, Sp,
                Multiply(D(1, 6), frequency), Sp, Lt, Sp, Sub(Omega, next), Close, Sp, Land),
            Seq(Amp, Open, Bind(Forall, i, indices), frequencySquared, Sp, Leq, Sp, maxSquared,
                Close, Sp, Land, Sp, Equal(even, factors))
        ]);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Paired imaginary factors and quantitative frequency bounds for the weighted CTLN cascade.",
            H("Separated frequencies of the even cascade polynomial"),
            Blocks(
                Paragraph(Text("Use the even polynomial "), Math(even),
                    Text(" over the complex numbers from Proposition 3.1, equation (5), of Liu’s arXiv:2612.00072v2. The scale ratio is 1024 and the amplifier is "),
                    Math(Equal(amplifier, Pow(D(1, 0, 2, 4), Subtract(k, D(2))))),
                    Text(". With k fixed, "), Math(weight),
                    Text(" is the cascade level weight, including the amplified bottom weight at level one. The ratio "),
                    Math(scale), Text(" of the coefficients at degrees j and j + 1 before substituting "),
                    Math(Pow(x, D(2))), Text(" is "), Math(amplifier), Text(" at j = 0 and "),
                    Math(Multiply(Fraction(Add(j, D(1)), j), weight)),
                    Text(" for 1 ≤ j < k. This is Liu’s coefficient ratio indexed from zero. "),
                    Ref(Source.Value)),
                Describe.Lean(DescribeId.Create("ctln-cascade-frequency-bounds"),
                    DeclarationHandle.Create(Owner + "cascadeE_frequency_bounds"),
                    H("Frequency brackets and paired linear factors"),
                    StatementSource.FromAuthor(Disp(statement)),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("Here i ranges over zero-based indices, and the upright imaginary unit in the factors is the complex square root of −1. Consecutive coefficient ratios increase by a factor of at least 768. The separated-polynomial factorization brackets one positive squared frequency per ratio by opposite signs at the two endpoints. Substituting the square of the indeterminate gives the quadratic factors. The strict brackets and the geometric weights give the frequency estimates, and each quadratic splits at the two imaginary roots."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Fraction(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Bind(Formula quantifier, Formula variable, Formula type) =>
        Seq(quantifier, Sp, variable, Colon, Sp, type, Comma, Sp);
}
