using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCascadeCoordinateBoundsDocument : IScribeDocumentDefinition
{
    private const string Domain = "D5/S3/Combinatorics/SpectralGraph/";
    private const string Owner = Domain + "CtlnCascadeCoordinateBounds.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var k = F.Id("k");
        var i = F.Id("i");
        var t = F.Id("t");
        var x = F.Id("x");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var indices = App(Op("Fin"), k);
        var core = Sub(F.Id("I"), k);
        var even = Sub(F.Id("E"), k);
        var polynomial = Sub(F.Id("P"), k);
        var shift = App(Sub(F.Id("B"), k), t);
        var radius = Sub(F.Id("L"), k);
        var sizeFactor = Sub(F.Id("X"), k);
        var frequencySquared = Pow(Sub(Omega, i), D(2));
        var scale = Sub(F.Id("s"), i);
        var halfPlane = Seq(Re, Sp, t, Sp, Leq, Sp, new Formula.Negate(Fraction(D(1), k)));
        var product = Sub(Prod, Seq(i, Sp, InMacro, Sp, indices));
        var maxFactor = App(Max, Pow(new Formula.Norm(t), D(2)), frequencySquared);
        var denominator = Multiply(
            Multiply(Pow(D(4), Add(k, D(1))), Pow(k, D(2))), radius);
        var atLeastThree = Seq(D(3), Sp, Leq, Sp, k);
        var boundedShift = Seq(new Formula.Norm(t), Sp, Leq, Sp, radius);

        var denominatorStatement = new Formula.Aligned([
            Seq(Bind(Forall, k, naturals), atLeastThree, Sp, Amp, Longrightarrow, Sp,
                Bind(Exists, Omega, new Formula.TypeArrow(indices, reals))),
            Seq(Amp, Open, Bind(Forall, i, indices),
                Multiply(Fraction(D(3), D(4)), scale), Sp, Lt, Sp, frequencySquared, Sp, Lt, Sp,
                Multiply(Fraction(D(5), D(4)), scale), Close, Sp, Land),
            Seq(Amp, Equal(even, Seq(product, Open,
                Add(Pow(F.Id("X"), D(2)), frequencySquared), Close)), Sp, Land),
            Seq(Amp, Open, Bind(Forall, t, complex), halfPlane, Sp, Longrightarrow, Sp,
                Fraction(Seq(product, Sp, maxFactor), denominator), Sp, Leq, Sp,
                new Formula.Norm(App(polynomial, t)), Close)
        ]);

        var coordinateStatement = new Formula.Aligned([
            Seq(Bind(Forall, k, naturals), atLeastThree, Sp, Amp, Longrightarrow, Sp,
                Bind(Forall, t, complex), Bind(Forall, x, new Formula.TypeArrow(core, complex))),
            Seq(Amp, halfPlane, Sp, Land, Sp, boundedShift, Sp, Land, Sp,
                Equal(Multiply(shift, x), Seq(Mathbf, Grp(D(1)))), Sp, Longrightarrow),
            Seq(Amp, Bind(Forall, i, core), new Formula.Norm(Sub(x, i)), Sp, Leq, Sp,
                Multiply(Multiply(D(9), Pow(radius, D(8))), sizeFactor))
        ]);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Bounds for the CTLN cascade denominator and the coordinates of a unit-forced solution.",
            H("Denominator and coordinate bounds for the cascade"),
            Blocks(
                Paragraph(Text("For Liu’s weighted core, let "), Math(Equal(shift,
                    Subtract(Multiply(t, F.Id("I")), Sub(F.Id("T"), k)))),
                    Text(" be the shift of the effective matrix on the core index type "), Math(core),
                    Text(". The polynomial "), Math(polynomial), Text(" is "),
                    Math(Add(even, Multiply(Fraction(D(1), Multiply(D(2), k)), Seq(even, Apos)))),
                    Text(" over the complex numbers, as in Proposition 3.1, equation (5). "),
                    Ref(Source.Value)),
                Paragraph(Text("Use the coefficient ratios of the even polynomial from the frequency theorem. Set "),
                    Math(Equal(radius, Multiply(Multiply(D(1, 6), Pow(k, D(2))),
                        Sub(F.Id("U"), Subtract(k, D(1)))))),
                    Text(" and "), Math(Equal(sizeFactor, Multiply(Pow(D(3, 2), k), Pow(radius, D(4))))),
                    Text(". "), Ref(Domain + "CtlnCascadeFactors.cascadeE_frequency_bounds")),
                Describe.Lean(DescribeId.Create("ctln-cascade-denominator-bound"),
                    DeclarationHandle.Create(Owner + "cascadeP_denominator_bound"),
                    H("A denominator bound on the shifted half-plane"),
                    StatementSource.FromAuthor(Disp(denominatorStatement)),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("The paired imaginary factors give a product lower bound for the modulus of the even polynomial with denominator "),
                        Math(Multiply(Multiply(Pow(D(4), k), Pow(k, D(2))), radius)),
                        Text(". The log-derivative estimate bounds the modulus of the derivative correction factor from below by one quarter. Multiplying the two bounds gives the stated estimate for "), Math(polynomial),
                        Text(". The same frequencies work for every shift in the half-plane."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("ctln-cascade-coordinate-bound"),
                    DeclarationHandle.Create(Owner + "cascade_resolvent_coordinate_bound"),
                    H("A bound for every unit-forced coordinate"),
                    StatementSource.FromAuthor(Disp(coordinateStatement)),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("Use the lower frequency brackets to bound the normalized suffix products in the vertex-1 equation. The normalized product cancels against the product in the denominator bound after the powers of the shift are accounted for. This bounds the modulus of the vertex-1 coordinate by "),
                            Math(sizeFactor), Text(". "),
                            Ref(Domain + "CtlnCascade.cascade_resolvent_coordinate")),
                        Paragraph(Text("The shifted level sums satisfy a recurrence with nondecreasing multiplier moduli. Propagate from the base while the moduli are at most one and from the hub end where they exceed one. The resulting unshifted level sums have modulus at most "),
                            Math(Multiply(Multiply(D(5), Pow(radius, D(6))), sizeFactor)),
                            Text(". Substitution into the unit-forced rows then gives the bound at every core vertex."))),
                    DescribeRole.Theorem))));
    }

    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Fraction(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Bind(Formula quantifier, Formula variable, Formula type) =>
        Seq(quantifier, Sp, variable, Colon, Sp, type, Comma, Sp);
}
