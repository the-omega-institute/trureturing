using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class LatitudePolygonPhaseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/LatitudePolygonPhase.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The phase of a regular polygon on a circle of latitude is monotone in the number of vertices, "
        + "and its distance to the phase of the circle is an explicit integral.",
        H("Phase of a Latitude Polygon"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("latitude-step-phase"),
                DeclarationHandle.Create(Module + "stepPhase"),
                H("Phase of one step"),
                StatementSource.FromAuthor(Disp(Seq(Step(t, x), Eq, Call("arg", Overlap())))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix t between 0 and 1. The unit vectors with amplitudes √(1−t) and √t·e^(iφ) form a circle of "
                    + "latitude on the Bloch sphere, and 1−t+t·e^(ix) is the inner product of two of them whose "
                    + "azimuths differ by x. The argument is the principal one, with values in (−π, π]."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("latitude-polygon-phase"),
                DeclarationHandle.Create(Module + "polygonPhase"),
                H("Phase of the regular polygon"),
                StatementSource.FromAuthor(Disp(Seq(Polygon(t, n), Eq, n, Sp, Step(t, Angle())))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/QuantumGeometry/facchi1999berryzeno")),
                Blocks(
                    Paragraph(Text(
                    "For an integer N this is the sum of the N equal step phases of the regular N-gon on the circle. "
                    + "The definition makes sense for every real N.")),
                    Paragraph(
                        Text(
                            "With cos Θ = 1−2t this is the phase π − N·arctan(cos Θ·tan(π/N)) that Facchi, Klein, "
                            + "Pascazio and Schulman (Phys. Lett. A 257 (1999) 232, eqs. (2.8) and (2.11)) compute for N "
                            + "projections around a circle of latitude; twice this number is the solid angle of the regular "
                            + "N-gon with geodesic sides. The inner product of two latitude vectors is computed in Lean as "),
                        Ref("D5/S3/Quantum/Information/BargmannImaginaryMaximizers.latitude_dot"),
                        Text("."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("latitude-polygon-defect"),
                DeclarationHandle.Create(Module + "polygonPhase_defect"),
                H("Exact defect from the phase of the circle"),
                StatementSource.FromAuthor(Defect()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The identity holds for every real t; the values 0 ≤ t ≤ 1 are the ones that describe states. "
                        + "The case t = 1/2 and N = 2 is excluded because the inner product of consecutive vectors is then 0. "
                        + "Everywhere else on the stated range the denominator, which is the squared modulus of "
                        + "1−t+t·e^(iu), is positive on the interval of integration.")),
                    Paragraph(Text(
                        "For 0 < u < π the overlap is not real when t ≠ 0 and equals 1 when t = 0, so it avoids the "
                        + "negative real axis and its argument is differentiable. Along the arc its derivative is "
                        + "t minus t(1−t)(1−2t) times the integrand. The argument is also continuous at the ends of the arc. At u = π with t > 1/2 the overlap reaches the negative real "
                        + "axis from above, the side on which the principal argument is continuous. The fundamental theorem "
                        + "of calculus on [0, 2π/N] and multiplication by N give the identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("latitude-polygon-trichotomy"),
                DeclarationHandle.Create(Module + "polygonPhase_trichotomy"),
                H("Monotonicity trichotomy"),
                StatementSource.FromAuthor(Trichotomy()),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/QuantumGeometry/heppes1967hidespheres")),
                Blocks(
                    Paragraph(Text(
                        "M and N range over real numbers. For t = 1/2 the value N = 2 is excluded for the reason given above.")),
                    Paragraph(Text(
                        "Rescaling the integral in the defect identity to the unit interval turns N times the integral over "
                        + "[0, 2π/N] into 2π times the integral over s in [0, 1] of the integrand at 2πs/N. The integrand is "
                        + "strictly increasing on [0, π], so this quantity strictly decreases as N grows. The sign of 1−2t "
                        + "then decides the direction in which the polygon phase moves, and for t = 1/2 the defect is 0.")),
                    Paragraph(Text(
                        "The monotonicity is known. Heppes (Canad. J. Math. 19 (1967) 413, p. 414), outlining a method of "
                        + "L. Fejes Tóth, states without proof that the area 2π − 2k·arctan(cos r·tan(π/k)) of the regular "
                        + "k-gon inscribed in a spherical cap of radius r is a concave monotone function of k. With "
                        + "cos r = 1−2t this area is twice the polygon phase, which gives the case t < 1/2; the case "
                        + "t > 1/2 follows by exchanging t and 1−t. The proof here is an independent one through the "
                        + "integral identity. In the sources consulted the integral form of the defect was not found; no "
                        + "priority is claimed for it."))),
                DescribeRole.Theorem))));

    private static readonly Formula t = F.Id("t");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula n = F.Id("N");
    private static readonly Formula m = F.Id("M");
    private static readonly Formula u = F.Id("u");

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Half() => new Formula.Fraction(D(1), D(2));

    private static Formula Angle() => new Formula.Fraction(Seq(D(2), Pi), n);

    private static Formula Step(Formula population, Formula angle) =>
        Call("stepPhase", population, angle);

    private static Formula Polygon(Formula population, Formula count) =>
        Call("polygonPhase", population, count);

    private static Formula Overlap() =>
        Seq(D(1), Minus, t, Plus, t, Sp, F.Id("e"), Caret, Grp(F.Id("i"), x));

    private static Formula OneMinusCos() => Seq(D(1), Minus, Call("cos", u));

    private static Formula Between() =>
        Seq(D(0), Sp, Lt, Sp, t, Sp, Lt, Sp, D(1));

    private static Formula Defect() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, t, Comma, Sp, n, Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp,
            D(2), Sp, Le, Sp, n, Sp, Land, Sp,
            Neg, Open, t, Eq, Half(), Sp, Land, Sp, n, Eq, D(2), Close, Sp, Rightarrow),
        Seq(D(2), Pi, Sp, t, Minus, Polygon(t, n), Eq,
            n, Sp, t, Open, D(1), Minus, t, Close, Open, D(1), Minus, D(2), t, Close,
            Int, Underscore, Grp(D(0)), Caret, Grp(D(2), Pi, Slash, n),
            new Formula.Fraction(OneMinusCos(),
                Seq(D(1), Minus, D(2), t, Open, D(1), Minus, t, Close, Open, OneMinusCos(), Close)),
            Thin, F.Id("d"), u),
    ]));

    private static Formula Ordered() =>
        Seq(Forall, Sp, m, Comma, Sp, n, Comma, Sp, D(2), Sp, Le, Sp, m, Sp, Lt, Sp, n, Sp, Rightarrow, Sp);

    private static Formula Trichotomy() => Disp(new Formula.Aligned([
        Seq(Forall, Sp, t, Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp, Between(), Sp, Rightarrow),
        Seq(Open, t, Sp, Lt, Sp, Half(), Sp, Rightarrow, Sp, Ordered(),
            Polygon(t, m), Sp, Lt, Sp, Polygon(t, n), Close, Sp, Land),
        Seq(Open, t, Eq, Half(), Sp, Rightarrow, Sp, Forall, Sp, n, Comma, Sp, D(2), Sp, Lt, Sp, n, Sp,
            Rightarrow, Sp, Polygon(t, n), Eq, Pi, Close, Sp, Land),
        Seq(Open, Half(), Sp, Lt, Sp, t, Sp, Rightarrow, Sp, Ordered(),
            Polygon(t, n), Sp, Lt, Sp, Polygon(t, m), Close),
    ]));
}
