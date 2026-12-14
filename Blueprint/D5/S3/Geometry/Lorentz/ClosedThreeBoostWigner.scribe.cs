using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class ClosedThreeBoostWignerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed rotation for a closed path of three planar boosts.",
        H("Closed three-boost Wigner rotation"),
        Blocks(
            Paragraph(Text("In Chapter 17.3 the positive left polar factor of the forward spin matrix " +
                "has half-trace equal to the phase radius. The inverse factor acts on the left as the " +
                "return leg. Write φ for the signed spin-plane half-angle and Ω = 2φ for the " +
                "physical angle. Return rapidity c is calibrated by radius = cosh(c/2).")),
            Result("return_rotation", "Rotation after the return",
                "For any real a, b, and θ, let Q be the positive left polar factor of the ordered " +
                "two-boost product M. Then Q is positive definite, det Q = 1, and tr Q is twice " +
                "the phase radius. The signed half-angle satisfies |φ| < π/2 and Q⁻¹M is the " +
                "spin-plane rotation by φ."),
            Result("signed_slice", "Fixed return rapidity and principal half-angle",
                "For real P, c, and φ, write C = cosh((P−c)/2) and r = cosh(c/2). There exist " +
                "real a, b, and θ with a, b, c ≥ 0, a+b+c = P, radius = r, and half-angle φ " +
                "if and only if c ≥ 0, 2c ≤ P, |φ| < π/2, and r²+C ≤ (C+1)r cos φ. " +
                "The phase disk at forward sum P−c is intersected with the circle of radius r."),
            Result("signed_slice_interval", "Fixed return rapidity and physical angle",
                "For real P, c, and Ω, use the same C and r. There exist real a, b, and θ with " +
                "a, b, c ≥ 0, a+b+c = P, radius = r, and physical angle Ω if and only if " +
                "c ≥ 0, 2c ≤ P, and |Ω| ≤ 2 arccos((r²+C)/((C+1)r))."),
            Result("inverse_slice", "The strict slice has an exact inverse",
                "Let P, c, φ, a, b, and θ be real, with c ≥ 0, 2c < P, |φ| < π/2, " +
                "a+b+c = P, and r²+C ≤ (C+1)r cos φ. Put s = P−c, x = r cos φ, " +
                "y = r sin φ, D = x−y²/(C−x), d = 2 arcosh D, A = (C+D)/2, and B = (C−D)/2. " +
                "Then B > 0. The phase radius is r and the half-angle is φ if and only if " +
                "(a,b) is ((s+d)/2,(s−d)/2) in either order, cos θ = (x−A)/B, and sin θ = y/B."),
            Result("right_tip_slice", "The right-tip fiber",
                "For real P, c, φ, a, b, and θ with a, b ≥ 0, 2c = P and a+b+c = P, " +
                "the phase radius is cosh(c/2) and its half-angle is φ if and only if " +
                "φ = 0 and at least one of a = 0, b = 0, or cos θ = 1 holds."),
            Result("total_interval", "Sharp signed interval at total budget",
                "For real P and Ω, put R = cosh(P/6). There exist real a, b, c, and θ with " +
                "a, b, c ≥ 0, a+b+c = P, radius = cosh(c/2), and physical angle Ω if and only if " +
                "P ≥ 0 and |Ω| ≤ 2 arccos((3R²−1)/(2R³)). Every angle in this interval is attained " +
                "with c = P/3. For positive P, the fixed-return lower cosine decreases up to c = P/3 " +
                "and increases thereafter on the feasible interval."),
            Result("endpoint_equality", "Equality at the two signed endpoints",
                "For real P, a, b, c, and θ with a, b, c ≥ 0, a+b+c = P, and radius = cosh(c/2), " +
                "the magnitude of the physical rotation equals 2 arccos((3R²−1)/(2R³)) if and only if " +
                "a = b = c = P/3. At positive budget the strict slice is then at the disk boundary " +
                "and its inner endpoint is one. At zero budget the three rapidities and the angle vanish."),
            Result("endpoint_arctan", "Equivalent quarter-angle expression",
                "For P ≥ 0, the endpoint magnitude is also " +
                "4 arctan √(tanh(P/4)tanh(P/12)³). The triple-angle hyperbolic identities " +
                "give the square of the quarter-angle tangent, and the principal arccosine " +
                "selects the double angle of the nonnegative arctangent.", EndpointFormula()))));

    private static Formula EndpointFormula()
    {
        var p = F.Id("P");
        var r = Call("cosh", new Formula.Fraction(p, D(6)));
        var cosine = new Formula.Fraction(
            Subtract(Multiply(D(3), new Formula.Power(r, D(2))), D(1)),
            Multiply(D(2), new Formula.Power(r, D(3))));
        var product = Multiply(Call("tanh", new Formula.Fraction(p, D(4))),
            new Formula.Power(Call("tanh", new Formula.Fraction(p, D(1, 2))), D(3)));
        var equality = Equal(Multiply(D(2), Call("arccos", cosine)),
            Multiply(D(4), Call("arctan", Call("sqrt", product))));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("P"),
            Seq(Mathbb, Grp(F.Id("R"))),
            new Formula.Logic(new Formula.Relation(D(0), FormulaRelationOperator.LessThanOrEqual, p),
                FormulaLogicOperator.Implies, equality));
    }

    private static DocumentBlock Result(string name, string title, string statement, Formula? formula = null) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')), DeclarationHandle.Create(Prefix + name),
            H(title), formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
