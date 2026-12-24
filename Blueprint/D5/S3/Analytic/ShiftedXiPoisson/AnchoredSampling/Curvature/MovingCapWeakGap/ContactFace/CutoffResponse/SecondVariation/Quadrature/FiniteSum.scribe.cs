using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature;

internal sealed class FiniteSumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/FiniteSum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite quadrature of the second polar variation",
        H("Finite quadrature of the second polar variation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-sign-polar-mass-finite-quadrature-on-ray"),
                DeclarationHandle.Create(Module + ".fixed_sign_polar_mass_finite_quadrature_on_ray"),
                H("Exact finite formula for the second derivative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume the radial numerator vanishes at ρ. Along a fixed ray through the contact point, use twice continuously differentiable contact, reference and face-level germs with their contact values. The theorem evaluates the second derivative of the fixed-sign polar mass at zero whenever the radial search window extends beyond √a.")),
                    Paragraph(Text("Differentiate the polar cutoff equation at its contact root √a. Its radial derivative is 2√a. Substitute the first and second radial derivatives into the derivative of the amplitude. The resulting integrand, at fixed angle, is a linear combination of z², z³, z⁴ and β²z². Integrate β using the nodes 0 and 1 with weights 2/3 and 1/3. Integrate z using nodes 1/3, 2/3 and 1 with weights 9/40, 9/20 and 13/120.")),
                    Paragraph(Text("The remaining angle dependence has total degree at most seven in cosine and sine. Reflection cancels the even sine powers. Substitution of x=cos θ changes the odd part into a polynomial evaluated exactly by the four-point Gauss–Legendre rule. For the germs furnished by the signed volume expansion, half this finite expression gives the zero-cutoff coefficient. The sign on the cancelling ray depends on the actual chart derivatives, whose evaluation remains open."))),
                DescribeRole.Theorem)),
        []));
}
