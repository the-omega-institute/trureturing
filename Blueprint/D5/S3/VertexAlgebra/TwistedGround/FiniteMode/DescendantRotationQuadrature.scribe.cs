using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.FiniteMode;

internal sealed class DescendantRotationQuadratureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative Angular Contour Fourier Extraction",
        H("Relative Angular Contour Fourier Extraction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("contour-response-fourier"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/DescendantRotationQuadrature.contourResponse_fourier"),
                H("Exact Fourier extraction of the independently defined response"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let T be positive, let A and M be continuous complex angular densities, and let A be T-periodic. Define mean(f)=T inverse times the integral from 0 to T, chi_n(x)=exp(2*pi*i*n*x/T), a_n=mean(chi_(-n)*A), and b_n=mean(chi_(-n)*M). The independently defined relative response is Lambda(delta)=mean_theta A(theta-delta)*M(theta). Then mean_delta chi_n(delta)*Lambda(delta)=a_n*b_(-n), for every integer n. Thus the positive sign on the response selects its Fourier index -n in the usual negative-sign convention. Periodicity of M is allowed but is not needed for this identity.")),
                    Paragraph(Text("The proof establishes continuity and integrability on the compact angular rectangle, applies Mathlib's intervalIntegral_intervalIntegral_swap, substitutes x=theta-delta using intervalIntegral.integral_comp_sub_left, and removes the shifted interval using Function.Periodic.intervalIntegral_add_eq. The coefficient product is derived from the integral and is not an assumed expansion. These are classical Fubini and periodic substitution arguments; no literature novelty is claimed.")),
                    Paragraph(Text("For normalized densities restricted to a fixed contour z=s*exp(2*pi*i*theta/T), dz/(2*pi*i*z)=dtheta/T and the relative rotation is exp(-2*pi*i*delta/T). This explains the angular contour interpretation; the theorem itself assumes only the stated angular functions. A two-radius Cauchy majorant, infinite Laurent inversion, finite sampling tails, and the operator heat bound require further analysis. The original H30 opposite collar, K23 ordinary collar, coupon and marked attachment are not identified by this result. The intended twisted puncture excitation is exactly 5/3; this theorem supplies no heat normalization or original Q134 closure."))),
                DescribeRole.Theorem))));
}
