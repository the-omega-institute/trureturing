using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class DensityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Density.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Cayley substitution preserves exact Fourier integrals and weighted square energies.",
        H("Fourier densities for head and tail heights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("angleheight"),
                DeclarationHandle.Create(Prefix + "angleHeight"),
                H("AngleHeight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real x, the inverse height coordinate is t(x)=1/(2 tan(x/2))."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("measurable-angleheight"),
                DeclarationHandle.Create(Prefix + "measurable_angleHeight"),
                H("Measurable angleHeight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The inverse height coordinate is measurable on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angleheight-pos"),
                DeclarationHandle.Create(Prefix + "angleHeight_pos"),
                H("AngleHeight pos"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The inverse height coordinate is positive for every x strictly between zero and pi."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angleheight-theta"),
                DeclarationHandle.Create(Prefix + "angleHeight_theta"),
                H("AngleHeight theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive height t, applying the inverse coordinate to theta(t) returns t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-angleheight"),
                DeclarationHandle.Create(Prefix + "theta_angleHeight"),
                H("Theta angleHeight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For x strictly between zero and pi, the Cayley angle of the inverse height is x."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-image-ioi"),
                DeclarationHandle.Create(Prefix + "theta_image_Ioi"),
                H("Theta image Ioi"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0, theta maps the strict height tail (U,infinity) exactly onto the open interval (0,theta(U))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tailangledensity"),
                DeclarationHandle.Create(Prefix + "tailAngleDensity"),
                H("TailAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a complex amplitude W, real U and real x, the tail density is D(t(x)) times W(t(x)) on (0,theta(U)), and zero outside that open interval."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("measurable-tailangledensity"),
                DeclarationHandle.Create(Prefix + "measurable_tailAngleDensity"),
                H("Measurable tailAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every measurable complex amplitude W and real cutoff U, its tail angle density is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tailangledensity-theta"),
                DeclarationHandle.Create(Prefix + "tailAngleDensity_theta"),
                H("TailAngleDensity theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0 and t>U, the tail angle density at theta(t) equals D(t) times W(t), for every complex amplitude W."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-tailangledensity"),
                DeclarationHandle.Create(Prefix + "integral_tailAngleDensity"),
                H("Integral tailAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0, every natural n and every complex amplitude W, the integral over (0,theta(U)) of its tail density times exp(i n x) equals the integral over (U,infinity) of W(t) q(t) to the nth power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-sq-tailangledensity"),
                DeclarationHandle.Create(Prefix + "integral_sq_tailAngleDensity"),
                H("Integral sq tailAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0 and every complex amplitude W, the squared norm integral of its tail density over (0,theta(U)) equals the integral over (U,infinity) of D(t) times the squared norm of W(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integrable-sq-tailangledensity-iff"),
                DeclarationHandle.Create(Prefix + "integrable_sq_tailAngleDensity_iff"),
                H("Integrable sq tailAngleDensity iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0 and every complex amplitude W, the squared tail density is integrable on (0,theta(U)) if and only if D(t) times the squared norm of W(t) is integrable on (U,infinity)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-image-ioo"),
                DeclarationHandle.Create(Prefix + "theta_image_Ioo"),
                H("Theta image Ioo"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0, theta maps (0,U) exactly onto (theta(U),pi)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-angle-head"),
                DeclarationHandle.Create(Prefix + "integral_angle_head"),
                H("Integral angle head"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0, every natural n and every complex amplitude W, the integral over (theta(U),pi) of D(t(x))W(t(x))exp(i n x) equals the integral over (0,U) of W(t)q(t) to the nth power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tailangledensity-eq-zero"),
                DeclarationHandle.Create(Prefix + "tailAngleDensity_eq_zero"),
                H("TailAngleDensity eq zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The tail density vanishes at every point outside its open support (0,theta(U)), including its two endpoints, for all complex W and real U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intervalintegral-tailangledensity"),
                DeclarationHandle.Create(Prefix + "intervalIntegral_tailAngleDensity"),
                H("IntervalIntegral tailAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0 and every natural n, integration of the tail density times exp(i n x) over the complete interval from -pi to pi equals the strict height-tail integral of W(t)q(t) to the nth power. W is any complex amplitude."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intervalintegral-sq-tailangledensity"),
                DeclarationHandle.Create(Prefix + "intervalIntegral_sq_tailAngleDensity"),
                H("IntervalIntegral sq tailAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0 and any complex amplitude W, the squared norm integral of its tail density over the interval from -pi to pi equals the weighted squared norm integral over the strict height tail."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("memlp-tailangledensity"),
                DeclarationHandle.Create(Prefix + "memLp_tailAngleDensity"),
                H("MemLp tailAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If U>0, W is measurable and D(t) times the squared norm of W(t) is integrable above U, then its tail angle density belongs to L2 on (-pi,pi]."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("headangledensity"),
                DeclarationHandle.Create(Prefix + "headAngleDensity"),
                H("HeadAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a complex amplitude W and real U, the head density is D(t(x))W(t(x)) on (theta(U),pi), and zero outside that open interval."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("measurable-headangledensity"),
                DeclarationHandle.Create(Prefix + "measurable_headAngleDensity"),
                H("Measurable headAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every measurable complex amplitude W and real U, its head angle density is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("headangledensity-theta"),
                DeclarationHandle.Create(Prefix + "headAngleDensity_theta"),
                H("HeadAngleDensity theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For 0<t<U, the head angle density at theta(t) equals D(t)W(t), for every complex amplitude W."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intervalintegral-headangledensity"),
                DeclarationHandle.Create(Prefix + "intervalIntegral_headAngleDensity"),
                H("IntervalIntegral headAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0 and every natural n, the Fourier integral of the head angle density over the interval from -pi to pi equals the height integral of W(t)q(t) to the nth power over (0,U)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intervalintegral-sq-headangledensity"),
                DeclarationHandle.Create(Prefix + "intervalIntegral_sq_headAngleDensity"),
                H("IntervalIntegral sq headAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For U>0 and every complex amplitude W, the squared norm integral of its head density over the interval from -pi to pi equals the integral over (0,U) of D(t) times the squared norm of W(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("memlp-headangledensity"),
                DeclarationHandle.Create(Prefix + "memLp_headAngleDensity"),
                H("MemLp headAngleDensity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If U>0, W is measurable and D(t) times the squared norm of W(t) is integrable on (0,U), then its head angle density belongs to L2 on (-pi,pi]."))),
                DescribeRole.Theorem))));
}
