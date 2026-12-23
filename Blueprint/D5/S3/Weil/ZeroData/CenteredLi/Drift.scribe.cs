using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class DriftDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Drift.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite trigonometric integrals evaluate the full smooth contribution in harmonic numbers.",
        H("The exact smooth Li drift"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("angularlogcot"),
                DeclarationHandle.Create(Prefix + "angularLogCot"),
                H("AngularLogCot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real x, the angular logarithm is log(cos(x/2))-log(sin(x/2)). On (0,pi) this is log(cot(x/2)); the definition uses the total real logarithm at other points."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sinequotient"),
                DeclarationHandle.Create(Prefix + "sineQuotient"),
                H("SineQuotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural k and real x, the sine quotient is the finite cosine sum over j<k of cos((2j+1-k)x), with its integer frequency retaining negative values."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("angulardirichlet"),
                DeclarationHandle.Create(Prefix + "angularDirichlet"),
                H("AngularDirichlet"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural n and real x, the angular Dirichlet polynomial is 1+2 sum_(k<n)cos((k+1)x)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sin-mul-sinequotient"),
                DeclarationHandle.Create(Prefix + "sin_mul_sineQuotient"),
                H("Sin mul sineQuotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural k and real x, sin(x) times the finite sine quotient equals sin(kx), including k=0 and the zeros of sin(x)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-sinequotient"),
                DeclarationHandle.Create(Prefix + "continuous_sineQuotient"),
                H("Continuous sineQuotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural k the finite sine quotient is continuous on the whole real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-cos-integer"),
                DeclarationHandle.Create(Prefix + "integral_cos_integer"),
                H("Integral cos integer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every integer m, the integral from zero to pi of cos(mx) is pi when m=0, and zero otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-sinequotient"),
                DeclarationHandle.Create(Prefix + "integral_sineQuotient"),
                H("Integral sineQuotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural k, the integral from zero to pi of the sine quotient is pi when k is odd, and zero otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angularlogcot-intervalintegrable"),
                DeclarationHandle.Create(Prefix + "angularLogCot_intervalIntegrable"),
                H("AngularLogCot intervalIntegrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The angular logarithm is interval integrable between every pair of real endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angularlogcot-hasderivat"),
                DeclarationHandle.Create(Prefix + "angularLogCot_hasDerivAt"),
                H("AngularLogCot hasDerivAt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At every real x strictly between zero and pi, the angular logarithm has derivative -1/sin(x)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-sin-mul-angularlogcot"),
                DeclarationHandle.Create(Prefix + "continuous_sin_mul_angularLogCot"),
                H("Continuous sin mul angularLogCot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The function sin(x) times the angular logarithm is continuous on the entire real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-sin-nat-mul-angularlogcot"),
                DeclarationHandle.Create(Prefix + "continuous_sin_nat_mul_angularLogCot"),
                H("Continuous sin nat mul angularLogCot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural k, sin(kx) times the angular logarithm is continuous on the entire real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-angularlogcot"),
                DeclarationHandle.Create(Prefix + "integral_angularLogCot"),
                H("Integral angularLogCot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The integral from zero to pi of the angular logarithm is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-angularlogcot-cos"),
                DeclarationHandle.Create(Prefix + "integral_angularLogCot_cos"),
                H("Integral angularLogCot cos"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive natural k, the integral from zero to pi of the angular logarithm times cos(kx) is pi/k when k is odd, and zero otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("odd-reciprocal-sum"),
                DeclarationHandle.Create(Prefix + "odd_reciprocal_sum"),
                H("Odd reciprocal sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n, the sum of reciprocals 1/(k+1) over k<n with k+1 odd equals H(n)-H(floor(n/2))/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continuous-angulardirichlet"),
                DeclarationHandle.Create(Prefix + "continuous_angularDirichlet"),
                H("Continuous angularDirichlet"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n the angular Dirichlet polynomial is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-angulardirichlet"),
                DeclarationHandle.Create(Prefix + "integral_angularDirichlet"),
                H("Integral angularDirichlet"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n the integral from zero to pi of the angular Dirichlet polynomial is pi."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-angulardirichlet-mul-logcot"),
                DeclarationHandle.Create(Prefix + "integral_angularDirichlet_mul_logCot"),
                H("Integral angularDirichlet mul logCot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n, the integral from zero to pi of the angular Dirichlet polynomial times the angular logarithm is 2 pi times (H(n)-H(floor(n/2))/2)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angular-smooth-drift"),
                DeclarationHandle.Create(Prefix + "angular_smooth_drift"),
                H("Angular smooth drift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n, one divided by 2 pi times the integral from zero to pi of the angular Dirichlet polynomial times (angularLogCot(x)-log(4 pi)) equals H(n)-H(floor(n/2))/2-log(4 pi)/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("maindensity-angleheight"),
                DeclarationHandle.Create(Prefix + "mainDensity_angleHeight"),
                H("MainDensity angleHeight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every x strictly between zero and pi, mainDensity(angleHeight(x))=(angularLogCot(x)-log(4 pi))/(2 pi)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("maindensity-theta"),
                DeclarationHandle.Create(Prefix + "mainDensity_theta"),
                H("MainDensity theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every t>0, mainDensity(t)=(angularLogCot(theta(t))-log(4 pi))/(2 pi)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-image-positive"),
                DeclarationHandle.Create(Prefix + "theta_image_positive"),
                H("Theta image positive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The Cayley angle maps the positive real heights exactly onto the open interval (0,pi)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angularsmooth"),
                DeclarationHandle.Create(Prefix + "angularSmooth"),
                H("AngularSmooth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural n and real x, the smooth angular integrand is the angular Dirichlet polynomial times (angularLogCot(x)-log(4 pi)), divided by 2 pi."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("angularsmooth-intervalintegrable"),
                DeclarationHandle.Create(Prefix + "angularSmooth_intervalIntegrable"),
                H("AngularSmooth intervalIntegrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n the smooth angular integrand is interval integrable from zero to pi."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angularsmooth-pullback"),
                DeclarationHandle.Create(Prefix + "angularSmooth_pullback"),
                H("AngularSmooth pullback"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n and t>0, the absolute derivative of the Cayley angle times angularSmooth(n,theta(t)) equals K(n,t)mainDensity(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("smooth-full-integrable"),
                DeclarationHandle.Create(Prefix + "smooth_full_integrable"),
                H("Smooth full integrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n, K(n,t)mainDensity(t) is integrable on the positive real heights."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-smooth-full"),
                DeclarationHandle.Create(Prefix + "integral_smooth_full"),
                H("Integral smooth full"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n, the integral over t>0 of K(n,t)mainDensity(t) equals H(n)-H(floor(n/2))/2-log(4 pi)/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("smoothhead-tendsto"),
                DeclarationHandle.Create(Prefix + "smoothHead_tendsto"),
                H("SmoothHead tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every fixed natural n, the finite smooth head J(V,n) tends to H(n)-H(floor(n/2))/2-log(4 pi)/2 as the real cutoff V tends to infinity."))),
                DescribeRole.Theorem))));
}
