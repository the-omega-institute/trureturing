using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class AngleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Angle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cayley coordinates turn paired zero kernels into finite trigonometric polynomials.",
        H("The Cayley angle and paired kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cayleydenom"),
                DeclarationHandle.Create(Prefix + "cayleyDenom"),
                H("CayleyDenom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real height t, D(t)=t squared plus one quarter."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("theta"),
                DeclarationHandle.Create(Prefix + "theta"),
                H("Theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real height t, theta(t)=pi-2 arctan(2t)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cayleydenom-pos"),
                DeclarationHandle.Create(Prefix + "cayleyDenom_pos"),
                H("CayleyDenom pos"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "D(t) is strictly positive for every real t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-eq-arctan-inv"),
                DeclarationHandle.Create(Prefix + "theta_eq_arctan_inv"),
                H("Theta eq arctan inv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive t, theta(t)=2 arctan(1/(2t))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-pos"),
                DeclarationHandle.Create(Prefix + "theta_pos"),
                H("Theta pos"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The angle theta(t) is positive for every real t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-lt-pi"),
                DeclarationHandle.Create(Prefix + "theta_lt_pi"),
                H("Theta lt pi"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive t, theta(t) is strictly less than pi."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-le-inv"),
                DeclarationHandle.Create(Prefix + "theta_le_inv"),
                H("Theta le inv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive t, theta(t)<=1/t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-strictanti"),
                DeclarationHandle.Create(Prefix + "theta_strictAnti"),
                H("Theta strictAnti"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The angle is strictly decreasing on the entire real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("hasderivat-theta"),
                DeclarationHandle.Create(Prefix + "hasDerivAt_theta"),
                H("HasDerivAt theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At every real t the angle has derivative -1/D(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q-re"),
                DeclarationHandle.Create(Prefix + "q_re"),
                H("Q re"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, the real part of q(t) is (4t squared-1)/(4t squared+1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q-im"),
                DeclarationHandle.Create(Prefix + "q_im"),
                H("Q im"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, the imaginary part of q(t) is 4t/(4t squared+1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q-eq-exp-theta"),
                DeclarationHandle.Create(Prefix + "q_eq_exp_theta"),
                H("Q eq exp theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, q(t)=exp(i theta(t))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q-pow-eq-exp-theta"),
                DeclarationHandle.Create(Prefix + "q_pow_eq_exp_theta"),
                H("Q pow eq exp theta"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t and natural n, q(t) to the nth power equals exp(i n theta(t))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-q"),
                DeclarationHandle.Create(Prefix + "norm_q"),
                H("Norm q"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The Cayley frequency has unit complex norm for every real t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("a-denominator-ne-zero"),
                DeclarationHandle.Create(Prefix + "a_denominator_ne_zero"),
                H("A denominator ne zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The complex number one half plus i times t is nonzero for every real t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("hasderivat-a"),
                DeclarationHandle.Create(Prefix + "hasDerivAt_a"),
                H("HasDerivAt a"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At every real t, the amplitude a has derivative -i times a(t)^2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-a-sq"),
                DeclarationHandle.Create(Prefix + "norm_a_sq"),
                H("Norm a sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, the squared norm of a(t) equals 1/D(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-a"),
                DeclarationHandle.Create(Prefix + "norm_a"),
                H("Norm a"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, the norm of a(t) equals 1/sqrt(D(t))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("abs-kernel-le"),
                DeclarationHandle.Create(Prefix + "abs_kernel_le"),
                H("Abs kernel le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n and real t, the absolute paired kernel is at most 2/sqrt(D(t))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cayleydenom-mul-a"),
                DeclarationHandle.Create(Prefix + "cayleyDenom_mul_a"),
                H("CayleyDenom mul a"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, D(t) a(t)=one half minus i times t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cayleydenom-mul-a-sq"),
                DeclarationHandle.Create(Prefix + "cayleyDenom_mul_a_sq"),
                H("CayleyDenom mul a sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, D(t) times a(t)^2=-q(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q-pow-re"),
                DeclarationHandle.Create(Prefix + "q_pow_re"),
                H("Q pow re"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t and natural n, the real part of q(t) to the nth power equals cos(n theta(t))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cayleydenom-mul-kernel"),
                DeclarationHandle.Create(Prefix + "cayleyDenom_mul_kernel"),
                H("CayleyDenom mul kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n and real t, D(t) K(n,t)=1+2 sum_(k<n) cos((k+1)theta(t))."))),
                DescribeRole.Theorem))));
}
