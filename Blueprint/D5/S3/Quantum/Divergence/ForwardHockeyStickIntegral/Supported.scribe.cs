using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral;

internal sealed class SupportedDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The forward hockey-stick formula for supported positive pairs and its entropy-loss identity.",
        H("Forward hockey-stick integrals for supported references"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-forward-profile-eq-umegaki-of-support"),
                DeclarationHandle.Create(Module + ".integral_forwardProfile_eq_umegaki_of_support"),
                H("The supported trace-log pairing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Divergence/frenkel2023integral"),
                    LibraryNoteRef.Create("D5/L/Divergence/schmitt2026relative")),
                Blocks(
                    Paragraph(Text(
                        "Let A and B be finite positive semidefinite matrices of the same size. "
                        + "Assume every vector killed by B is killed by A. Write E(s) for the real "
                        + "trace of the positive part of A−sB. The functions (E(s)−Tr(A−sB))/s on "
                        + "(0,1) and E(s)/s on (1,∞) are integrable. Their integrals plus Tr(A−B) "
                        + "give the real trace of A(log A−log B).")),
                    Paragraph(Text(
                        "Add the orthogonal kernel projection K to B. This replaces the zero "
                        + "eigenvalues by one. The finite logarithm is preserved since the real "
                        + "logarithm evaluates to zero at both zero and one in this calculus. For s≥0, "
                        + "sK is orthogonal to the positive part of A−sB, so it changes only "
                        + "the negative part. The left integrand gains the constant Tr K. "
                        + "Its integral cancels the change in the trace correction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-entropy-loss-eq-integral-helstrom-gap-density-of-support"),
                DeclarationHandle.Create(Module + ".relativeEntropyLoss_eq_integral_helstromGapDensity_of_support"),
                H("Entropy loss under a positive trace-preserving map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let T be a positive trace-preserving complex-linear map between finite "
                    + "matrix spaces, and let A,B be positive semidefinite. Assume ker B lies "
                    + "in ker A and ker T(B) lies in ker T(A). The Helstrom gap density is "
                    + "the difference of the pencil trace norms divided by 2s. Trace preservation "
                    + "identifies it with the forward-profile difference divided by s. This "
                    + "density is integrable on (0,∞), and its integral "
                    + "equals the input trace-log pairing minus the output trace-log pairing. "
                    + "Trace preservation cancels both trace corrections."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-forward-profile-loss-channel"),
                DeclarationHandle.Create(Module + ".integral_forwardProfile_loss_channel"),
                H("Support-aware relative entropy loss for quantum channels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take finite density states ρ and σ with the support of ρ contained in "
                    + "the support of σ. The channel preserves support inclusion. The finite "
                    + "relative entropy of the input pair minus that of the output pair equals "
                    + "the integral on (0,∞) of the input forward profile minus the output "
                    + "forward profile, divided by s. The integrand is integrable."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Sharp entropy loss from finite testing records"), Blocks(
                Paragraph(Text(
                    "Fix a common compact likelihood interval bounded away from zero and record "
                    + "the input and output forward profiles at finitely many thresholds. The two "
                    + "slope laws have mean one. Data processing orders their call curves and "
                    + "therefore gives a martingale coupling.")),
                Paragraph(Text(
                    "For the sharp lower bound, replace the output curve by its chord spline and "
                    + "the input by the pointwise maximum of the input and that spline. Both "
                    + "records are preserved and the pointwise gap decreases. Conditional means "
                    + "in each input cell and output row give a finite convex program. The sharp "
                    + "upper bound uses the input chord spline and the least compatible output "
                    + "entropy. Finite classical channels attain both endpoints. Separate entropy "
                    + "extrema can give a strictly weaker lower bound.")),
                Paragraph(Text(
                    "The Library gives the exact observation model, the finite sizes, and the "
                    + "strict example. The finite-record bounds are a theory continuation of "
                    + "the support-aware integral identity.")))))));
}
