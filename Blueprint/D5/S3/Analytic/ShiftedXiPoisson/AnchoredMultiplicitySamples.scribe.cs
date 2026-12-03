using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredMultiplicitySamplesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact sample counts for bounded Nyman multiplicities",
        H("The support bound gives the sample count"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-multiplicity-samples"),
                DeclarationHandle.Create(Module + ".anchored_samples_identify"),
                H("One endpoint and distinct positive samples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Suppose the possible multiplicities are 1 through M. The finite "
                        + "deficit profile is a polynomial in the depth, vanishes at zero, "
                        + "and has degree at most M. Each positive power of the depth "
                        + "passes through the full-line integral with a positive factor. "
                        + "The constant term of the profile divided by depth after integration "
                        + "is π times the first moment, which the coefficient at zero gives.")),
                    Paragraph(Text(
                        "Each positive sample recovers the normalized deficit value at its depth. "
                        + "On [0, 1], the depth is strictly increasing, including at the right "
                        + "endpoint. The sample at zero and M − 1 distinct positive depths "
                        + "give M values of a polynomial of degree at most M − 1. Equality at "
                        + "these values implies equality of polynomials. The positive integral "
                        + "factors preserve the individual profile coefficients. Substituting "
                        + "one minus the variable gives the original weights as the negatives "
                        + "of the positive-degree coefficients. At M = 1 the sample at zero suffices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("too-few-multiplicity-samples"),
                DeclarationHandle.Create(Module + ".fewer_samples_collision"),
                H("Fewer samples leave a collision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At finite support the exact coefficient is linear in the M real weights. "
                        + "If the number of scalar samples is less than M, this linear map "
                        + "has a nonzero kernel element. Its coordinatewise positive and negative "
                        + "parts give distinct nonnegative weight sequences whose coefficient "
                        + "values agree at every sampled parameter.")),
                    Paragraph(Text(
                        "This gives a lower bound for exact samples with a known support bound "
                        + "and unconstrained total mass. The matching upper bound uses the sample "
                        + "at zero. Quantitative bounds for inversion under observation error "
                        + "require estimates for the chosen sample locations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-moment-recurrence"),
                DeclarationHandle.Create(Module + ".moment_succ_recurrence"),
                H("Consecutive Cauchy moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every integer j at least one, let I(j) be the integral of (1 + u²)⁻ʲ over the"
                        + " real line. The identity 2j I(j + 1) = (2j − 1) I(j) determines all such moments"
                        + " from I(1) = π.")),
                    Paragraph(Text(
                        "The derivative of u(1 + u²)⁻ʲ is the difference of the two integrands with their"
                        + " stated coefficients. The primitive tends to zero at either end of the real line."
                        + " The full-line fundamental theorem of calculus gives the recurrence."))),
                DescribeRole.Theorem)),
        []));
}
