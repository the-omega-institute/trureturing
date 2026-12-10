using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointFinite69Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/dencil2026boundarymodulus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint comparison at degree 69.",
        H("Dencil's endpoint minimum at degree 69"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-degree-69"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilEndpointFinite69.endpoint_minimum_degree_69"),
                H("The degree-69 endpoint minimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "For every real α with 1 < α ≤ 2 and every real x with −1 ≤ x ≤ 1, "
                    + "Dencil's sign polynomial satisfies Q(α,69)(−1) ≤ Q(α,69)(x). "
                    + "This is the degree-69 case of Conjecture 24.1 in "
                    + "arXiv:2612.04540v1, §24, p. 42."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The packed replay checks the signed integer convolution and the coefficient "
                + "tables. Four batches verify all 137 parameter rows, indexed 0 through 136, "
                + "using scaled Bernstein coefficients and the shortened midpoint recurrence "
                + "with subdivision depth at most eight. For 1 < α < 2, the substitution "
                + "t = (α − 1)/(2 − α) gives t > 0. The bounds −1 ≤ x ≤ 1 put "
                + "y = (x + 1)/2 in [0,1], where Bernstein soundness makes each row "
                + "nonnegative. At α = 2, the constant-polynomial boundary theorem gives "
                + "equality for every real x.")),
            Paragraph(Text(
                "Exact rational evaluation of Q(α,69)(x) − Q(α,69)(−1) gives a negative "
                + "gap at (α,x) = (1/2,1) and (3/2,−2), and gives −3772368/176435 at "
                + "(3,1). These examples rule out dropping the lower α bound, the lower x "
                + "bound, or the upper α bound, respectively, with the other bounds in force.")),
            Paragraph(Text(
                "Two direct extensions await Lean verification. At α = 1, where t = 0, "
                + "the coefficient recurrence gives c₂ = 0 and then cⱼ = 0 for "
                + "2 ≤ j ≤ 69. Every positive lag therefore vanishes and Q(1,69) = 0. "
                + "For x ≥ 1, start with U₀(x) = 1 and U₁(x) − U₀(x) ≥ 1. The Chebyshev "
                + "recurrence adds 2(x − 1)Uⱼ(x) to the preceding difference, giving "
                + "Uⱼ(x) ≥ j + 1 = Uⱼ(1) by induction. For 1 < α < 2, each lag βₖ is "
                + "nonnegative by coeff_le_beta and coeff_pos for 1 ≤ k ≤ 68, so "
                + "Q(α,69)(x) ≥ Q(α,69)(1) and the certified comparison at x = 1 applies. "
                + "The cases α = 1 and α = 2 give equality there. A separate Lean proof of "
                + "these extensions can reuse the certified comparison on the paper's interval.")))));
}
