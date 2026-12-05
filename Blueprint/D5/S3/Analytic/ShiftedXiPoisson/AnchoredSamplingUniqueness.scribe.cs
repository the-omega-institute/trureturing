using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingUniquenessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniqueness of the three-point anchored Nyman optimum",
        H("The minimizing design at a positive scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-anchored-unique-optimum"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_anchored_unique_optimum"),
                H("Strict convexity and the unique minimizing design"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/QuadraticForms/boydvandenberghe2004convex")),
                Blocks(
                    Paragraph(Text(
                        "For each scale 0 < t ≤ 1 and known multiplicity bound three, take depths "
                        + "0, tx, ty with 0 < x < y ≤ 1. The inverse recovery matrix acts on "
                        + "signed errors in the three original readings measured in the maximum "
                        + "norm. On the boundary y = 1, its norm scaled by πt³ is strictly convex "
                        + "in x ∈ (0, 1). Exactly one ordered pair (x, y) minimizes this cost "
                        + "over all admissible designs.")),
                    Paragraph(Text(
                        "At y = 1, subtract t²/2 from the exact scaled norm and divide by the "
                        + "positive factor 8 − 2t. With s = √(1 − tx), the result is "
                        + "(1 + s)/(x²(1 − x)) − t/(4x). The rational part splits into "
                        + "1/x² + (1 − t/4)/x + 1/(1 − x). Since 1 − tx = t(1 − x) + 1 − t, "
                        + "the contribution of s splits into t/(x²s) and "
                        + "(1 − t)/(x²(1 − x)s).")),
                    Paragraph(Text(
                        "The denominators use positive affine factors on the entire interval. "
                        + "Negative logarithms of those factors are convex. Applying the increasing "
                        + "convex exponential shows that each term is convex, with strict convexity "
                        + "supplied by 1/x². The final term has coefficient zero when t = 1, "
                        + "so the argument includes the endpoint. The attained minimum is already "
                        + "known to occur at y = 1. Strict convexity then identifies all minimizers "
                        + "with the same ordered pair. The exact dependence of its inner ratio "
                        + "on the scale remains a separate question."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability"))
        ]));
}
