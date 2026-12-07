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
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-design-unique-quadratic-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_design_unique_quadratic_gap"),
                H("Quadratic cost gap for three anchored readings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix 0 < t ≤ 1. Use the original readings at depths 0, tx and ty with a common "
                        + "absolute tolerance and a multiplicity cap of three. Let C(t,x,y) be πt³ "
                        + "times the induced infinity norm of the inverse sampling matrix. The unique "
                        + "minimizer is (xₜ,1), with 2/3 < xₜ < 1. For every 0 < x < y ≤ 1, "
                        + "y³ C(t,x,y) ≥ C(t,xₜ,1) + (5−t/4)(8−2t)(x/y−xₜ)².")),
                    Paragraph(Text(
                        "The normalized unit-depth cost remains convex after subtracting (5−t/4)r². "
                        + "The tangent remainder for r⁻²−3r² is nonnegative on (0,1), and the reciprocal terms 1/r and 1/(1−r) each retain convexity after subtracting r². "
                        + "A segment from the minimizer "
                        + "to r bounds the cost increase below by (5−t/4) times the squared distance. "
                        + "The affine normalization restores 8−2t, and scale order compares the unit-depth "
                        + "cost at r=x/y with y³ C(t,x,y). This gives a sufficient modulus on the full "
                        + "scale interval, including t=1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-design-uniform-quadratic-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_design_uniform_quadratic_gap"),
                H("Scale-uniform quadratic cost gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Keep the three original readings with a common absolute tolerance and multiplicity "
                        + "cap three. For every 0 < t ≤ 1, the unique minimizing design is (xₜ,1) with "
                        + "2/3 < xₜ < 1. At every 0 < x < y ≤ 1, the scaled inverse infinity norm satisfies "
                        + "y³ C(t,x,y) ≥ C(t,xₜ,1) + 64(8−2t)(x/y−xₜ)².")),
                    Paragraph(Text(
                        "Rationalizing the scale difference shows that the normalized cost at t minus the "
                        + "cost at t=1 is convex. At t=1, clear the positive denominator in the second "
                        + "derivative of the cost minus 64r² using u=√(1−r). Nonnegative Bernstein "
                        + "coefficients on four subintervals of [0,1] certify its sign. The quadratic "
                        + "gap follows at the minimizer and the exact scale identity restores the "
                        + "original cost. The greatest uniform coefficient remains open."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-design-scale-dependent-quadratic-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.three_design_scale_dependent_quadratic_gap"),
                H("Scale-dependent quadratic cost gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the original three anchored readings with a common absolute tolerance and "
                        + "multiplicity cap three, take 0 < t ≤ 1 and 0 < x < y ≤ 1. Write (xₜ,1) "
                        + "for the unique admissible minimizing design, where 2/3 < xₜ < 1. The scaled "
                        + "inverse infinity norm satisfies y³ C(t,x,y) ≥ C(t,xₜ,1) "
                        + "+ (64+8(1−t))(8−2t)(x/y−xₜ)².")),
                    Paragraph(Text(
                        "The rationalized normalized cost difference contains a reciprocal product. "
                        + "Its logarithm has strong convexity parameter at least 8 from the two terms "
                        + "−log r and −log(1−r). The reciprocal product is at least 2, so the "
                        + "exponential transfers the Jensen remainder with a factor of 2. "
                        + "Scaling this term by 1−t adds 8(1−t) to the endpoint coefficient 64."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("endpoint-coefficient-69-fails"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness.endpoint_coefficient_69_fails"),
                H("An upper bound from the endpoint scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the original three readings with common absolute tolerance and "
                        + "multiplicity cap three, the coefficient 69 fails at t=y=1. "
                        + "The design r=369/625 gives a normalized cost increase strictly less "
                        + "than 69 times the squared distance from the unique minimizer.")),
                    Paragraph(Text(
                        "At v=1491/2116 the cost derivative is negative. Convexity puts the "
                        + "minimizer to the right of v. A supporting line to the normalized cost "
                        + "minus 64 times the squared ratio gives a lower bound for the minimum "
                        + "by completing a square. Both sample ratios have rational square roots "
                        + "of their complements, so the strict comparison uses rational arithmetic. "
                        + "The uniform lower bound confines the best coefficient to [64,69)."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability"))
        ]));
}
