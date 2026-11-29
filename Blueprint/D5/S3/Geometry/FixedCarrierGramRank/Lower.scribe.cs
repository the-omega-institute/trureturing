using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FixedCarrierGramRank;

internal sealed class FixedCarrierGramRankLowerDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/FixedCarrierGramRank/Lower.";

    private static DocumentBlock Result(string id, string name, string title, BlockSequence content) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), content, DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which nonzero saturated contrasts can a rank-four Gram kernel realize on C₆ × ℤ?",
        H("Saturation and the rank-four obstruction on C₆ × ℤ"),
        Blocks(
            Describe.Lean(DescribeId.Create("def-fixed-carrier-gram-quadratic"),
                DeclarationHandle.Create(Owner + "gramQuadratic"), H("The sampled Gram form"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any type G, take a kernel K on G with values in R, "
                        + "a tuple p indexed by Fin n, and coefficients a in R on the same indices. "
                        + "The form is the sum over i of aᵢ times the sum over j of K(pᵢ, pⱼ) aⱼ. "
                        + "The scalar operations required are those of an additive commutative monoid "
                        + "and multiplication.")),
                    Paragraph(Text("The empty sample gives zero. For a commutative ring, sampling "
                        + "one point twice with coefficients 1 and −1 also gives zero, since both "
                        + "rows of the sampled matrix coincide."))),
                DescribeRole.Definition),
            Result("thm-fixed-carrier-reflected-gram-quadratic", "reflected_gram_quadratic",
                "The four-point reflected Gram form",
                Blocks(
                    Paragraph(Text("Let K take values in a commutative ring and be invariant under "
                        + "adding the same element to both arguments in an additive commutative group. "
                        + "Every diagonal entry equals e = K(0, 0). Set x = g − h − h. On the tuple "
                        + "(0, g, h, g − h) with coefficients (1, −1, −c, c), the form equals "
                        + "2e − (K(0, g) + K(g, 0)) "
                        + "− 2c((K(0, h) − K(g, h)) + (K(h, 0) − K(h, g))) "
                        + "+ c²(2e − (K(0, x) + K(x, 0))).")),
                    Paragraph(Text("Translate the pairs involving g − h to collect the sixteen "
                        + "summands. The expansion retains both orientations of each off-diagonal "
                        + "pair. For a symmetric kernel, write t = K(0, g), "
                        + "d = K(0, h) − K(g, h), and s = K(0, x). Then it becomes "
                        + "2((e − t) − 2cd + c²(e − s)). At unit diagonal this is "
                        + "2(1 − t) − 4cd + 2c²(1 − s).")),
                    Paragraph(Text("Over the integers take K(x, y) equal to two on the diagonal "
                        + "and zero elsewhere, with g = 1 and h = 0. The factor multiplying c² "
                        + "is four. Replacing c² by c² + 1 changes the value at c = 0 by four.")))),
            Result("thm-fixed-carrier-reflected-contrast-bound", "reflected_contrast_bound",
                "The witness-level reflected contrast bound",
                Blocks(
                    Paragraph(Text("Let a symmetric, translation-invariant kernel K on an additive "
                        + "commutative group take values in a linearly ordered field. "
                        + "Write e = K(0, 0), t = K(0, g), d = K(0, h) − K(g, h), "
                        + "and s = K(0, g − h − h). "
                        + "Assume the Gram form on (0, g, h, g − h) is nonnegative on "
                        + "(1, −1, −c, c) for every scalar c in that field. "
                        + "Then d² ≤ (e − t)(e − s).")),
                    Paragraph(Text("The expansion gives twice the polynomial "
                        + "(e − t) − 2cd + c²(e − s). Mathlib's discrim_le_zero gives a "
                        + "nonpositive discriminant, even when e − s vanishes. Setting c = 0 "
                        + "gives t ≤ e. The bound holds for either sign of d and uses only "
                        + "nonnegativity on this one-parameter family of coefficient vectors.")),
                    Paragraph(Text("For a normalized kernel, e = 1 gives d² ≤ (1 − t)(1 − s). "
                        + "If s ≥ 0, the product is at most 1 − t. If also d ≠ 0 and "
                        + "d² = 1 − t, cancellation of the positive factor d² forces s = 0. "
                        + "For rational Gram kernels, positivity of the sampled real matrix "
                        + "gives the required nonnegativity by casting the rational form into ℝ.")),
                    Paragraph(Text("On ℤ take the rational kernel equal to one on the diagonal and "
                        + "zero elsewhere. At g = 1 and h = 0 its sampled form is 2(c − 1)², "
                        + "with (t, d, s) = (0, 1, 0). Replacing the reflected overlap s by "
                        + "K(0, 0) would require 1 ≤ 0. With diagonal two and the same unequal "
                        + "points, the form is 4(c − 1)², the signed contrast is two, and the "
                        + "arbitrary-diagonal bound is an equality 4 ≤ 4.")))),
            Result("thm-fixed-carrier-saturated-phase-constraint", "saturated_phase_constraint",
                "The rational phase constraint at saturation",
                Blocks(
                    Paragraph(Text("Let K be a rational Gram kernel on G = (ℤ/6ℤ) × ℤ whose "
                        + "finite real Gram matrices are positive semidefinite and have rank at most four. "
                        + "Assume symmetry, simultaneous translation invariance, values in [0, 1], "
                        + "and equality to one exactly on the diagonal. If g, h in G and "
                        + "a nonzero rational d satisfy K(0, g) = 1 − d² and K(0, h) − K(g, h) = d, "
                        + "there exists a rational b with d² + 3b² = 1. The reflected zero "
                        + "K(0, g − h − h) = 0 follows from these hypotheses.")),
                    Paragraph(Text("The proof specializes the reflected contrast bound at e = 1. "
                        + "Here d ≠ 0 makes the saturated factor positive, and the kernel's "
                        + "nonnegative values force the reflected overlap to vanish. The ring expansion "
                        + "at c = d then gives a vanishing sampled form. Adjoin any test "
                        + "point x with coefficient zero. For a positive semidefinite matrix, "
                        + "a vector with zero quadratic form lies in the matrix kernel. The "
                        + "coordinate at the test point, using symmetry, yields "
                        + "K(0, x) − K(g, x) = d(K(h, x) − K(g − h, x)) for every x.")),
                    Paragraph(Text("The rank theorem for complete kernel rows bounds the rational "
                        + "row span by dimension four. Let T shift the argument by r = (2, 0). "
                        + "The order-three average (I + T + T²)/3 splits the row space into "
                        + "its fixed part and the kernel of the average. Both are nonzero. "
                        + "The averaged row at zero is positive there, and its difference "
                        + "from the original row is nonzero by strict separation at r. On the "
                        + "kernel, J = I + 2T satisfies J² = −3I. Taking determinants forces "
                        + "that kernel to have even dimension, hence dimension two.")),
                    Paragraph(Text("Write B for the average of K(0, ·), m for the difference "
                        + "K(0, ·) − B, and A = m(0) > 0. Evaluations at 0 and r determine "
                        + "a vector in the two-dimensional kernel of the average. In the basis "
                        + "given by m and Jm, translation by y has a rational phase P(y) in "
                        + "the algebra J² = −3. It satisfies P(y + u) = P(y)P(u), "
                        + "P(−y) = conjugate P(y), and Re(P(y))² + 3 Im(P(y))² = 1. "
                        + "In particular K(0, y) = B(y) + A Re(P(y)).")),
                    Paragraph(Text("The fixed part has dimension at most two, so the translates "
                        + "of B by 0, y and −y are linearly dependent. Evenness gives invariance "
                        + "under translation by 2y when the coefficients at y and −y differ. "
                        + "When they coincide, boundedness of B and the resulting symmetric "
                        + "recurrence give invariance under translation by y. Thus B is constant "
                        + "along the even integer shifts. The phase of (0, 2) has infinite order, "
                        + "since a nonzero period there would make a nondiagonal kernel entry one. "
                        + "Its powers are dense on the unit circle. The bounds on K along these "
                        + "shifts therefore give A ≤ B(y) and B(y) + A ≤ 1 for every y. "
                        + "A zero of K(0, y) then forces P(y) = −1.")),
                    Paragraph(Text("Subtracting the order-three average from the full row "
                        + "identity and evaluating at 0 and r gives "
                        + "1 − P(g) = d(P(h) − P(g − h)). Set q = P(h). The reflected zero "
                        + "gives P(g − h) = −q and P(g) = −q², so 1 + q² = 2dq. "
                        + "The real coordinate and the unit norm give "
                        + "Re(q)(Re(q) − d) = 0. If Re(q) = 0, the imaginary coordinate "
                        + "and d ≠ 0 force Im(q) = 0, contradicting the unit norm. "
                        + "Hence Re(q) = d and b = Im(q) gives the claimed equation.")),
                    Paragraph(Text("For a contrast of 1/2, the phase equation has rational "
                        + "coordinates 1/2 and ±1/2. The overlap 3/4 is the corresponding "
                        + "saturated overlap.")))),
            Result("thm-fixed-carrier-impossible-rank-four", "impossible_rank_four",
                "The obstruction at overlap eight ninths and contrast one third",
                Blocks(
                    Paragraph(Text("A rational Gram kernel on (ℤ/6ℤ) × ℤ under the preceding "
                        + "kernel hypotheses and a uniform real Gram-rank budget of four "
                        + "cannot have K(0, g) = 8/9 and "
                        + "K(0, h) − K(g, h) = 1/3. The contrast and overlap already "
                        + "suffice, with no prescribed values for the individual mixed readings.")),
                    Paragraph(Text("These values satisfy d ≠ 0 and d² = 1 − t. Applying the "
                        + "saturated phase constraint gives b² = 8/27. The fraction is reduced "
                        + "and its numerator 8 lies strictly between the squares 4 and 9. "
                        + "A reduced rational square has a square numerator, so the required "
                        + "rational b cannot exist."))))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/FixedCarrierGramRank/Upper")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/PositiveKernels/KernelRowRank"))
        ]));
}
