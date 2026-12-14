using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class LeftJetVariationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompound/LeftJetVariation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Consecutive Legendre jets give an exact opposite-midpoint coefficient for the left Cauchy block.",
        H("Left Jet Determinant and Midpoint Variation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("left-jet-boundary-determinant"),
                DeclarationHandle.Create(Prefix + "det_replace_last"),
                H("Boundary replacement for consecutive jets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive integer m and an arbitrary tuple of m real nodes, "
                    + "the evaluation matrix has column h equal to F_h at the nodes for h from zero "
                    + "through m−1. The polynomial F_h(x) is the product of x−v(v+1) over "
                    + "0 ≤ v < h divided by h!. Replacing the last column by F_m in place multiplies "
                    + "the determinant by the node mean minus (m²−1)/3. The homogeneous identity "
                    + "includes repeated nodes. Subtract the monic polynomial of the nodes from "
                    + "m!F_m and divide by m!. This preserves the column at every node and cancels "
                    + "the degree-m term. Mathlib's product coefficient formula gives the coefficient "
                    + "of degree m−1 from the difference of the two root sums. Mathlib's Vandermonde "
                    + "factorization and upper-triangular determinant formula then read off the last "
                    + "diagonal entry. The factorials give the factor 1/m on the root-sum difference."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("left-jet-midpoint-cancellation"),
                DeclarationHandle.Create(Prefix + "left_midpoint_variation"),
                H("Opposite-midpoint cancellation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive block size m, real k and w, and a common tuple of "
                    + "m real offsets j, use row nodes (k+j)(k+j+1) and column nodes (k−1−j)(k−j). "
                    + "The two one-column determinant sums use center velocities w/2 and −w/2. In the "
                    + "variation of the product the common degree-dependent offsets cancel. The result "
                    + "is w/(2m) times the sum of row nodes minus column nodes, multiplied by the "
                    + "original product of determinants."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-left-jet-midpoint-derivative"),
                DeclarationHandle.Create(Prefix + "moving_left_midpoint_derivative"),
                H("Derivative at the exact left centers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For natural cut rank k, positive block size, natural offsets j < k "
                    + "and real w, set b(t)=1−wt. The row and column centers in their unit interval "
                    + "coordinates are (1+b)/(2b) and (1+b)/2. The determinants use phase-removed "
                    + "shifted Legendre derivatives of degrees k+j and k−1−j, evaluated at those centers. "
                    + "The derivative of the product at t=0 equals the opposite-midpoint variation. "
                    + "The fixed projection moment and aperture prefactors are extracted, and the "
                    + "frames and row factors are held fixed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("surviving-left-block-variations"),
                DeclarationHandle.Create(Prefix + "surviving_left_block_variations"),
                H("Three-jet and two-jet blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For real k, S and w, the midpoint factors on sorted offsets "
                    + "(1,2,3) and (2,3) are 5kw and 6kw, multiplying the corresponding determinant "
                    + "products. With the divided singular-factor rate of Equation (11) and the diagonal "
                    + "frame, dilation and split-density rates specified in Books #10459, Section 4, "
                    + "the centered factors are −18S+(2k−3)w and −16S+(4k−4)w, respectively. These "
                    + "left-block coefficients give partial coverage of Equation (10)."))),
                DescribeRole.Theorem))));
}
