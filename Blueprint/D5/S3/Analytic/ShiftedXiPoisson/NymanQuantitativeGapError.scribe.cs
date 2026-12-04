using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanQuantitativeGapErrorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantitative error of finite-gap compensation",
        H("The leading error and its dependence on relative gaps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-gap-error-quadratic-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.finite_gap_error_quadratic_bound"),
                H("A quadratic remainder uniform in the gap ratios"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix n = k+3 and a positive number L of gaps. Write C for the collapsed "
                        + "coefficient and I for the finite-gap compensated integral at zero depth, "
                        + "each including the factor 4/π. The quantity 2 times the binomial "
                        + "coefficient choosing L from n+L−1 times the gap mass, minus C−I, "
                        + "lies between zero and twice the coefficient choosing L+1 from n+L "
                        + "times the sum of squared gaps.")),
                    Paragraph(Text(
                        "The gap mass is 2/π times the integral of one minus the gap product. "
                        + "The product defect is bounded by the sum of the individual defects. "
                        + "Multiplication by u² removes the inverse-quadratic bound on this sum. "
                        + "The change of the positive Taylor remainder from its value at zero "
                        + "carries a factor u²/(1+u²). Combining the two estimates leaves the "
                        + "integrable profile 1/(1+u²). Pascal summation gives the two constants. "
                        + "The bound includes coincident and zero coordinates. It uses zero evaluation "
                        + "depth and a fixed number of gaps."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gap-defect-mass-properties"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_properties"),
                H("Absolute convergence and scaling of the gap mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(Paragraph(Text(
                    "On the open positive half-line the product defect is integrable. "
                    + "It dominates every individual defect and is bounded by their sum. "
                    + "Integrating each scaled Cauchy profile gives the absolute gap after "
                    + "normalization. Dilation by the absolute value of a nonzero scale gives "
                    + "degree-one homogeneity. The zero scaling gives zero mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gap-defect-mass-two"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_two"),
                H("Two gaps with an explicit shape dependence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(Paragraph(Text(
                    "For two nonnegative gaps a and b with positive sum, the normalized mass "
                    + "is (a²+ab+b²)/(a+b). Expansion of the product defect gives the two "
                    + "individual masses minus a cross term. The cross term is ab/(a+b), "
                    + "using the product integral for distinct positive gaps, the second "
                    + "inverse-quadratic moment at a repeated gap, and direct cancellation at "
                    + "a zero gap. Equal total gap length can therefore yield different "
                    + "first-order coefficients."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Factorization/JordanCototientRecordLimitInfinity"))
        ]));
}
