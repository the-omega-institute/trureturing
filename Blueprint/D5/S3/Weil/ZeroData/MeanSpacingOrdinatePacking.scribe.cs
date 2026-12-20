using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData;

internal sealed class MeanSpacingOrdinatePackingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A triangular average of the multiplicity-weighted zero pair sum controls mean-spacing packing.",
        H("Separated zeta ordinates from the triangular pair average"),
        Blocks(
            Paragraph(Text(
                "The existing Montgomery function sums over ordered pairs of positive "
                + "zero ordinates up to T, including the diagonal and analytic multiplicity. "
                + "It uses the Lorentz factor 4/(4+d²), the phase α log(T) d and "
                + "the normalization 2π/(T log T). The frozen riemannHypothesis "
                + "identifies the complex difference with the imaginary unit times d."),
                Ref("D5/S3/Analytic/Oscillation/MontgomeryWindow"), Ref("D5/S3/Zeros/GRH")),
            Describe.Lean(DescribeId.Create("bounded-triangular-average-from-upper-bound"),
                DeclarationHandle.Create(Owner + ".bounded_triangular_average_of_uniform_pair_upper"),
                H("Integrating the uniform estimate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(Paragraph(Text(
                    "Use the published upper bound on 0 ≤ α ≤ 1 with fixed "
                    + "nonnegative constants in the two remainder terms. The "
                    + "triangular weight 2(1−α) is nonnegative and bounded by 2. "
                    + "The decaying term exp(−2α log T) has integral at most "
                    + "1/(2 log T), which cancels the logarithmic factor. The "
                    + "α term and the inverse-square-root remainder have bounded "
                    + "integrals for large T. Lean retains the uniform analytic "
                    + "upper bound as a premise."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-ordinate-packing-from-average"),
                DeclarationHandle.Create(Owner + ".actual_ordinate_packing_of_bounded_triangular_average"),
                H("Packing at the mean-spacing scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text(
                        "Suppose the triangular average is uniformly bounded at "
                        + "large T. For every sufficiently large R, there are at "
                        + "least s R log R distinct actual ordinates in (R,2R], "
                        + "for some fixed positive s, at pairwise distance at "
                        + "least 1/log R.")),
                    Paragraph(Text(
                        "At T = 2R the triangular cosine integral gives the "
                        + "nonnegative square sinc(d log(2R)/2)². This factor "
                        + "and the Lorentz weight have uniform positive lower "
                        + "bounds for |d| ≤ 2/log R. The bounded average therefore "
                        + "bounds the weighted count of close ordered pairs by "
                        + "a constant times R log R.")),
                    Paragraph(Text(
                        "Choose a maximal separated subset of the heights in "
                        + "(R,2R]. Assign each zero to a selected height within "
                        + "1/log R. Two zeros assigned to the same height are "
                        + "within 2/log R. Cauchy–Schwarz bounds the square of "
                        + "the total multiplicity by the number of centers times "
                        + "the sum of squared fiber masses, which is bounded by "
                        + "the close-pair count. The dyadic count lower bound "
                        + "gives the required number of centers. Canonical "
                        + "exhaustiveness supplies an index for each height."),
                        Ref("D5/S3/Weil/ZeroData/CumulativeRvmError"))),
                DescribeRole.Theorem))));
}
