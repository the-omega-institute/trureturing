using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockOffsetSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockOffsetSeparation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A signed linear functional can certify lack of a fit to one history and extend it to an offset interval.",
        H("Signed certificates for clock offset exclusion"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("no-fit-iff-separates"),
                DeclarationHandle.Create(Prefix + "no_fit_iff_separates"),
                H("Exact separation with coordinate tolerances"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix finite sets of observed rows and table cells, one response vector per cell, "
                            + "a real observation vector, and a nonnegative coordinate tolerance. A fit "
                            + "is a nonnegative unit-mass mixture whose expected readings lie within "
                            + "that tolerance of the corresponding observations. There is no fit exactly "
                            + "when there are real signed row weights for which every column's weighted "
                            + "sum plus the tolerance times the sum of the absolute weights is strictly "
                            + "less than the weighted sum of the observation vector.")),
                    Paragraph(Text(
                        "The expected readings form the convex hull of the finite family of columns. "
                            + "The tolerance box is closed and convex, including at zero tolerance. "
                            + "Strong separation of the disjoint hull and box gives a linear functional. "
                            + "Its minimum on the box is attained by choosing the lower coordinate "
                            + "endpoint at nonnegative weight and the upper endpoint at negative weight. "
                            + "The resulting weighted box minimum is the weighted observation minus "
                            + "the tolerance times the sum of absolute weights. Conversely every point "
                            + "in the box has weighted value at least that minimum, while every convex "
                            + "mixture of strictly lower columns lies strictly below it.")),
                    Paragraph(Text(
                        "Boyd and Vandenberghe, Convex Optimization, section 2.5.1, gives the "
                            + "strict separation principle. The proof uses the pinned Mathlib declaration "
                            + "geometric_hahn_banach_compact_closed and computes the support value for "
                            + "the coordinate box."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("separates-excludes-near"),
                DeclarationHandle.Create(Prefix + "separates_excludes_near"),
                H("Excluding an offset interval from a single certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let u be the center offset and v a candidate offset whose absolute "
                            + "difference from u is at most h. Suppose each coefficient changes "
                            + "by at most L times the distance "
                            + "between the two offsets, for a nonnegative L. A strict certificate "
                            + "at u for the tolerance increased by L times h rules out every fit "
                            + "at v at the original nonnegative tolerance. A nonnegative unit-mass "
                            + "mixture changes by at most L times h in each coordinate, so a fit "
                            + "at v would give a fit to the enlarged box at u.")),
                    Paragraph(Text(
                        "For a fixed history of the first-prime clock, use the paired command selected "
                            + "from each observed prefix. At those commands, WindowAdaptiveBudget.paired_command_bounds "
                            + "supplies L equal to two on the window of absolute offset at most ten to "
                            + "the power minus ten. The sorted and original cell tables describe the "
                            + "same means by relabeling, and both endpoints of the window are included. "
                            + "The calibrated mean assumes a common zero ordinate independent of the "
                            + "full clock-rate triple in one preparation. D5.S3.Zeros.GRH.riemannHypothesis "
                            + "places the nontrivial zeros on the critical line for that spectral phase "
                            + "reduction. With sampled observations, the conclusion holds on the "
                            + "event that their errors relative to the population means lie in the "
                            + "chosen box."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-fit-has-radius"),
                DeclarationHandle.Create(Prefix + "no_fit_has_radius"),
                H("Every infeasible finite-table center admits a positive radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "With a finite nonempty cell family and a nonnegative coordinate tolerance, "
                            + "every infeasible center and every nonnegative L admit a positive h and "
                            + "a strict certificate for the tolerance increased by L times h. "
                            + "For a fixed center certificate, "
                            + "take the minimum over cells of the strictly positive separation gaps. "
                            + "Dividing that minimum by one plus L times the sum of absolute weights "
                            + "gives one positive h. The same weights then obey the strict inequalities "
                            + "after the increase. The theorem supplies existence over real arithmetic. "
                            + "Certified computation for concrete observations requires values or bounds "
                            + "sufficient to check the strict inequalities."))),
                DescribeRole.Theorem))));
}
