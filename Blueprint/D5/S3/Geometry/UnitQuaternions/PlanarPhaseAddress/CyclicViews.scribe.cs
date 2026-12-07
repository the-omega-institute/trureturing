using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class CyclicViewsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/CyclicViews.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/Convexity/auriclexa2026cyclicangularviews");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint cyclic views of a four-digit angular lookup",
        H("Joint cyclic views of a four-digit angular lookup"),
        Blocks(
            Result("angular-cyclic-separate-rank", "cyclic_separate_rank", "Separate cyclic histograms have rank 27",
                "The three single-port histograms concatenate their label probabilities on the original fixed-marginal space."),
            Result("angular-cyclic-joint-rank", "cyclic_joint_rank", "Joint cyclic histograms have rank 66",
                "The three cyclic ports record the ordered phase-label tuple of the same ray. Changes in these class probabilities span a 66-dimensional space when the original row and column marginals are fixed."),
            Result("angular-six-joint-rank", "all_raw_joint_rank", "The joint histogram of all six views has rank 66",
                "All six coordinate permutations use the same center-last lookup on the permuted cell."),
            Result("angular-two-view-bound", "any_two_raw_joint_rank_upper", "Two distinct views have rank at most 53",
                "The upper bound holds for each ordered pair of distinct ports listed in increasing order."),
            Result("angular-two-view-attainment", "best_raw_pair_rank_lower", "Ports 0 and 3 attain the two-view bound",
                "The identity and the cyclic permutation in order y, z, x have joint rank at least 53."),
            Result("angular-masked-joint-rank", "masked_joint_rank", "Independent quarter-turn masks leave rank 65",
                "The six ports record their separate fourth-power phase orbits as one joint tuple."),
            Result("angular-masked-contrast", "masked_contrast_witness", "A signed variation has shared-reference contrast 16/5",
                "The specified rectangle variation gives zero in every independently masked joint class. The imaginary part of the relative phase at ports 0 and 3 gives 16/5."),
            Result("angular-restored-joint-rank", "restored_joint_rank", "One quadrature restores rank 66",
                "Append the two-port imaginary quadrature row to the independently masked joint histogram."))));

    private static DocumentBlock Result(string id, string declaration, string title, string summary) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(summary))),
            DescribeRole.Theorem);
}
