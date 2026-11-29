using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Measure;

internal sealed class SeparatedTranslateNormsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Measure/SeparatedTranslateNorms.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Norm estimates and exact absolute mass of separated translates.",
        H("SeparatedTranslateNorms"),
        Blocks(
            Entry("weighted-norm-defect", "weighted_norm_defect", "Weighted norm defect",
                "For finitely many integrable functions and pairwise disjoint measurable windows, the absolute-mass defect is at most twice the sum of the exterior absolute masses weighted by the absolute values of the coefficients.", DescribeRole.Theorem),
            Entry("exact-mass-of-separated-translates", "exact_mass_of_separated_translates", "Exact mass of separated translates",
                "For a finite family of real Schwartz profiles with measurable windows that are pairwise disjoint after translation, take real endpoint coefficients of absolute value at most one. If the initial translated mixture has absolute mass at most N and the final coefficient-weighted mass minus twice the total exterior mass is at least N, some parameter in [0,1] gives translated absolute mass exactly N. Twice the total exterior mass bounds the absolute-mass defect along the segment. Each off-diagonal product integral is bounded by the two exterior masses weighted by the opposite profile's supremum seminorm.", DescribeRole.Theorem),
            Entry("exact-mass-with-small-cross-terms", "exact_mass_with_small_cross_terms", "Exact mass with small cross terms",
                "For finite real Schwartz families and endpoint coefficients of absolute value at most one, assume the initial coefficient-weighted absolute mass is at most N and the final one is strictly above N. For any positive tolerance, one positive position spacing gives exact mass N at some parameter in [0,1], bounds the absolute-mass defect uniformly on the segment, and bounds the product integrals of distinct translates for the main and auxiliary families by the tolerance.", DescribeRole.Theorem),
            Entry("exact-mass-with-uniform-quadratic-estimates", "exact_mass_with_uniform_quadratic_estimates", "Exact mass with uniform quadratic estimates",
                "For finite real Schwartz families and endpoint coefficients of absolute value at most one, assume the initial coefficient-weighted absolute mass is at most N and the final one is strictly above N. For any positive tolerance, one positive position spacing gives exact mass N at some parameter in [0,1] and keeps the squared integrals of the main and auxiliary mixtures within that tolerance of their diagonal sums throughout the segment.", DescribeRole.Theorem),
            Entry("thermal-packet-profile-estimate", "thermal_packet_profile_estimate", "Thermal packet profile estimate",
                "For k positive, N ≥ 1, E > 0, A > 0, s > 0 and κ ≥ 0, assume 1/s + sκ/k ≤ E/2. The real Schwartz profiles have thermal absolute mass one and packet absolute mass above 2N − 1, squared integrals A/s and A, and summed directional-derivative squared integrals 2A/s² and 2Aκ. A finite translated mixture with weights 1 − t/2 and t/(2k) for some t in [0,1] has exact absolute mass N, positive squared integral, and summed directional-derivative squared integral less than 2 E times its squared integral.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
