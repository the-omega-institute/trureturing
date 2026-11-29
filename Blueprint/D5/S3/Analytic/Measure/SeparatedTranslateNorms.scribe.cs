using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Measure;

internal sealed class SeparatedTranslateNormsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Measure/SeparatedTranslateNorms.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Norm estimates and exact absolute mass of separated translates.",
        H("SeparatedTranslateNorms"),
        Blocks(
            Entry("weighted-norm-defect", "weighted_norm_defect", "Weighted norm defect",
                "Integrating the disjoint-window reverse triangle inequality bounds the absolute-mass defect by twice the coefficient-weighted exterior tails.", DescribeRole.Theorem),
            Entry("exact-mass-of-separated-translates", "exact_mass_of_separated_translates", "Exact mass of separated translates",
                "For nonnegative weights along a segment, suitably separated position translates attain the prescribed absolute mass by continuity and the intermediate value theorem.", DescribeRole.Theorem),
            Entry("exact-mass-with-small-cross-terms", "exact_mass_with_small_cross_terms", "Exact mass with small cross terms",
                "One separation yields exact absolute mass and uniformly small quadratic cross terms for the finite auxiliary Schwartz families.", DescribeRole.Theorem),
            Entry("exact-mass-with-uniform-quadratic-estimates", "exact_mass_with_uniform_quadratic_estimates", "Exact mass with uniform quadratic estimates",
                "The separation gives uniform estimates for the integrals of the squared weighted mixtures along the complete weight segment, in addition to attaining the prescribed mass.", DescribeRole.Theorem),
            Entry("thermal-packet-profile-estimate", "thermal_packet_profile_estimate", "Thermal packet profile estimate",
                "Given the stated mass and square-integral identities of the two real Schwartz profiles, a finite translated mixture has exact mass, positive squared integral, and gradient square integral less than twice the positive squared threshold times its squared integral.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
