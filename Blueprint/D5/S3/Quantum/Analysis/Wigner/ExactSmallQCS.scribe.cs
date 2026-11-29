using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class ExactSmallQCSDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact prescribed-mass infimum for the one-mode weak commutator ratio.",
        H("ExactSmallQCS"),
        Blocks(
            Entry("squaredquadraturevalues", "squaredQuadratureValues", "Squared Quadrature Values",
                "At real mass N this set contains the ratio of the sum of adjoint-product commutator traces to twice the purity for positive trace-one integral operators with square-integrable kernels, integrable real Wigner profile of exact absolute mass N, and Hilbert–Schmidt weak commutators on both full first domains.", DescribeRole.Definition),
            Entry("squaredquadraturevalues-pos", "squaredQuadratureValues_pos", "Squared Quadrature Values pos",
                "Every member of the squared quadrature ratio set is strictly positive.", DescribeRole.Theorem),
            Entry("squaredquadraturevalues-approach-zero", "squaredQuadratureValues_approach_zero", "Squared Quadrature Values approach zero",
                "For every real N at least one and every positive real squared threshold E there exists a member of the squared quadrature ratio set strictly below E. The construction uses the finite-photon theorem and extends its momentum pairing to the full first domain.", DescribeRole.Theorem),
            Entry("squaredquadraturevalues-infimum", "squaredQuadratureValues_infimum", "Squared Quadrature Values infimum",
                "For every real N at least one the infimum of the squared quadrature ratio set is zero and zero is absent from the set. Taking E equal to epsilon squared gives QCS strictly below every epsilon greater than zero, so the minimum in Arnhem et al. Eq. (130) is unattained at every finite level. The infimum interpretation gives zero identically and refutes the unrestricted divergence (131) and asymptotic (132).", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("arnhem-2026-wigner-negativity-qcs"), ResolutionKind.Refuted)))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role, openProblemResolutionClaim: resolution);
}
