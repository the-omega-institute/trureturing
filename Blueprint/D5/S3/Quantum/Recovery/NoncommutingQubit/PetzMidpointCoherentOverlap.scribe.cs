using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.NoncommutingQubit;

internal sealed class PetzMidpointCoherentOverlapDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A midpoint matrix estimate for the overlap of two arbitrary conditional densities.",
        H("Coherent midpoint overlap for ordinary Petz recovery"),
        Blocks(
            Entry("midpoint", "midpoint", "Matrix midpoint",
                "For a finite complex square matrix Z, the midpoint M is (I + Z)/2.",
                DescribeRole.Definition),
            Entry("midpoint-effect", "midpointEffect", "Midpoint effect",
                "For a finite complex square matrix Z, the midpoint effect E is "
                + "(I + Re Z)/2, where Re Z is the Hermitian part (Z + Zᴴ)/2.",
                DescribeRole.Definition),
            Entry("midpoint-gram-bounds", "midpoint_grams_le_effect",
                "Both midpoint Gram bounds",
                "For any finite complex square matrix Z with ZᴴZ and ZZᴴ bounded above "
                + "by I in Löwner order, both MᴴM and MMᴴ are bounded above by E. "
                + "The differences are (I − ZᴴZ)/4 and (I − ZZᴴ)/4 respectively.",
                DescribeRole.Theorem),
            Entry("coherent-midpoint-overlap", "coherent_midpoint_overlap",
                "Overlap of two positive semidefinite matrices",
                "Let A and B be positive semidefinite complex matrices on the same finite "
                + "index set and suppose ZᴴZ ≤ I and ZZᴴ ≤ I in Löwner order. The "
                + "real trace of AZB is at most the product of the square roots "
                + "of the real traces of A²E and B²E. Completing the square bounds "
                + "Re(AZ) above by MᴴAM. Trace cyclicity and Hilbert–Schmidt "
                + "Cauchy–Schwarz then use MMᴴ for A and MᴴM for B.",
                DescribeRole.Theorem),
            Entry("conditional-midpoint-weights", "conditional_midpoint_weights",
                "Phase-aligned weights for two conditional states",
                "Let a and b be arbitrary complex density matrices on the same finite "
                + "index set, suppose ZᴴZ ≤ I and ZZᴴ ≤ I in Löwner order, and let p and q "
                + "be real with p + q = 1. There is a phase of modulus one such that its "
                + "product X with Z satisfies XᴴX ≤ I and XXᴴ ≤ I. The trace of √a X √b equals the "
                + "nonnegative real modulus x of the original trace of √a Z √b. "
                + "For the midpoint effect of X, write u and v for its real traces "
                + "against a and b. Both weights are in [0,1]. The square x² is at "
                + "most uv, at most u, and at most v. The real trace of (pa + qb)X "
                + "is 2(pu + qv) − 1. The conditional densities may be singular.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
