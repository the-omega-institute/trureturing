using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.TwirledThreshold;

internal sealed class CanonicalTwirledPetzThresholdDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The canonical twirled-Petz channel satisfies the four-thirds infidelity bound and has the exact same recoverable region and threshold as ordinary Petz recovery.",
        H("Canonical twirled-Petz channel and QEC threshold equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twirled-rotated-action"),
                DeclarationHandle.Create(Prefix + "rotatedPetzAction"),
                H("Support-completed rotated Petz map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The matrix action of the support-completed rotated Petz recovery channel at rotation parameter t, combining the rotated Petz Kraus sum with the reference reset on the output kernel."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twirled-rotated-fidelity"),
                DeclarationHandle.Create(Prefix + "rotatedFidelity"),
                H("Fixed-rotation squared entanglement fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The double sum of squared moduli of traces giving the canonical squared entanglement fidelity f_t of the support-completed rotated Petz decoder at rotation parameter t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twirled-canonical-fidelity"),
                DeclarationHandle.Create(Prefix + "twirledFidelity"),
                H("Canonical twirled-Petz squared entanglement fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The Lebesgue integral of beta0(t) f_t over the real line, where beta0(t) = pi / (2 (cosh(pi t) + 1))."))),
                DescribeRole.Definition),
            Entry("twirled-exists-canonical-channel", "exists_canonicalTwirledPetzChannel",
                "Existence, exact fidelity, and four-thirds comparison of the canonical twirled-Petz quantum channel",
                "Integrating the entries of the support-completed rotated Petz map against beta0(t) defines a genuine finite-dimensional completely positive trace-preserving quantum channel. Complete positivity follows from integrating the amplified positive semidefinite quadratic forms pointwise; trace preservation follows from unit normalization of beta0; linearity of canonical entanglement fidelity yields fidelity(R, twirled comp noise) = twirledFidelity K sigma; and combining this identity with the ordinary completed Petz bridge yields 1 - F(petz comp noise) <= 1 - F(twirled comp noise) <= (4 / 3) (1 - F(petz comp noise)) for every completed ordinary Petz channel."),
            Entry("twirled-ordinary-petz-bridge", "ordinaryPetz_fidelity_eq_rotatedFidelity_zero",
                "Ordinary completed Petz fidelity equals rotatedFidelity at zero",
                "Any recovery channel acting by the ordinary Petz Kraus family sqrt(R) K_a* W_tau plus the output-kernel reference reset has canonical squared entanglement fidelity equal to rotatedFidelity K sigma 0."),
            Entry("twirled-four-thirds-bounds", "canonical_twirledPetz_infidelity_bounds",
                "Two-sided canonical twirled-Petz infidelity bounds",
                "For every finite-dimensional density state sigma and trace-preserving Kraus family K, 1 - f_0 <= 1 - f_tw <= (4 / 3) (1 - f_0), uniformly in all dimensions. The lower bound integrates f_t <= f_0 against beta0, and the upper bound integrates 1 - f_t <= (1 + t^2) (1 - f_0) using integral beta0 = 1 and integral t^2 beta0(t) dt = 1 / 3."),
            Entry("twirled-threshold-equivalence", "kim_twirled_petz_threshold_equivalence",
                "Filter-general recovery equivalence between twirled, rotated, and ordinary Petz",
                "For any family of finite-dimensional states and trace-preserving Kraus noise channels indexed along any filter, canonical twirled-Petz squared entanglement fidelity converges to one if and only if ordinary Petz squared entanglement fidelity converges to one, and the same equivalence holds for every fixed rotation parameter t."),
            Entry("twirled-region-threshold-eq", "kim_recoverable_region_and_threshold_eq",
                "Equality of recoverable regions and thresholds",
                "For every real-parameterized code and noise family, the set of parameters at which canonical twirled-Petz entanglement fidelity tends to one equals the corresponding set for ordinary Petz recovery, and likewise for every fixed rotation parameter t. Consequently, their threshold suprema coincide identically."))));

    private static DocumentBlock Entry(string id, string selector, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + selector),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);
}
