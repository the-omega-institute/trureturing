using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class DirectedIsingVisibilityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/DirectedIsingVisibilityRefutation.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/anonymous2026classicalfeedback");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can fixed-direction classical feedback reach the signalling lower bound for every dephased two-qubit phase gate?",
        H("A binary observation separates the calibrated channel"),
        Blocks(
            Node("path", "Path", "The two local path labels", "Each basis state records one binary path at Alice and one at Bob.", DescribeRole.Definition),
            Node("joint", "Joint", "The two-qubit matrix", "The joint path basis indexes both rows and columns of a complex matrix.", DescribeRole.Definition),
            Node("balanced", "balanced", "A balanced product probe", "Both clocks start in the equal positive superposition of their two paths. Every matrix entry of this independent joint preparation equals one quarter.", DescribeRole.Definition),
            Node("phase", "phase", "The relative Ising phase", "Switching on the interaction multiplies even parity by (4+3i)/5 and odd parity by one. Its relative sine is 3/5.", DescribeRole.Definition),
            Node("calibrated", "calibrated", "A compulsory final dephasing", "One of four equally weighted branches flips Alice’s phase, so her single-path coherence retains one half while Bob’s is preserved. The noisy interacting channel applies the relative unitary before this noise. The classical comparison applies the very same noise after its simulator.", DescribeRole.Definition),
            Node("output", "output", "Channel output", "Apply the completely positive map of the trace-preserving channel to the path matrix.", DescribeRole.Definition),
            Node("effect", "effect", "Phase-sensitive binary effect", "The detector projects onto a normalized vector with amplitude 1/2 on each even-parity path and (5−12i)/26 on each odd-parity path. Its Born probability may also be reconstructed with local Pauli settings XX, YZ and ZY.", DescribeRole.Definition),
            Node("settings", "three_settings", "Three local Pauli settings", "Four times the projector equals I + XX + (5/13)(XI + IX) − (12/13)(YZ + ZY). The two single-site means use the same XX trials.", DescribeRole.Theorem),
            Node("claim", "claim", "Approximating the signalling floor", "The fixed-direction question following Proposition 6 in the December 3, 2026 manuscript asks when the bound is tight (doi:10.5281/zenodo.24763416). Here the bound is 3/20. We test a larger class of simulators whose output on the balanced product probe is separable before final noise. Every fixed-direction LOCC protocol satisfies this condition. The proposed approximation would reach the floor to every positive tolerance in this larger class.", DescribeRole.Definition),
            Node("result", "result", "A strict operational gap", "The target probability is 363/520. For product states the calibrated detector is linear in Bob’s Bloch vector. Its maximum for a given Alice coordinate is bounded using the Bloch ball and a completed square. Mixing leaves the probability at most 216/407. The binary effect lower-bounds the trace distance, and this product probe with a one-dimensional reference lower-bounds the finite half-diamond distance. Thus a fixed positive tolerance already rules out the proposed approximation.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), id == "claim" ? AssessedProvenance.FromRepo(Source) : AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: id == "result"
                ? new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("anonymous-2026-fixed-direction-ising-signalling-bound"),
                    ResolutionKind.Refuted)
                : null);
}
