using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class UnreadProjectiveCompositionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Quantum/Measurement/Dephasing/UnreadProjectiveComposition.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition of unread projective cuts",
        H("When two projective cuts have a single-cut readout"),
        Blocks(
            Paragraph(Text("Each cut is a complete projective measurement with its outcome discarded. "
                + "The underlying map is the sum of the compressions by the port projections. "
                + "The classification and eight-mode example are requested in "
                + "https://github.com/the-omega-institute/trureturing-requests/issues/1389.")),
            Entry("port-ray", "Pure rays within one port", "ray_of_port",
                "A ray in the range of the selected idempotent port is fixed by the unread sum. "
                + "That port reproduces its rank-one matrix. The other self-adjoint ports "
                + "annihilate it by orthogonality to the selected port."),
            Entry("classification", "Single-cut realizability", "single_cut_iff",
                "If the composite equals one projective cut on density states, every pure ray in "
                + "each of its port ranges is fixed by both component cuts. The Hilbert–Schmidt "
                + "orthogonal decompositions force both fixed-point identities. The two original "
                + "families preserve each such ray, so their projectors commute there. The port "
                + "ranges span the whole space. In the other direction, the products of commuting "
                + "port projections form a realizing measurement."),
            Entry("canonical-channel", "Equality of canonical quantum channels", "single_quantum_channel_iff",
                "A complete projector family supplies finite Kraus operators. Its canonical "
                + "completely positive trace-preserving map acts by the same Lüders sum on every "
                + "matrix. The composite equals the unread channel of some complete projective "
                + "measurement exactly when the two original families commute pairwise."),
            Entry("joint-measurement", "The nonzero product ports", "nonzero_joint_realizes",
                "Multiplying one projector from each cut gives a complete family when the "
                + "projectors commute. Products that vanish contribute zero to the resolution of "
                + "the identity and to the compressed matrix sum. Removing them gives exactly "
                + "the nonzero ports of the realizing cut."),
            Entry("ports-unique", "Nonzero projectors are uniquely determined", "every_realizing_port",
                "On the range of any realizing port, each competing port sends every vector to "
                + "a scalar multiple of itself. Linearity makes the action a single scalar on the "
                + "range. Idempotence gives zero or one. Applying the argument in both directions "
                + "matches the nonzero realizing ports bijectively to the nonzero product ports."),
            Entry("walsh-eight", "The eight-mode Walsh experiment", "walsh_eight_channel_and_choi",
                "First the coordinate cut keeps the diagonal. Each column of the normalized "
                + "eight-mode Walsh matrix has squared entry modulus one eighth, so the subsequent "
                + "Walsh cut sends every matrix X to tr(X) I/8. The Choi matrix of "
                + "the composition is I/8 in dimension "
                + "64. Every one of the 64 ordered branches has squared Hilbert–Schmidt norm "
                + "one eighth, and distinct branches are orthogonal."))));

    private static DocumentBlock Entry(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
