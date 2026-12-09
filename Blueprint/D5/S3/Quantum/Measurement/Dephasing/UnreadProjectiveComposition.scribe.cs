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
                "A ray in the range of a port is fixed by the unread measurement. The acting port "
                + "reproduces its rank-one matrix and all other ports annihilate it."),
            Entry("classification", "Single-cut realizability", "single_cut_iff",
                "If the composite equals one projective cut on density states, every pure ray in "
                + "each of its port ranges is fixed by both component cuts. The Hilbert–Schmidt "
                + "orthogonal decompositions force both fixed-point identities. The two original "
                + "families preserve each such ray, so their projectors commute there. The port "
                + "ranges span the whole space. In the other direction, the products of commuting "
                + "port projections form a realizing measurement."),
            Entry("joint-measurement", "The nonzero product ports", "nonzero_joint_realizes",
                "Multiplying one projector from each cut gives a complete family when the "
                + "projectors commute. Products that vanish contribute zero to the resolution of "
                + "the identity and to the compressed matrix sum. Removing them gives exactly "
                + "the nonzero ports of the realizing cut."),
            Entry("walsh-eight", "The eight-mode Walsh experiment", "walsh_eight_channel_and_choi",
                "The coordinate cut keeps the diagonal. Each column of the existing normalized "
                + "eight-mode Walsh matrix has squared entry modulus one eighth, so the Walsh "
                + "cut gives I/8 on every trace-one input. The Choi matrix is I/8 in dimension "
                + "64. Every one of the 64 ordered branches has squared Hilbert–Schmidt norm "
                + "one eighth, and distinct branches are orthogonal."))));

    private static DocumentBlock Entry(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
