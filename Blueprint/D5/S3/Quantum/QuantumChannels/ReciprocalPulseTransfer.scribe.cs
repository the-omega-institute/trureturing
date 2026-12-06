using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class ReciprocalPulseTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer.";
    private const string Observer = "D5/L/Observer/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which split of two reciprocal pulses best preserves entanglement at fixed exchange probability?",
        H("A fresh thermal receiver and two reciprocal pulses"), Blocks(
            Node("pulse", "Pulse", "Calibrated rotation",
                "The local real target rotation has rows (c,−v) and (v,c), with c²+v²=1. Its flip probability is v². A Hadamard-dressed controlled phase has target eⁱᵅ⁄² exp(−iαX/2). A fixed diagonal change of local axes converts its X rotation into a real rotation. Its conditional scalar is a diagonal phase on the control. On the first pulse it may be moved to the source input and on the second to the receiver output. Thermal preparation and source dephasing commute with the respective diagonal changes. The spectrum of the partially transposed Choi state is invariant under these input and output basis changes.", DescribeRole.Definition),
            Node("transfer", "receiverUnit", "Transfer of a source matrix unit",
                "The fresh receiver has excited population b. The first pulse is controlled by the source, then source dephasing multiplies its off-diagonal blocks by s, and the second pulse is controlled by the receiver. The matrix-unit formula sums over the receiver’s two initial populations and the source’s two discarded final values. Complex inputs follow by linear extension. The channel interpretation uses 0≤s≤1, and the algebraic optimum permits any real s.", DescribeRole.Definition),
            Node("choi", "ptChoi", "Output partial transpose",
                "In input-reference then receiver order the four-by-four real matrix is twice the partially transposed normalized Choi state. Its determinant is sixteen times the normalized determinant. For physical qubit channels, the two-qubit determinant and Choi separability criteria identify a negative determinant with a channel able to retain entanglement. The theorem computes the circuit’s own determinant in this convention.", DescribeRole.Definition, AssessedProvenance.FromRepo(LibraryNoteRef.Create(Observer+"augusiakdemianowiczhorodecki2008determinant"),LibraryNoteRef.Create(Observer+"horodeckishorruskai2003breaking"))),
            Node("least", "least_split", "Optimal split and every equality case",
                "Let A,B be the two flip probabilities and u=AB. At fixed u the minimum determinant is [b²−(1−b)²s²u][(1−b)²−b²s²u]. It is attained with A=1 and B=u. For 0≤b≤1, all minimizers are classified by u=0, b=1/2, A=1, or s=0 with b equal to either endpoint. To see the loss for any split, put p=b(1−b). Its excess determinant is u(1−2b)²(1−A)[p+(1−p)s²]. The minimum concerns this determinant witness at fixed exchange probability.", DescribeRole.Theorem),
            Paragraph(Text("Written interpretation. At two full pulses the four eigenvalues of the normalized partial transpose are [(1−b)±bs]/2 and [b±(1−b)s]/2. In the positive-temperature population range 0≤b≤1/2 and for 0≤s≤1, the smallest is [b−(1−b)s]/2. The channel is entanglement breaking precisely for b≥s/(1+s), including equality. At any fixed u the optimized threshold is b<s√u/(1+s√u) for possible entanglement transfer. These conclusions use the independently established two-qubit separability and channel criteria. A measured gravitational realization further needs independent calibration of the two pulses, dephasing and thermal preparation.")))));

    private static DocumentBlock Node(string id, string name, string title, string text, DescribeRole role,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);
}
