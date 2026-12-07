using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.Witness;

internal sealed class FlatSignPinchingReadoutRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Flat signed preparations with equal diagonal and trace purity have different first-cut positivity.",
        H("What diagonal readings and purity miss in a two-by-four state"),
        Blocks(
            Node("site", "Site", "The computational basis",
                "Each of the eight basis addresses is a triple of bits. The first bit labels the two rows, and the last two label the four columns.", DescribeRole.Definition),
            Node("world", "world", "The half-pinched matrix",
                "A bit specifies a sign, with false encoding +1 and true encoding −1. For the resulting column s, the normalized pure state is ssᵀ/8. Erasing its off-diagonal entries gives I/8. Their equal mixture is Ω = (I + ssᵀ)/16.", DescribeRole.Definition),
            Node("purity", "purity", "Trace purity",
                "For a rational matrix M, the purity readout is the sum of MᵢⱼMⱼᵢ over all 64 ordered pairs. This equals the trace of its square.", DescribeRole.Definition),
            Node("first-transpose", "firstTranspose", "Partial transpose on the first bit",
                "The entry at ((a,u),(b,v)) of the partial transpose is M at ((b,u),(a,v)). The two-bit addresses u and v stay in their original positions.", DescribeRole.Definition),
            Node("positive-cut", "positiveCut", "The rational quadratic-form test",
                "The first partial transpose of the half-pinched matrix must have nonnegative quadratic form on every rational vector of length eight.", DescribeRole.Definition),
            Node("claim", "claim", "Proposed identifiability",
                "For any two choices of eight signs, assume all eight diagonal readings agree pairwise and the trace purities agree. The proposed implication says that the first-cut quadratic-form test then has the same outcome.", DescribeRole.Definition),
            Node("result", "result", "Two preparations with identical readings",
                "Take s with two rows ++++ and ++++, and t with rows ++++ and ++−−. Each diagonal entry is 1/8 and the common purity is 11/32. For s, sixteen times the quadratic form equals the square of the sum of coordinates plus the sum of their squares. For t, evaluate the partially transposed matrix on the vector with rows ++−− and −−−−. Its quadratic form is −3/2. Thus the sign pattern can change first-cut positivity while preserving both readings.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
