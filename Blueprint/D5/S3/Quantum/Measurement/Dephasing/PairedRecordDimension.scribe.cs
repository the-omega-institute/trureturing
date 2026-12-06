using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class PairedRecordDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much environmental Hilbert space do six clock visibilities require?",
        H("Four records in two pairs"), Blocks(
            Node("records", "Realizable", "Measured records",
                "The columns of a complex d-by-four matrix are the four conditional environment vectors. The unit diagonal of their Gram matrix normalizes every column. Each of the two within-pair overlaps has magnitude s and each of the four cross-pair overlaps has magnitude t. Their complex phases are free. Galvão and Brod bound overlaps of pure states from measured pairs. The present calculation specifies the least dimension for these four records.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Observer/galvaobrod2020overlaps"))),
            Node("conditions", "Allowed", "Dimension thresholds",
                "Both magnitudes lie in [0,1]. In dimension zero there are no unit vectors. In dimension one all magnitudes must be one. In dimension two either s=1 or 2t²=1+s² or 2t²=1−s². In dimension three both 1−s≤2t and 2t²≤1+s² must hold. Every dimension at least four requires only the upper inequality.",
                DescribeRole.Definition),
            Node("result", "visibility_iff", "Exact attainability",
                "For every natural dimension and all real s,t the conditions are equivalent to existence of the four records. Testing the positive matrix of squared overlaps on (1,1,−1,−1) gives the global upper bound. Four vectors in three dimensions have singular Gram matrix, so strict diagonal dominance excludes s+2t<1. In two dimensions the real Bloch vectors have Gram matrix of rank at most three. Its determinant factors into a squared within-pair difference and the two qubit branch factors. For the converse each pair uses a common and an opposite component, with a relative imaginary phase between the pairs. Rotating these components into independent axes preserves both within-pair magnitudes and continuously sets the cross magnitude. At s=0 the overlaps t=0, 1/2 and 1/√2 require four, three and two dimensions respectively. For a calibrated factor 0<r≤1 on cross pairs, observing a common visibility s asks for t=s/r. Thus every residual environment obeys s≤r/√(2−r²), and the bound is attainable. Fixing positive real phases imposes another constraint. Four records span at most four dimensions even in an infinite ambient Hilbert space.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
