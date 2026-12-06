using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement;

internal sealed class LatitudeEnsembleDefectDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How different can a Ramsey readout be for two preparations of the same clock state?",
        H("Sharp ensemble comparison on a finite set of populations"),
        Blocks(
            Node("state", "density", "Clock preparations and weighted coherences",
                "Each latitude has population p and a pure-state coherence of magnitude k = √(p(1−p)). Classical weights sum to one. The average phase at each latitude lies in the disk of its assigned weight. A disk entry splits into two antipodal pure phases with nonnegative weights. The off-diagonal entry of the output is obtained by multiplying the coherence at each latitude by its prescribed complex factor c.", DescribeRole.Definition),
            Node("port", "bright", "One common Ramsey port",
                "A balanced interference readout with phase zero measures one half plus the real part of the density matrix’s upper off-diagonal entry.", DescribeRole.Definition),
            Node("pairs", "gaps", "Comparison at equal input",
                "The two ensembles must have identical input matrices, including the diagonal populations. Apply the same response law and compare the absolute difference of the two bright-port probabilities.", DescribeRole.Definition),
            Node("result", "sharp_ramsey", "The sharp probability difference",
                "For any finite nonempty grid, the largest observable difference is twice the infimum, over one complex constant z, of the maximum of k|c−z|. It vanishes exactly when c is constant on all latitudes with nonzero coherence. Pure energy eigenstates impose no restriction. The upper bound subtracts a common z at equal input, which cancels in the output difference. For the converse, Hahn–Banach supplies a norming functional on the quotient by the span of k. The proof constructs two preparations from its coefficients. Their phase sums have opposite signs and equal populations, their inputs agree, and the common phase-zero readout attains the bound. The conclusion treats this finite set of populations and a common detector. Extending a finite check to a continuous, unsampled response requires additional information about that response.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
