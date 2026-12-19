using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels.ProjectionDiagnostics;

internal sealed class MonitoredThreeProbeTailDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumChannels/ProjectionDiagnostics/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three early probabilities determine the monitored return law when two cyclic directions remain.",
        H("Three probes determine the delayed return law"),
        Blocks(
            Describe.Lean(DescribeId.Create("monitored-three-probe-tail"),
                DeclarationHandle.Create(Owner + "MonitoredThreeProbeTail.three_probes_determine"),
                H("The entire first-return law from three probes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/grunbaum2013recurrence")),
                Blocks(
                    Paragraph(Text("In a cyclic space of dimension m+2, suppose the first m-1 positive "
                        + "ordinary overlaps vanish. The first m orbit vectors are orthonormal. The "
                        + "unitary maps the last of these vectors and the two remaining directions "
                        + "onto the detected line and the same two-dimensional complement.")),
                    Paragraph(Text("Two such preparations with matching return probabilities at "
                        + "probes m and m+1 have the same full law if they also match at probe "
                        + "m+2 whenever both earlier probabilities are positive.")),
                    Paragraph(Text("The first two potentially nonzero probabilities fix the moduli "
                        + "of the first two column parameters. After rephasing, the third fixes the "
                        + "real part of the remaining unit phase. Conjugation preserves the "
                        + "squared moduli at every probe. If either of the first two parameters "
                        + "vanishes, rephasing removes the final phase as well."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("monitored-two-probes-insufficient"),
                DeclarationHandle.Create(Owner + "MonitoredThreeProbeTail.two_probes_insufficient"),
                H("A three-dimensional example with two matching probes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/grunbaum2013recurrence")),
                Blocks(
                    Paragraph(Text("Two cyclic preparations in dimension three have first-return "
                        + "probabilities 1/4 and 9/64 at the first two probes. Their third "
                        + "probabilities are 225/1024 and 441/1024.")),
                    Paragraph(Text("Both unitaries use the same first two columns in the terminal "
                        + "orthonormal basis. The third column differs by a sign. The surviving "
                        + "state reaches the third basis direction after two steps, so this sign "
                        + "changes the third probability."))),
                DescribeRole.Theorem)),
        [DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(Owner + "CyclicMonitoredContraction")),
         DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(Owner + "MonitoredReturnConservation"))]));
}
