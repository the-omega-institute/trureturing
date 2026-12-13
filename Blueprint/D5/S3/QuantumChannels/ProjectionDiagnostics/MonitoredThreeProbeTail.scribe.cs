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
                    Paragraph(Text("The first two potentially nonzero probabilities fix the moduli "
                        + "of the first two column parameters. After rephasing, the third fixes the "
                        + "real part of the remaining unit phase. Conjugation preserves the "
                        + "squared moduli at every probe. If either of the first two parameters "
                        + "vanishes, rephasing removes the final phase as well."))),
                DescribeRole.Theorem)),
        [DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(Owner + "CyclicMonitoredContraction")),
         DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(Owner + "MonitoredReturnConservation"))]));
}
