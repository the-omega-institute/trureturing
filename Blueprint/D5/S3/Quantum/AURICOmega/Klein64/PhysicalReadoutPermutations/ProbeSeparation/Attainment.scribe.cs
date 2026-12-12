using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation;

internal sealed class AttainmentDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An impossible ordered-cell relabeling attains the sharp probe distance",
        H("An impossible ordered-cell relabeling attains the sharp probe distance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physical-exact-incident-edge-swap"),
                DeclarationHandle.Create(Owner + ".attains_all_probes_of_labels"),
                H("The exact errors for a prescribed pair of exchanged edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose three distinct labels x, y, z. Exchange the entire edges xy and xz. For each basis or balanced-pair probe there is a density whose readout has total variation exactly one minus half the square root of three for the probes on xy and xz, and zero for each other probe."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-invalid-relabelling-attains-distance"),
                DeclarationHandle.Create(Owner + ".attains_all_probes"),
                H("Swapping two incident edges attains the independent-output bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In any finite dimension at least three, there is an invalid permutation obtained by exchanging both directions of two edges with a common endpoint. For each basis or balanced-pair probe there is a density with total variation exactly one minus half the square root of three on the two exchanged edges, and zero on each other probe.")),
                    Paragraph(Text("The unchanged probes use their original density. Each changed probe uses a positive matrix on the three involved labels with a rank-one block on the displaced edge. Normalization preserves the readout. That output gives equality in total variation."))),
                DescribeRole.Theorem))));
}
