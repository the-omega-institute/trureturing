using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class CoreCornerPacketsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adding all corners of one residue changes the adjacent runner thresholds. Their ranks determine the resulting raw row update.", H("CoreCornerPackets"), Blocks(
            Paragraph(Text("Adding all corners of one residue changes the adjacent runner thresholds. Their ranks determine the resulting raw row update.")),
            Describe.Lean(DescribeId.Create("corecornerpackets-content"),
                DeclarationHandle.Create(Module + ".content"), H("content"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corecornerpackets-consecutive-residue-ne"),
                DeclarationHandle.Create(Module + ".consecutive_residue_ne"), H("consecutive_residue_ne"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-corner-boundary"),
                DeclarationHandle.Create(Module + ".sameResidue_corner_boundary"), H("sameResidue_corner_boundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-runner-eq-iff"),
                DeclarationHandle.Create(Module + ".runner_eq_iff"), H("runner_eq_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-tailmin-runner"),
                DeclarationHandle.Create(Module + ".tailMin_runner"), H("tailMin_runner"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-occupancy-changes"),
                DeclarationHandle.Create(Module + ".sameResidue_occupancy_changes"), H("sameResidue_occupancy_changes"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-core-packet"),
                DeclarationHandle.Create(Module + ".sameResidue_core_packet"), H("sameResidue_core_packet"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-rankedrunner-of-packet"),
                DeclarationHandle.Create(Module + ".rankedRunner_of_packet"), H("rankedRunner_of_packet"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-boundedrow-update"),
                DeclarationHandle.Create(Module + ".sameResidue_boundedRow_update"), H("sameResidue_boundedRow_update"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
