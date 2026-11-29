using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class WeakCoversDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The raw weak-cover relation is a strict core inclusion with cells of a single residue. Legal columns describe the exact multiplicity updates and raise degree by one.", H("WeakCovers"), Blocks(
            Paragraph(Text("The raw weak-cover relation is a strict core inclusion with cells of a single residue. Legal columns describe the exact multiplicity updates and raise degree by one.")),
            Describe.Lean(DescribeId.Create("weakcovers-runner-of-val"),
                DeclarationHandle.Create(Module + ".runner_of_val"), H("runner_of_val"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-runner-pred-iff"),
                DeclarationHandle.Create(Module + ".runner_pred_iff"), H("runner_pred_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-exists-sameresidue-core-packet"),
                DeclarationHandle.Create(Module + ".exists_sameResidue_core_packet"), H("exists_sameResidue_core_packet"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-weakcover"),
                DeclarationHandle.Create(Module + ".WeakCover"), H("WeakCover"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weakcovers-rawcolumntarget"),
                DeclarationHandle.Create(Module + ".rawColumnTarget"), H("rawColumnTarget"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weakcovers-weakcovercolumns"),
                DeclarationHandle.Create(Module + ".weakCoverColumns"), H("weakCoverColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weakcovers-boundedrows-eq-rows-of-counts"),
                DeclarationHandle.Create(Module + ".boundedRows_eq_rows_of_counts"), H("boundedRows_eq_rows_of_counts"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-sameresidue-rawcolumntarget"),
                DeclarationHandle.Create(Module + ".sameResidue_rawColumnTarget"), H("sameResidue_rawColumnTarget"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weakcovers-degree-rawcolumntarget"),
                DeclarationHandle.Create(Module + ".degree_rawColumnTarget"), H("degree_rawColumnTarget"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
