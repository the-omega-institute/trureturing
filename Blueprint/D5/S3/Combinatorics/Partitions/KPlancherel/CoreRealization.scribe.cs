using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class CoreRealizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Least positive residue gaps determine the ordered runner thresholds for a reduced shape. An abacus translation normalizes the charge and yields a native Young diagram with exactly those bounded rows.", H("CoreRealization"), Blocks(
            Paragraph(Text("Least positive residue gaps determine the ordered runner thresholds for a reduced shape. An abacus translation normalizes the charge and yields a native Young diagram with exactly those bounded rows.")),
            Describe.Lean(DescribeId.Create("corerealization-labelledmove-of-mem-projectedcolumns"),
                DeclarationHandle.Create(Module + ".labelledMove_of_mem_projectedColumns"), H("labelledMove_of_mem_projectedColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem labelledMove_of_mem_projectedColumns (m μ : Reduced k) (i : Fin k) (h : i ∈ projectedColumns m μ) : LabelledMove (reducedCycle m) (reducedCycle μ) i.castSucc ((reducedCycle m).symm i.castSucc)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corerealization-exists-core-of-reduced"),
                DeclarationHandle.Create(Module + ".exists_core_of_reduced"), H("exists_core_of_reduced"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem exists_core_of_reduced (m : Reduced k) : ∃ κ : YoungDiagram, IsCore k κ ∧ boundedRows k κ = rows (liftReduced m)"))), DescribeRole.Theorem)), []));
}
