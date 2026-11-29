using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ResidueCycleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full residue periods and a final open arc count the native bounded rows. Reduction keeps the open-arc remainders. The resulting permutation is exactly the cycle from the reduced multiplicities.", H("ResidueCycle"), Blocks(
            Paragraph(Text("Full residue periods and a final open arc count the native bounded rows. Reduction keeps the open-arc remainders. The resulting permutation is exactly the cycle from the reduced multiplicities.")),
            Describe.Lean(DescribeId.Create("residuecycle-residuearccount"),
                DeclarationHandle.Create(Module + ".residueArcCount"), H("residueArcCount"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("residuecycle-rowmultiplicity-eq-periods-add-arc"),
                DeclarationHandle.Create(Module + ".rowMultiplicity_eq_periods_add_arc"), H("rowMultiplicity_eq_periods_add_arc"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("residuecycle-residueword"),
                DeclarationHandle.Create(Module + ".residueWord"), H("residueWord"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("residuecycle-residueword-nodup"),
                DeclarationHandle.Create(Module + ".residueWord_nodup"), H("residueWord_nodup"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("residuecycle-residueword-count-of-rotation"),
                DeclarationHandle.Create(Module + ".residueWord_count_of_rotation"), H("residueWord_count_of_rotation"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("residuecycle-reducedcycle-eq-residueword"),
                DeclarationHandle.Create(Module + ".reducedCycle_eq_residueWord"), H("reducedCycle_eq_residueWord"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
