using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class FiniteKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strictly positive harmonic function gives a probability transition by diagonal scaling. Reversal through an involution supplies the stationary product. A maximizer of the ratio of any stationary vector to that product forces the same ratio along every positive edge.", H("FiniteKernel"), Blocks(
            Paragraph(Text("A strictly positive harmonic function gives a probability transition by diagonal scaling. Reversal through an involution supplies the stationary product. A maximizer of the ratio of any stationary vector to that product forces the same ratio along every positive edge.")),
            Describe.Lean(DescribeId.Create("finitekernel-stationary"),
                DeclarationHandle.Create(Module + ".Stationary"), H("Stationary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finitekernel-stationaryprobability"),
                DeclarationHandle.Create(Module + ".StationaryProbability"), H("StationaryProbability"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finitekernel-doob"),
                DeclarationHandle.Create(Module + ".doob"), H("doob"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finitekernel-doob-row-sum"),
                DeclarationHandle.Create(Module + ".doob_row_sum"), H("doob_row_sum"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitekernel-stationary-product"),
                DeclarationHandle.Create(Module + ".stationary_product"), H("stationary_product"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitekernel-unique-normalized-product"),
                DeclarationHandle.Create(Module + ".unique_normalized_product"), H("unique_normalized_product"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
