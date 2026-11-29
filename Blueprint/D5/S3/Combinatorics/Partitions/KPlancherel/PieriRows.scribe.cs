using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class PieriRowsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cancellation leaves exactly the incrementable rows for positive-width weak covers. Appending a length-one row supplies the zero-index column. The column-to-target map is injective before reduction.", H("PieriRows"), Blocks(
            Paragraph(Text("Cancellation leaves exactly the incrementable rows for positive-width weak covers. Appending a length-one row supplies the zero-index column. The column-to-target map is injective before reduction.")),
            Describe.Lean(DescribeId.Create("pierirows-weakrows"),
                DeclarationHandle.Create(Module + ".weakRows"), H("weakRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pierirows-sum-incrementedrows-eq-sum-weakrows"),
                DeclarationHandle.Create(Module + ".sum_incrementedRows_eq_sum_weakRows"), H("sum_incrementedRows_eq_sum_weakRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-weakcovertargets"),
                DeclarationHandle.Create(Module + ".weakCoverTargets"), H("weakCoverTargets"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pierirows-sourcepolynomial-oneboxpieri-iff-signedsum"),
                DeclarationHandle.Create(Module + ".sourcePolynomial_oneBoxPieri_iff_signedSum"), H("sourcePolynomial_oneBoxPieri_iff_signedSum"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-mem-pos-le"),
                DeclarationHandle.Create(Module + ".rows_mem_pos_le"), H("rows_mem_pos_le"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-liftreduced-get-lt"),
                DeclarationHandle.Create(Module + ".rows_liftReduced_get_lt"), H("rows_liftReduced_get_lt"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-rawcolumntarget-zero"),
                DeclarationHandle.Create(Module + ".rows_rawColumnTarget_zero"), H("rows_rawColumnTarget_zero"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-rows-rawcolumntarget-set"),
                DeclarationHandle.Create(Module + ".rows_rawColumnTarget_set"), H("rows_rawColumnTarget_set"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-raisingpolynomialrows-set-increase"),
                DeclarationHandle.Create(Module + ".raisingPolynomialRows_set_increase"), H("raisingPolynomialRows_set_increase"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-pieri-of-polynomial"),
                DeclarationHandle.Create(Module + ".pieri_of_polynomial"), H("pieri_of_polynomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-mem-weakrows-iff"),
                DeclarationHandle.Create(Module + ".mem_weakRows_iff"), H("mem_weakRows_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pierirows-first-of-mem-weakrows"),
                DeclarationHandle.Create(Module + ".first_of_mem_weakRows"), H("first_of_mem_weakRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
