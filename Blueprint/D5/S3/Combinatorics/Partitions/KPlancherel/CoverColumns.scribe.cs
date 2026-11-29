using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class CoverColumnsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite sum over the legal raw columns realizes the one-step ratio in the paper. The abacus characterizes each positive-width column by the first occupied position after the boundary vacancy.", H("CoverColumns"), Blocks(
            Paragraph(Text("A finite sum over the legal raw columns realizes the one-step ratio in the paper. The abacus characterizes each positive-width column by the first occupied position after the boundary vacancy.")),
            Describe.Lean(DescribeId.Create("covercolumns-projectedcolumns"),
                DeclarationHandle.Create(Module + ".projectedColumns"), H("projectedColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("covercolumns-residueword-formperm-apply"),
                DeclarationHandle.Create(Module + ".residueWord_formPerm_apply"), H("residueWord_formPerm_apply"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-residueword-exchange"),
                DeclarationHandle.Create(Module + ".residueWord_exchange"), H("residueWord_exchange"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-residueword-predecessor"),
                DeclarationHandle.Create(Module + ".residueWord_predecessor"), H("residueWord_predecessor"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-rows-injective"),
                DeclarationHandle.Create(Module + ".rows_injective"), H("rows_injective"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-rawcolumntarget-injective"),
                DeclarationHandle.Create(Module + ".rawColumnTarget_injective"), H("rawColumnTarget_injective"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-weakcovercolumns-iff-first-occupied-row"),
                DeclarationHandle.Create(Module + ".weakCoverColumns_iff_first_occupied_row"), H("weakCoverColumns_iff_first_occupied_row"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-occupied-after-hole-of-ge-height"),
                DeclarationHandle.Create(Module + ".occupied_after_hole_of_ge_height"), H("occupied_after_hole_of_ge_height"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-abacushole-prev-of-not-occupied"),
                DeclarationHandle.Create(Module + ".abacusHole_prev_of_not_occupied"), H("abacusHole_prev_of_not_occupied"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-shorthookcount-prev-eq-iff"),
                DeclarationHandle.Create(Module + ".shortHookCount_prev_eq_iff"), H("shortHookCount_prev_eq_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covercolumns-bottom-mem-weakcovercolumns"),
                DeclarationHandle.Create(Module + ".bottom_mem_weakCoverColumns"), H("bottom_mem_weakCoverColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
