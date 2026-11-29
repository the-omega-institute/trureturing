using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ScalarLoweringDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Moving a constant-width block up one row interval preserves the signed value after the corresponding adjacent transfers.", H("ScalarLowering"), Blocks(
            Paragraph(Text("Moving a constant-width block up one row interval preserves the signed value after the corresponding adjacent transfers.")),
            Describe.Lean(DescribeId.Create("scalarlowering-weightroots-lower"),
                DeclarationHandle.Create(Module + ".weightRoots_lower"), H("weightRoots_lower"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-weightroots-lower-of-outside"),
                DeclarationHandle.Create(Module + ".weightRoots_lower_of_outside"), H("weightRoots_lower_of_outside"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-transferinterval"),
                DeclarationHandle.Create(Module + ".transferInterval"), H("transferInterval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarlowering-sum-transferinterval"),
                DeclarationHandle.Create(Module + ".sum_transferInterval"), H("sum_transferInterval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-boundedweight-add-interval"),
                DeclarationHandle.Create(Module + ".boundedWeight_add_interval"), H("boundedWeight_add_interval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-boundedweight-sub-interval"),
                DeclarationHandle.Create(Module + ".boundedWeight_sub_interval"), H("boundedWeight_sub_interval"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-coverweight-values"),
                DeclarationHandle.Create(Module + ".coverWeight_values"), H("coverWeight_values"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-coverweight-bounded"),
                DeclarationHandle.Create(Module + ".coverWeight_bounded"), H("coverWeight_bounded"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-transferinterval-self"),
                DeclarationHandle.Create(Module + ".transferInterval_self"), H("transferInterval_self"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarlowering-weightvalue-cover-step"),
                DeclarationHandle.Create(Module + ".weightValue_cover_step"), H("weightValue_cover_step"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
