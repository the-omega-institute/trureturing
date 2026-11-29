using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ScalarCoverWidthsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximizing the width of the transfer forces constant intervals and produces the terminal boundary conditions for the scalar straightening.", H("ScalarCoverWidths"), Blocks(
            Paragraph(Text("Maximizing the width of the transfer forces constant intervals and produces the terminal boundary conditions for the scalar straightening.")),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-constantrows"),
                DeclarationHandle.Create(Module + ".ConstantRows"), H("ConstantRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-of-eq-before"),
                DeclarationHandle.Create(Module + ".of_eq_before"), H("of_eq_before"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-weightvalue-eq-cover-on-exit"),
                DeclarationHandle.Create(Module + ".weightValue_eq_cover_on_exit"), H("weightValue_eq_cover_on_exit"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-coverwidth"),
                DeclarationHandle.Create(Module + ".CoverWidth"), H("CoverWidth"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-source-raise"),
                DeclarationHandle.Create(Module + ".source_raise"), H("source_raise"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-max-coverwidth"),
                DeclarationHandle.Create(Module + ".max_coverWidth"), H("max_coverWidth"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-evalfiniteroots-lower-nonnegative"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_lower_nonnegative"), H("evalFiniteRoots_lower_nonnegative"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarcoverwidths-evalfiniteroots-zero-of-negative-suffix"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_zero_of_negative_suffix"), H("evalFiniteRoots_zero_of_negative_suffix"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
