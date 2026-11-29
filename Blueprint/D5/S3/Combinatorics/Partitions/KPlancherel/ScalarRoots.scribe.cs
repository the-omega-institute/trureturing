using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ScalarRootsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Twin and shifted-mirror cancellation isolate the boundary-root terms. The reciprocal-factorial lowering identity expands the degree times a scalar value as a sum of fixed-root lowerings.", H("ScalarRoots"), Blocks(
            Paragraph(Text("Twin and shifted-mirror cancellation isolate the boundary-root terms. The reciprocal-factorial lowering identity expands the degree times a scalar value as a sum of fixed-root lowerings.")),
            Describe.Lean(DescribeId.Create("scalarroots-boundedweight"),
                DeclarationHandle.Create(Module + ".boundedWeight"), H("boundedWeight"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightroots"),
                DeclarationHandle.Create(Module + ".weightRoots"), H("weightRoots"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue"),
                DeclarationHandle.Create(Module + ".weightValue"), H("weightValue"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightboundary"),
                DeclarationHandle.Create(Module + ".weightBoundary"), H("weightBoundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightroots-twin-sdiff"),
                DeclarationHandle.Create(Module + ".weightRoots_twin_sdiff"), H("weightRoots_twin_sdiff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue-transfer-to-boundary"),
                DeclarationHandle.Create(Module + ".weightValue_transfer_to_boundary"), H("weightValue_transfer_to_boundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-mirrorcolumns"),
                DeclarationHandle.Create(Module + ".MirrorColumns"), H("MirrorColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue-zero-of-mirror-columns"),
                DeclarationHandle.Create(Module + ".weightValue_zero_of_mirror_columns"), H("weightValue_zero_of_mirror_columns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-exitcolumns"),
                DeclarationHandle.Create(Module + ".ExitColumns"), H("ExitColumns"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("scalarroots-cutoff-mirror-or-exit"),
                DeclarationHandle.Create(Module + ".cutoff_mirror_or_exit"), H("cutoff_mirror_or_exit"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-evalfiniteroots-powerset"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_powerset"), H("evalFiniteRoots_powerset"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-weightvalue-integerrows"),
                DeclarationHandle.Create(Module + ".weightValue_integerRows"), H("weightValue_integerRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-evalfiniteroots-lower-sum"),
                DeclarationHandle.Create(Module + ".evalFiniteRoots_lower_sum"), H("evalFiniteRoots_lower_sum"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scalarroots-twin-eval-zero"),
                DeclarationHandle.Create(Module + ".eval_zero"), H("RootTwin.eval_zero"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
