using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class OrbitCoverageDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/OrbitCoverage";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Permutation orbits of normalized cores", H("Permutation orbits of normalized cores"), Blocks(
            Describe.Lean(DescribeId.Create("orbitcoverage-core-permutations-complete"),
                DeclarationHandle.Create(Module + ".core_permutations_complete"), H("core_permutations_complete"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The permutation enumeration contains every relabelling of the last five core positions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orbitcoverage-orbit-mask-sound"),
                DeclarationHandle.Create(Module + ".orbit_mask_sound"), H("orbit_mask_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A bit set in the orbit mask certifies a relabelling of a representative core."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orbitcoverage-test-bit-code-mask"),
                DeclarationHandle.Create(Module + ".test_bit_code_mask"), H("test_bit_code_mask"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A bit of the mask is set exactly when its index occurs in the input list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orbitcoverage-orbit-codes-append"),
                DeclarationHandle.Create(Module + ".orbit_codes_append"), H("orbit_codes_append"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The orbit code list of concatenated representatives is the concatenation of the two orbit code lists."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orbitcoverage-code-mask-append"),
                DeclarationHandle.Create(Module + ".code_mask_append"), H("code_mask_append"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The mask of two concatenated code lists is the bitwise union of their masks."))), DescribeRole.Theorem))));
}
