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
                Blocks(Paragraph(Text("A bit set in the orbit mask certifies a relabelling of a representative core."))), DescribeRole.Theorem))));
}
