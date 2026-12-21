using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.SaganSundaramEL;

internal sealed class SaganBottomAtomsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sagansundaram2026orderedsetpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sorting each target block and slicing it into d-element blocks gives the unique minimum-inversion atom below the target.",
        H("The least bottom edge of an interval"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("divisible-sorted-atom-minimum"),
                DeclarationHandle.Create(Module + ".sortedAtomBelow_unique_minimum"),
                H("Unique minimum bottom label"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("List each target block in increasing order and retain the proper prefixes at multiples of d. The resulting atom lies below the target. Its bottom label counts inversions across the source blocks. Every competing atom has those across distinct target blocks and at least one additional inversion within a target block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("divisible-sorted-atom-first-cover"),
                DeclarationHandle.Create(Module + ".sortedAtomBelow_first_cover_increases"),
                H("First merges from the sorted atom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For d > 0 and n = dm, every cover from the sorted atom with endpoint at or below the target determines a unique separator. This separator is a good cut. Its strict label is N−g, where N is n choose two and g counts good cuts to its right. Both the strict and weak first-merge labels are strictly greater than the bottom label of the sorted atom."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("divisible-other-atom-bad-first-cover"),
                DeclarationHandle.Create(Module + ".other_atom_has_bad_first_cover"),
                H("A feasible descent from every other atom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For d > 0 and n = dm, every atom below the target that differs from the sorted one has a bad cut whose deletion gives an actual cover at or below the target. Its strict first-merge label is b, the number of bad cuts to its right. Both the strict and weak first-merge labels are strictly less than the bottom label of this atom."))),
                DescribeRole.Theorem))));
}
