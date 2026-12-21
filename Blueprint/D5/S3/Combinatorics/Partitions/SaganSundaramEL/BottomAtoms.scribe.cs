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
                    Paragraph(Text("For d > 0 and n = dm, the first feasible merge from the sorted atom has a strict label above the bottom label. Every such merge deletes a good cut. The weak label agrees with the strict label at the first merge because the source rank there is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("divisible-other-atom-bad-first-cover"),
                DeclarationHandle.Create(Module + ".other_atom_has_bad_first_cover"),
                H("A feasible descent from every other atom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("An atom below the target that differs from the sorted one has an inversion across adjacent source blocks within a single target block. Its corresponding bad cut can be removed on the way to the target and has first-merge label below the bottom label."))),
                DescribeRole.Theorem))));
}
