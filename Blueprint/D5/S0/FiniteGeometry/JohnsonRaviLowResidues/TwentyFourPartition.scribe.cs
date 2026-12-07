using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFourPartitionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fiber loss charges and a finite inequality for wrapped occupancies.",
        H("Occupancy charges and wrapped overlap bounds"),
        Blocks(
            Claim("cap_edit_budget", "Fiber charges for both edit signs",
                "For an independent family of four shifts whose losses are at most c, the sum of the cap-dependent occupancy charges over the two signs of the majority edits is at most the total loss of the four shifts. Caps at most 14 use the row at 14, caps from 15 through 23 use their checked three-slice bounds, and caps at least 24 give zero charges."),
            Claim("wrappedCases_complete", "Classification of the wrapped occupancy lists",
                "For caps from 14 through 23, a pair is in the finite list of wrapped cases exactly when both lists are nonincreasing with entries from 1 through 40, the first mass is 57 plus the second, the joint charge is at most four times the cap, and the two largest-minus-third-largest spreads sum to at most 23. For each spread, a missing first or third occupancy is read as zero.",
                "The bounded partition generator takes the part cost as a parameter. Each step chooses a positive head within the occupancy cap, uses it as the cap for the tail, and deducts its mass and charge. The outer enumeration sets the two masses and the joint charge budget and filters by the spread bound."),
            Claim("wrapped_partition_implication24", "The wrapped partition inequality",
                "For a wrapped pair of lists and admissible numbers of horizontal and transverse shifts, take the horizontal cap plus the smaller of k times the transverse per-shift cap and the cross-fiber pair cap. Also cap the sum by the total number of pairs. The result is at most (M−24)(h+k)+576, where M is the combined occupancy and h and k are the shift counts. The finite check uses the shared affine breakpoint bound with offset 576."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
