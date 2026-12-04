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
                "For a rank-four basis whose shifts have loss at most c, where 14≤c≤23, the sum of the cap-dependent occupancy charges over the two signs of the majority edits is at most the total loss of the four shifts. Each charge comes from the corresponding three-slice bounds."),
            Claim("wrappedCases_complete", "Completeness of the wrapped occupancy lists",
                "The finite list of wrapped cases contains each pair of positive, nonincreasing occupancy lists that satisfies the cardinality, cap-cost and spread constraints in the theorem."),
            Claim("wrapped_partition_implication24", "The wrapped partition inequality",
                "For a wrapped pair of lists and admissible numbers of horizontal and transverse shifts, take the horizontal cap plus the smaller of the transverse per-shift bound and the cross-fiber pair bound. Also cap the sum by the total number of pairs. The result is at most (M−24)(h+k)+576, where M is the combined occupancy and h and k are the shift counts. The finite check uses the breakpoints of the transverse bound."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
