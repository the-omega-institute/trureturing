using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class FourPeriodLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/WordFactorizations/jalan2026pinwheelcovering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Jalan's nonschedulable four-period family and its density limit of 139/120.",
        H("A Lower Bound for Pinwheel Covering with Four Periods"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-period"), DeclarationHandle.Create(Prefix + "fourPeriod"),
                H("The Agent Family"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Three labelled agents have periods 2, 3, and 5 respectively. For a natural number z, "
                    + "add z labelled agents of common period 8z + 1. Distinct labels let agents of the same "
                    + "period cover different slots."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("eight-slot-window"),
                DeclarationHandle.Create(Prefix + "eight_slot_window"),
                H("An Eight-Slot Window Needs Another Agent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Assign each integer slot to one of the three short agents or to an agent in an arbitrary "
                    + "other type. Within any given eight consecutive slots, require the specified gap for "
                    + "each repeated short agent. Some slot of the window then belongs to an agent in the other "
                    + "type, whose gaps are unrestricted. To double a window size w, find a slot that earlier "
                    + "agents cannot cover in each of its two halves. If both slots use the next agent of "
                    + "period w + 1, at least w slots lie between them. Such a block immediately after the first "
                    + "occurrence contains a slot that the earlier agents cannot cover and that is too close "
                    + "for the next agent. Starting with w = 1 removes the periods 2, 3, and 5 in order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-period-no-positive-assignment"),
                DeclarationHandle.Create(Prefix + "four_period_no_positive_assignment"),
                H("The Obstruction Uses Only Positive Slots"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "An assignment on the integers leads to a contradiction as soon as it satisfies the "
                    + "required separations for pairs of slots at or after 1. An assignment on the positive "
                    + "slots alone could be extended by assigning the first short agent everywhere else. "
                    + "This makes the obstruction applicable to the paper's calendar."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-period-nonschedulable"),
                DeclarationHandle.Create(Prefix + "four_period_nonschedulable"),
                H("The Four-Period Instance Has No Schedule"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every natural z, the instance has no schedule in the integer-slot model. "
                    + "The proof only uses slots at or after 1, as in Jalan's positive-slot calendar. "
                    + "Choose a slot d assigned to a long agent in the first eight positive slots. Each "
                    + "of the z successive eight-slot blocks after d contributes another long-agent slot. "
                    + "The z + 1 selected slots lie in the 8z + 1 consecutive slots from d through d + 8z. "
                    + "Any two differ by at most 8z, so distinct selections require distinct long agents. "
                    + "There are only z such agents. At z = 0 the first eight slots already give a contradiction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-period-values"),
                DeclarationHandle.Create(Prefix + "four_period_values"),
                H("The Four Distinct Period Values"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For z > 0, the image of the period function is exactly the set {2, 3, 5, 8z + 1}. "
                    + "The long period is at least 9, so the instance has four distinct positive period values."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-period-density"),
                DeclarationHandle.Create(Prefix + "fourPeriodDensity"),
                H("Density of the Instance"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For each natural z, the density is the rational sum of reciprocals over all labelled agents "
                    + "in the instance."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-period-density-gap"),
                DeclarationHandle.Create(Prefix + "four_period_density_gap"),
                H("Exact Density Deficit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Sum the reciprocal period of each labelled agent. For every natural z the density "
                    + "1/2 + 1/3 + 1/5 + z/(8z + 1) equals 139/120 − 1/(8(8z + 1))."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-period-density-from-below"),
                DeclarationHandle.Create(Prefix + "four_period_density_from_below"),
                H("The Density Limit from Below"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The rational density is strictly less than 139/120 for every natural z and tends to 139/120 "
                    + "as z tends to infinity. The reciprocal deficit is positive and its denominator tends to "
                    + "infinity. Positive z alone therefore supplies nonschedulable instances with four "
                    + "distinct periods at densities arbitrarily close to 139/120."))),
                DescribeRole.Theorem))));
}
