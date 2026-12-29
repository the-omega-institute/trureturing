using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class BooleanBlockWithheldScheduleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/BooleanBlockWithheldSchedule.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One starting table realizes three sharp common-query lengths when one output label is withheld.",
        H("Common queries for a withheld Boolean block label"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-withheld-schedule-lengths"),
                DeclarationHandle.Create(Owner + "sharp_schedule_lengths"), H("Three exact lengths for the same starting table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a nonempty finite family of hidden blocks with even row counts Rᵢ ≥ 4 and m ≥ 1 output bits. A single starting table answers zero at an omitted input and at a different fixed first query. Each target takes a common unit-vector value away from the omitted input and an arbitrary label there.")),
                    Paragraph(Text("The common schedule starts at the fixed query and omits the withheld input. Each completion chooses one nearest destination before its run. A correct answer leaves the tables idle. At an error the chosen old visited row must differ from the destination. The minimum common lengths are m for correctness at the omitted input, m + 1 for correctness there and at all displayed inputs, and the sum of the Rᵢ/2 − 1 terms plus m for correctness on the full product.")),
                    Paragraph(Text("For the first two endpoints, all queries can repeat the first one. To change several bits of the omitted output while the first query uses the same address, set the distinguished output bit last. One hidden edit can then separate the two addresses. With one output bit, a second initially zero output address gives the extra query needed to settle the displayed label. In the full schedule the singleton-output case uses a second visible query to reach that address, then visits the remaining differing hidden rows.")),
                    Paragraph(Text("The nearest realization fixes the address of the omitted input for each nonconstant completion. For multiple output bits the all-true completion forces m outer edits at that address, and a corrected displayed answer needs a further change. For the full product, the maximum nearest row distance gives the length lower bound. The construction supplies a path for each completion of one common query list."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("restricted-withheld-labels"),
                DeclarationHandle.Create(Owner + "restricted_labels"), H("A restriction to correcting the currently wrong bit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose every initial outer row is zero or a fixed unit vector. Permit any legal hidden edit, and permit an output edit only at a coordinate that currently disagrees with the displayed unit-vector label. Every resulting label belongs to that same pair, at the omitted point and at any other input."))),
                DescribeRole.Theorem)),
        []));
}
