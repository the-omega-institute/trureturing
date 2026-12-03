using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hypercube;

internal sealed class LiminalBurningFixedCapacityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/bonato2025liminalburning");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For capacity k at least two and dimension n at least four times k plus five, the persistent burning time is n minus one.",
        H("Exact liminal burning at fixed capacity in sufficiently large cubes"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-k-burning-time-eq"),
                DeclarationHandle.Create(Module + ".fixed_k_burning_time_eq"),
                H("Exact fixed-capacity time"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "Assume k ≥ 2 and n ≥ 4k + 5. The Arsonist wins in n − 1 rounds by the uniform upper "
                        + "bound. The Saboteur prevents completion in n − 2 rounds using a prescribed-rank "
                        + "antichain on the coordinates other than a marker chosen from the opening.")),
                    Paragraph(Text(
                        "The rank and incomparability conditions keep the intended later menus fresh. The lower "
                        + "strategy tracks surviving top-rank vertices through every eligible reply. Upward closure "
                        + "of winning horizons gives the exact time n − 1."))),
                DescribeRole.Theorem))));
}
