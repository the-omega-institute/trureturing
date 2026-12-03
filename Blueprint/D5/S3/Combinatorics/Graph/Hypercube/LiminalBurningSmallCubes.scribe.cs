using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hypercube;

internal sealed class LiminalBurningSmallCubesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/bonato2025liminalburning");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At capacities three and four, the persistent burning times in dimensions four, five and six are four, five and five.",
        H("Three- and four-liminal burning on small hypercubes"),
        Blocks(
            Describe.Lean(DescribeId.Create("star"),
                DeclarationHandle.Create(Module + ".star"),
                H("Opening menu for the Saboteur"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "The opening menu consists of the empty vertex and k − 1 coordinate singletons. A reply "
                        + "translates the board so that the first ignition is at the empty vertex. The opening and "
                        + "second menus force the next eligible ignition to have normalized weight two, including "
                        + "any old reveal still eligible."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("burning-numbers"),
                DeclarationHandle.Create(Module + ".burning_numbers"),
                H("Exact times in dimensions four through six"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "For each k equal to three or four, the least winning horizons on the four-, five- and "
                        + "six-cubes are 4, 5 and 5 respectively. The Saboteur's checked menus leave at least two survivors "
                        + "before the last ignition of each excluded horizon. The five-dimensional face supplies "
                        + "the early menus in dimensions five and six.")),
                    Paragraph(Text(
                        "On the six-cube, normalize the first three ignitions. After the fifth spread their fires "
                        + "leave at most two survivors. When there are two, precisely two vertices unburned after "
                        + "the fourth spread have closed unit neighborhoods missing both. With capacity at least "
                        + "three, the Arsonist can choose a fourth ignition that reaches a survivor when one is "
                        + "needed, and finish in round five."))),
                DescribeRole.Theorem))));
}
