using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.RecordWriting;

internal sealed class SharpThreeRecordCostDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Information/RecordWriting/SharpThreeRecordCost.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/chung2026thermodynamicobjectivity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cost of making a uniform event readable on three classical bits.",
        H("Collective writing on three registers"),
        Blocks(Describe.Lean(
            DescribeId.Create("sharp-three-record-cost-limit"),
            DeclarationHandle.Create(Module + "three_record_cost_ratio_tendsto"),
            H("The sharp weak-recording coefficient"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "The three bits start uniform in each branch. Each bath uses shared rates "
                + "over the spectator coordinates. Either branch may interleave local baths "
                + "and joint reversible permutations. Centered logarithmic densities and the "
                + "eight-point root polytope bound the product of averaged activity and averaged "
                + "entropy charge uniformly over all finite schedules. A common majority "
                + "permutation after one locally pumped bit attains the limiting coefficient. "
                + "The infimum of this cost divided by squared readout contrast tends to two."))),
            DescribeRole.Theorem))));
}
