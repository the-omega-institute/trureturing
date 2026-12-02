using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class FixedReadingCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/FixedReadingCoordinates";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which point and displacement recover an observation whose identity translation can move it?",
        H("Coordinates on the fixed support of an equivariant reading"),
        Blocks(
            Paragraph(Text("For a point x, move backwards by its observed group value. " +
                "Right equivariance gives the resulting point a zero reading. Moving forwards " +
                "by the same value then gives the identity translate of x.")),
            Describe.Lean(DescribeId.Create("fixed-reading-coordinates"),
                DeclarationHandle.Create(Module + ".fixed_coordinates_iff"),
                H("Uniqueness of the zero-reading representative and displacement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A point z fixed by the identity has reading zero and " +
                    "reaches the identity translate of x by displacement a exactly at the " +
                    "canonical origin and the observed displacement. To recover these coordinates " +
                    "from the endpoint, read its value and undo that displacement. Associativity " +
                    "of translation suffices, including for a noncommutative group.")))),
            Paragraph(Text("For a finite example, take three copies of each point in three " +
                "regular orbits of the permutation group on three letters. Every translation " +
                "lands in the first copy. The regular coordinate on that copy gives the " +
                "displacement, while the orbit distinguishes three possible origins. " +
                "The 54 points therefore have 18 distinct coordinate pairs. " +
                "[Claim and non-unital boundary](https://github.com/the-omega-institute/trureturing/issues/35879#issuecomment-7255247245)"))),
        []));
}
