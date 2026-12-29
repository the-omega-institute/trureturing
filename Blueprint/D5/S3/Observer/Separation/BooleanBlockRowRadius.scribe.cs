using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class BooleanBlockRowRadiusDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/BooleanBlockRowRadius.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largest distance from an initial Boolean block-table state to a nearest realization of its target has an exact formula.",
        H("Row-edit radius of Boolean block tables"),
        Blocks(
            Describe.Lean(DescribeId.Create("boolean-block-row-radius"),
                DeclarationHandle.Create(Owner + "sharp_radius"), H("Exact nearest-realization radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("There are m hidden tables of sizes Rᵢ at least two, on disjoint blocks forming the full Cartesian product, and n output tables reading all m hidden bits. Both table families are nonempty. An edit changes one hidden row or one output bit at one address. Every initial state and realizable target admit a representation within Σᵢ⌊Rᵢ/2⌋ + n·2ᵐ − 1 edits, and some initial state and target require at least that many edits. A budget works uniformly exactly when it is at least this threshold.")),
                    Paragraph(Text("Complementing a hidden table and reindexing the output addresses preserves the prediction. Choose each orientation to bound hidden edits by its floor-half size. If the output distance and the hidden bound are both saturated and the output varies, flip a sensitive coordinate. This matches at least two output bits and adds at most one hidden edit. A constant target can use nearest constant hidden tables and one updated output address.")),
                    Paragraph(Text("For attainment, start with all rows false. The target uses near-balanced hidden splits and one output coordinate that signals a nonzero hidden address. All remaining output coordinates are constant true. Every hidden block is active. The contextual partition of that block forces its split up to complement, and every hidden address is reached. Exactly one outer bit therefore matches the all-false initial state.")),
                    Paragraph(Text("The stated hypotheses restrict the radius formula. With no hidden blocks the radius is n. With no outputs it is zero. One hidden block of size one and two output bits gives radius two, whereas the displayed formula gives three."))),
                DescribeRole.Theorem)),
        []));
}
