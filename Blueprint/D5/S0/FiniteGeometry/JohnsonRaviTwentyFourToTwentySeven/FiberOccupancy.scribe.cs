using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven;

internal sealed class JohnsonRaviTwentyFourToTwentySevenFiberOccupancyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Basis-direction loss controls ternary fiber occupancy", H("Basis-direction loss controls ternary fiber occupancy"),
        Blocks(
            Claim("rankFour_fiber_occupancy", "Minority occupancy in each rank-four fiber",
                "In coordinates on the span of the independent shifts, a fiber contributes one loss per standard axis. Split the grid into three slices along the last axis. Earlier losses add over the slices, while the last loss is at least the spread of their occupancies. The rank-four profile forces at least 30 losses when the minority occupancy is between 28 and 40."),
            Claim("rankFive_rounding_error", "Error in majority rounding of rank-five fibers",
                "Apply the same slice recurrence one rank higher. Below 58 losses, the fiber loss is at least twice the minority occupancy. The chosen shifts preserve the fibers, so the losses add across them. A total loss budget of 42 changes at most 21 points when rounding to full cosets."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-24-27-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
}
