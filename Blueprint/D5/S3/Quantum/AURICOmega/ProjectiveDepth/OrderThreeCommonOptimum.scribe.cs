using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class OrderThreeCommonOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/OrderThreeCommonOptimum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth inference for a common group of order three", H("Depth inference for a common group of order three"), Blocks(
            Describe.Lean(DescribeId.Create("order-three-common-depth-optimum"),
                DeclarationHandle.Create(Owner + ".common_order_three_single_optimal"),
                H("The compressed success value"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The fiber law depends on the difference of the oriented left and right residues only. Its zero class gives the optimal equal-prior decision."))),
                DescribeRole.Theorem))));
}
