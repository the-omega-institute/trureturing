using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesFieldDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesField";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four binary coordinates carry the field operations used for the spike.",
        H("The sixteen-element field in polynomial coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-polynomial-field"),
                DeclarationHandle.Create(Module + ".F16"),
                H("Bit representation of the field"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Identify a code with the four coefficients in the basis 1, z, z², z³. Addition uses bitwise "
                            + "XOR. Multiplication uses shift and XOR, reducing each fourth-degree term by z⁴ = z + 1. "
                            + "Inversion searches for a code whose product with the input is one, with zero assigned inverse "
                            + "zero.")),
                    Paragraph(Text("The finite law checks establish the field structure used to compute the ranks of the endpoint "
                            + "column spans."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sixteen-field-elements"),
                DeclarationHandle.Create(Module + ".card"),
                H("Cardinality of the explicit field"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("There are sixteen codes, one for every choice of four binary coefficients."))),
                DescribeRole.Theorem))));
}
