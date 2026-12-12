using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesSignsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Leg patterns determine signs on increasing lists and inversion parity extends them to ordered lists.",
        H("The alternating sign function on spike endpoints"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("endpoint-sign-function"),
                DeclarationHandle.Create(Module + ".chiList"),
                H("Signs on endpoint lists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Number the endpoints in order a₁, b₁, continuing through a₆, b₆. The sign for a list with "
                            + "distinct entries is its inversion parity times the sign of the increasing list. A repeated "
                            + "endpoint gives zero.")),
                    Paragraph(Text("For a transversal, the masks 0, 15, 51 and 60 have sign zero. Otherwise take the sign of the "
                            + "sum of the alternating coefficients on selected second endpoints, assigning positive sign when "
                            + "this sum is zero. A list meeting five distinct legs uses the missing leg and the position of "
                            + "the second entry of the doubled leg to determine its sign. All other leg counts have sign zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("adjacent-endpoint-swap"),
                DeclarationHandle.Create(Module + ".chi_adjacent"),
                H("Every adjacent swap changes the sign"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any prefix, suffix and pair of endpoints, swapping the pair negates the sign. A repeated "
                            + "entry makes both signs zero. With distinct entries, sorting gives the same increasing list and "
                            + "the inversion count changes parity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repeated-endpoint-sign"),
                DeclarationHandle.Create(Module + ".chi_repeated"),
                H("Repeated endpoints have zero sign"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Every list with a repeated endpoint has sign zero. This gives the zero-sign case for a "
                            + "noninjective tuple in the basis correspondence."))),
                DescribeRole.Theorem))));
}
