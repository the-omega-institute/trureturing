using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Riordan.Exponential;

internal sealed class CoordinatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Riordan/Exponential/Coordinates.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/he2026exponentialfiberproducts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The group law and simultaneous diagonalization in common-substitution coordinates.",
        H("Common-substitution coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coordinates"), DeclarationHandle.Create(Owner + "Coordinates"),
                H("Coordinate tuples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A tuple has one complex formal substitution with zero constant and nonzero linear coefficient and a unit multiplier per residue. In a product xy the substitution is Fᵧ composed with Fₓ, and the multiplier in residue r is Aₓ,ᵣ times Aᵧ,ᵣ composed with Fₓ."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exists-conjugator"), DeclarationHandle.Create(Owner + "exists_conjugator"),
                H("Simultaneous diagonalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "One coordinate tuple built from the finite averages intertwines all elements of a finite group representation with their linear substitutions and constant multipliers. It is invertible because its substitution slope and multiplier constants are all one."))),
                DescribeRole.Theorem)),
        []));
}
