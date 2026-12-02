using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsWeakLengthDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inversion inclusion and left weak comparison", H("Inversion inclusion and left weak comparison"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-weaklength-inversionlength-comp-symm"),
                DeclarationHandle.Create(Root + "inversionLength_comp_symm"), H("Length of the relative permutation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Its inversions correspond bijectively to unordered position pairs on which the inputs disagree. Order the pair by its values in the first permutation to obtain a position pair of the relative permutation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-weaklength-leftweakle-iff-length"),
                DeclarationHandle.Create(Root + "leftWeakLE_iff_length"), H("The left weak length criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The symmetric-difference count gives length additivity exactly when the first inversion set is contained in the second. The relative permutation multiplies the first on the left."))), DescribeRole.Theorem))));
}
