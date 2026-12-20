using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class NonhubDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The estimate applies to arbitrary nonnegative length excesses above the normalized base, with exact row coefficients.",
        H("Uniform comparison of nonhub cores"),
        Blocks(
            Describe.Lean(DescribeId.Create("nonhub-homogeneous"),
                DeclarationHandle.Create(Prefix + "nonhub_homogeneous"), H("Common homogeneous upper bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every nonhub row and nonnegative rational lengths y, the quadratic is at most six times the square of their sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nonhub-translated-upper"),
                DeclarationHandle.Create(Prefix + "nonhub_translated_upper"), H("Translated length envelope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For integer lengths above the base, expand the quadratic and bound its linear term by the largest row gradient and its quadratic excess by the common homogeneous estimate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nonhub-gap"),
                DeclarationHandle.Create(Prefix + "nonhub_gap"), H("Strict large-order gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At total length m≥12, the translated nonhub envelope lies below the hub floor by at least 61/18+(m−12)/6+(m−12)²/9."))), DescribeRole.Theorem))));
}
