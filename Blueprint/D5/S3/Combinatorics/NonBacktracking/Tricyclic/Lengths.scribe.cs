using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class LengthsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/Lengths.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simplicity imposes positive lengths, loops of length at least three, and at most one unit edge in each nonloop parallel class.",
        H("Normalization of parallel lengths"),
        Blocks(
            Describe.Lean(DescribeId.Create("admissible-lengths"),
                DeclarationHandle.Create(Prefix + "AdmissibleLengths"), H("Simple subdivision constraints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The positive lengths satisfy the loop and parallel-class requirements."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("admissible-of-base-le"),
                DeclarationHandle.Create(Prefix + "admissible_of_base_le"), H("Base lengths imply admissibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every tuple above its row base satisfies these constraints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalize-lengths"),
                DeclarationHandle.Create(Prefix + "normalize_lengths"), H("Parallel-edge normalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Permuting only same-endpoint edges gives a tuple above the base and preserves both the total and the homogeneous numerator."))), DescribeRole.Theorem))));
}
