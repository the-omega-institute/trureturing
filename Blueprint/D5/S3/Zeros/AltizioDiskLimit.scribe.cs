using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class AltizioDiskLimitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/AltizioDiskLimit.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/altizio2025stern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum modulus of the normalized geometric sum on Altizio’s disk tends to 2π.",
        H("The limit in Altizio’s Remark 4"),
        Blocks(
            Describe.Lean(DescribeId.Create("altizio-normalized-score"),
                DeclarationHandle.Create(Prefix + "score"),
                H("Normalized modulus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Divide the length n geometric sum by its argument and "
                    + "take the modulus. The closed disk of radius one centered at two avoids "
                    + "zero, so continuity and compactness give a minimum at every length."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("altizio-normalized-disk-limit"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Convergence to twice pi"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Write A for twice pi and t for A divided by n. At a "
                    + "minimum no greater than A, the geometric sum identity and Bernoulli’s "
                    + "inequality bound the modulus of the argument by 1 + 6t. For n at least A, the lower bound "
                    + "from Remark 3(2) now gives at least A divided by 1 + 6t. The same bound holds if the minimum exceeds A. For the upper "
                    + "bound choose argument t and radius 1 + t²/(1 − 2t²). The cosine bound "
                    + "places this point in the disk for small t. Its nth power is real. "
                    + "Summing the radial geometric progression and bounding the distance "
                    + "to one by the imaginary part give an upper bound of A divided by "
                    + "(1 − 2t² − At)(1 − t²/6). Both bounds tend to A."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("altizio-normalized-disk-limit"),
                    ResolutionKind.Proved))), []));
}
