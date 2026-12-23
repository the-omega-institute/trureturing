using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1212SeriesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1212Series";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The formal series equation",
        H("The formal series equation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("derivative-identity"),
                DeclarationHandle.Create(Module + ".derivative_identity"),
                H("derivative identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The derivative of the general exponential generating series equals the exponential series multiplied by the derivative of the primitive series. The coefficient equality is the binomial transform for positive lengths."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-identity"),
                DeclarationHandle.Create(Module + ".integral_identity"),
                H("integral identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The general series equals one plus the zero-constant formal integral of that product over the rationals."))),
                DescribeRole.Theorem))));
}
