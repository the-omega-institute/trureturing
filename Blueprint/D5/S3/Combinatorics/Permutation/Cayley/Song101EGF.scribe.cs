using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song101EGFDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song101EGF";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Formal generating series for exact-maximum 1111 avoidance",
        H("Formal generating series for exact-maximum 1111 avoidance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rankavoidercount-1111-coeff"),
                DeclarationHandle.Create(Module + ".rankAvoiderCount_1111_coeff"),
                H("The fixed-grade coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("Write P(x) = x + x²/2 + x³/6. For every length n and exact maximum k the count is n! times the coefficient of xⁿ in P(x)ᵏ. Factorial normalization turns the binomial recurrence for minimum-block deletion into multiplication by P(x)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bivariateegf-mul-denominator"),
                DeclarationHandle.Create(Module + ".bivariateEGF_mul_denominator"),
                H("The bivariate formal series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("In the ring of formal series in u with coefficients in the formal series in x over the rationals, u marks exact maximum and x marks length exponentially. The series multiplied by 1 − uP(x) is one. The outer constant coefficient of that denominator is one."))),
                DescribeRole.Theorem))));
}
