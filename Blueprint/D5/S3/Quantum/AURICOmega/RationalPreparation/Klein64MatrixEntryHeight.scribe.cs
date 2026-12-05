using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64MatrixEntryHeightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least common denominator of all entries of a two-sheet output follows from the parity of its primitive coordinates.",
        H("Matrix-entry height of a rational two-sheet output"),
        Blocks(Describe.Lean(
            DescribeId.Create("klein64-matrix-entry-height"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight.exact_height"),
            H("Least positive common denominator"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Write the output coordinates as (a/D, b/D), with a and b integers, D positive, "
                    + "and gcd(a,b,D) = 1. The Lean hypothesis gives the equivalent integer certificate "
                    + "au + bv + Dw = 1: Bézout gives it for a primitive triple, and every common divisor "
                    + "divides the left side. The least positive integer that clears every entry of the "
                    + "eight-by-eight rational output matrix equals 4D when both D and b are odd and "
                    + "a is even. In every other case it equals 8D. Every natural multiplier clears all entries exactly when it is a multiple of this denominator. Zero clears them as its zero multiple.")),
                Paragraph(Text(
                    "The potentially nonzero entries have numerators D+b, D−b and a over 8D. "
                    + "A common clearing multiplier must be divisible by 4D, by a Bézout identity "
                    + "for the primitive triple. Testing multiples of 4D leaves precisely the stated "
                    + "parity condition. For (a,b,D) = (0,1,1) the least multiplier is 4, while "
                    + "for (1,0,1) it is 8.")),
                Paragraph(Text(
                    "Positivity of D excludes the zero candidate, which cannot be a positive clearing multiplier. "
                    + "Primitivity is necessary because (a,b,D) = (0,0,2) represents the same rational "
                    + "coordinates as (0,0,1). Its matrix has least denominator 8, while applying the parity "
                    + "formula to the unreduced triple would give 16."))),
            DescribeRole.Theorem))));
}
