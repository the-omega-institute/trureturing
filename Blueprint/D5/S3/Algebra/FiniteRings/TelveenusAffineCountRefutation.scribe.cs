using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings;

internal sealed class TelveenusAffineCountRefutationDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/telveenus2026permutationpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full affine counts at moduli 5 and 25 refute Telveenus's Conjecture 19.",
        H("Telveenus's linear complete permutation polynomial count"),
        Blocks(
            Describe.Lean(DescribeId.Create("linear-complete-count"),
                DeclarationHandle.Create(Module + ".claim"), H("Conjecture 19"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For each prime p > 3, the conjecture asserts that a constant c "
                        + "depending only on p gives the full count c p^(2e − 2) at "
                        + "every natural exponent e, including zero.")),
                    Paragraph(Text(
                        "The counted objects are formal polynomials AX + B of degree one "
                        + "over (Z/p^e Z)[t]/(t² + 3), where t corresponds to i + j + k "
                        + "in the paper. Evaluation of both AX + B and (A + 1)X + B "
                        + "must be bijective."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("linear-complete-count-refutation"),
                DeclarationHandle.Create(Module + ".result"), H("A counterexample at p = 5"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "An affine evaluation is bijective exactly when its slope is a unit. "
                        + "For A = w + at, test the norms w² + 3a² and (w + 1)² + 3a² "
                        + "for invertibility modulo p^e. At moduli 5 and 25 the tests "
                        + "select 23 and 575 slopes, respectively.")),
                    Paragraph(Text(
                        "Every admissible slope admits all p^(2e) constants. Evaluation "
                        + "at 0 gives B, and evaluation at 1 then determines A. The "
                        + "full counts are 575 and 359,375. The claimed multiplier "
                        + "of 25 would instead give 14,375 at exponent two.")),
                    Paragraph(Text(
                        "Programme-2 counts slopes. Equivalently, this is the count "
                        + "with B fixed to zero, one affine map per class modulo "
                        + "addition of an output constant. Its multiplier at p = 5 "
                        + "is 25, while the full count has multiplier 625."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("telveenus-2026-linear-complete-permutation-count"),
                    ResolutionKind.Refuted)))));
}
