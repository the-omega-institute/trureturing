using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergSixPartPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.";
    private static readonly LibraryNoteRef Prellberg =
        LibraryNoteRef.Create("D5/L/Combinatorics/prellberg2026positivity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First differences required for the corrected quotient of the six-part Gaussian census.",
        H("Positivity of the six-part quotient"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-part-residual-first-differences"),
                DeclarationHandle.Create(Owner + "residual_positive_of_gaussian_first_differences"),
                H("Reduction to Gaussian first differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume n≥9 and gcd(n,6)=3, and write a=n−6. In the formal "
                    + "polynomial correction, replace the prescribed factor S(a+7,1) "
                    + "by the auxiliary factor S(4a+1,1). The auxiliary correction minus "
                    + "the original correction factors as the six-term geometric sum "
                    + "times a polynomial with nonnegative coefficients. The statistic "
                    + "uses the original n+1-vertex chains. In "
                    + "the lower half, first differences of the auxiliary correction "
                    + "occur exactly at multiples of three through a. Increasing the "
                    + "last cut gives a rank injection through a, and the cut "
                    + "(0,0,s,s,s) at rank 3s is outside its image. It therefore "
                    + "suffices to prove nonnegative Gaussian first differences at "
                    + "ranks t with a<t and 2t≤5a−5. Division by the six-term sum "
                    + "accumulates these differences in steps of six, and reflection "
                    + "supplies the upper half.")))),
            Describe.Lean(DescribeId.Create("six-part-residual-positive-quotient"),
                DeclarationHandle.Create(Owner + "residual_quotient_positive"),
                H("Nonnegative integral residual quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Prellberg),
                Blocks(Paragraph(Text(
                    "For every total n at least nine with gcd(n,6)=3, this is the "
                    + "m=6 restriction of the A,H construction in Prellberg's equation "
                    + "(2). Theorem 2 gives an integral quotient and coefficientwise "
                    + "nonnegativity because 6 is neither 2 nor n−2. The first "
                    + "differences of the five-row Gaussian polynomial meet the bound "
                    + "for the centered quotient, so this result supplies the input "
                    + "to the repository-derived endpoint balance and packet statistic.")))))));
}
