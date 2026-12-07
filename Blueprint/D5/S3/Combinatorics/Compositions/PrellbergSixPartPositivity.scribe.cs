using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergSixPartPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.";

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
                    "Write a=n−6. The polynomial obtained by extending each correction "
                    + "chain to length 4a+1 is symmetric in degree 5a. Its difference "
                    + "from the prescribed correction is a multiple of the six-term "
                    + "geometric sum with a nonnegative quotient. In the lower half, "
                    + "first differences of the extended correction occur exactly at "
                    + "multiples of three through a. Increasing the last cut gives a "
                    + "rank injection through a, and the cut (0,0,s,s,s) at rank 3s "
                    + "is outside its image. It therefore suffices to prove nonnegative "
                    + "Gaussian first differences at ranks t with a<t and 2t≤5a−5. "
                    + "Division by the six-term sum accumulates these differences in "
                    + "steps of six, and reflection supplies the upper half.")))),
            Describe.Lean(DescribeId.Create("six-part-residual-positive-quotient"),
                DeclarationHandle.Create(Owner + "residual_quotient_positive"),
                H("Nonnegative integral residual quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every total n at least nine with gcd(n,6)=3, subtract the "
                    + "divisor-three correction from the Gaussian census of the "
                    + "five cuts. The difference equals the six-term geometric sum "
                    + "times an integral polynomial with nonnegative coefficients. "
                    + "This is the six-part case of Prellberg's Theorem 2 in "
                    + "arXiv:2610.26878v1. The first differences of the five-row "
                    + "Gaussian polynomial meet the bound for the centered quotient, "
                    + "so this theorem supplies the input to the endpoint balance "
                    + "and its packet statistic.")))))));
}
