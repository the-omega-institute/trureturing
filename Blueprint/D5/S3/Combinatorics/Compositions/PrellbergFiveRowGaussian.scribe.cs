using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergFiveRowGaussianDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.";
    private static readonly LibraryNoteRef Zanello =
        LibraryNoteRef.Create("D5/L/Algebra/zanello2014koh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered interval decompositions of fixed-height Gaussian polynomials.",
        H("First differences for five-row Gaussian polynomials"),
        Blocks(
            Describe.Lean(DescribeId.Create("prellberg-gaussian-width-product"),
                DeclarationHandle.Create(Owner + "gauss_width_product"),
                H("Gaussian product with the denominator cleared"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Zanello),
                Blocks(Paragraph(Text(
                    "For height b and width a, multiply the Gaussian polynomial by the "
                    + "product of qᶦ−1 for 1≤i≤b. The result is the product of qᵃ⁺ᶦ−1 "
                    + "over the same indices. Apply "),
                    Ref("D5/S3/Combinatorics/GaussianQuotient/OkadaPreMergedNonPalindromic.factorial_identity"),
                    Text(" at (a+b, b). Split the q-factorial at a and cancel the "
                    + "initial factor, whose constant coefficient is one. Reversing "
                    + "the sign of each of the b remaining factors on both sides "
                    + "gives the displayed product identity.")))),
            Describe.Lean(DescribeId.Create("prellberg-five-row-first-differences"),
                DeclarationHandle.Create(Owner + "gauss_five_first_differences"),
                H("Nonnegative first differences through the center"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Zanello),
                Blocks(Paragraph(Text(
                    "The coefficients of (1−q) times the Gaussian polynomial of a "
                    + "five-row rectangle of width a are nonnegative at ranks t with "
                    + "2t≤5a. The proof uses the height-two, height-three, and height-five "
                    + "specializations of Zeilberger’s KOH identity as presented by "
                    + "Zanello. Each recurrence is verified by clearing "
                    + "the Gaussian product denominators and checking a polynomial "
                    + "identity. Products of two centered intervals decompose into "
                    + "intervals with the summed center. The recurrences and their "
                    + "finite initial widths then give a decomposition into intervals "
                    + "centered at rank 5a/2.")))))));
}
