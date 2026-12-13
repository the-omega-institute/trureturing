using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Riordan.Exponential;

internal sealed class ExponentialArraysDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays.";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/Algebra/he2026exponentialfiberproducts");
    private static readonly LibraryNoteRef Precursor =
        LibraryNoteRef.Create("D5/L/Algebra/he2026exponentialmultiple");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic exponential generating columns and their common-substitution coordinates.",
        H("Exponential multiple Riordan matrices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exponential-matrices"), DeclarationHandle.Create(Owner + "ExponentialRaw"),
                H("The raw matrix carrier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Question),
                Blocks(Paragraph(Text(
                    "The carrier is the set of matrices produced by the cyclic column formula of equation (22). Write g(t) = G(t^ℓ), and write each cyclic factor as t times a unit series in t^ℓ. Multiplication on entries is the ordinary matrix product with the sum cut off at the row index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("coordinate-isomorphism"), DeclarationHandle.Create(Owner + "coordinatesEquiv"),
                H("The coordinate isomorphism"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Question, Precursor),
                Blocks(
                    Paragraph(Text(
                        "An array splits into residue blocks with weights (ℓn+r)!. The multiplier is the normalized zeroth column in each block. In residue zero, dividing the normalized first column by the zeroth recovers the common substitution.")),
                    Paragraph(Text(
                        "Consecutive multiplier ratios recover the first ℓ−1 cyclic factors. The remaining factor uses the quotient of the common substitution by X and the ratio of the first and last multipliers. This constructs cyclic symbols for every coordinate tuple, and the weighted column product transports their group law."))),
                DescribeRole.Definition)),
        []));
}
