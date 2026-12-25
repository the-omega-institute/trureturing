using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AffineCoefficientWitnessesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AffineCoefficientWitnesses";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coefficient collision and a two-axis nonfactorization in the affine image.",
        H("Affine coefficient collision and axis non-factorization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("constants-translations-coefficient-collision"),
                DeclarationHandle.Create(Gid + ".constants_translations_coefficient_collision"),
                H("The sums of all constants and all translations give the same matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the constant sum, exactly one shift sends the input to the requested output. "
                    + "For translations, shifting a fixed input permutes the possible outputs. Each "
                    + "matrix entry in both sums is therefore one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-superposition-slice-nonfactorization"),
                DeclarationHandle.Create(Gid + ".affine_superposition_slice_nonfactorization"),
                H("A two-output superposition has a non-product two-axis slice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix the input to two affine maps and use two nonzero complex coefficients. "
                    + "Suppose their outputs agree on the third axis and differ on each of the first two. "
                    + "At the common third coordinate, the two occupied positions give a nonzero diagonal "
                    + "product while the two crossed positions have zero amplitude. A product of one-axis "
                    + "amplitudes would make those products equal.")),
                    Paragraph(Text(
                        "For the book example, the maps with codes 1344 and 1349 send the zero input "
                        + "to (0,0,0) and (1,1,0), respectively. The coefficients one over the square root "
                        + "of two and the imaginary unit over the square root of two are both nonzero. "
                        + "The general theorem applies at third coordinate zero."))),
                DescribeRole.Theorem))));
}
