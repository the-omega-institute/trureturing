using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class UniformAffineEntropyDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/UniformAffineEntropy";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The uniform prior on the original cell gives two output Shannon bits per active affine axis.",
        H("Uniform output entropy and rank drops"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-affine-output-entropy-bits"),
                DeclarationHandle.Create(Gid + ".uniform_affine_output_entropy_bits"),
                H("Uniform cell input gives exactly two bits per live axis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each realized output has the same number of preimages, so its mass is the "
                    + "reciprocal of the image cardinality. The image has four possibilities for "
                    + "each live axis. Summing the Shannon entropy atoms over that image and "
                    + "converting to bits gives twice the number of live axes."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For a map and its post-composition, apply the theorem twice with the same "
                + "original uniform input. Subtracting shows that each lost axis reduces "
                + "this output entropy by two bits.")))));
}
