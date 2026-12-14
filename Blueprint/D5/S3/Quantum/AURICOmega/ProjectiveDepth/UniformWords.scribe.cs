using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class UniformWordsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform words on the two gate sides.", H("Uniform words on the two gate sides"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-word-side-mass"),
                DeclarationHandle.Create(Owner + ".uniform_word_class_law"),
                H("The side law counts actual words"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Words of depth d each have probability (1/8)^d. The side law sums the probabilities of words whose quaternion product lies in a given signed projective class."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hurwitz-bilateral-word-expectation"),
                DeclarationHandle.Create(Owner + ".uniform_bilateral_word_expectation"),
                H("Counting two independently sampled side words"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The expectation of any real function of the two endpoint classes uses the product of the two side laws."))),
                DescribeRole.Theorem))));
}
