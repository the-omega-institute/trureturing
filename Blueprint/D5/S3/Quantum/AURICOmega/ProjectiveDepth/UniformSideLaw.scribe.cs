using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class UniformSideLawDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Residues of independent uniform Hurwitz gates.", H("Residues of independent uniform Hurwitz gates"), Blocks(
            Describe.Lean(DescribeId.Create("uniform-native-depth-residue"),
                DeclarationHandle.Create(Owner + ".zeroResidueMass_formula"),
                H("The zero-residue recurrence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The zero-residue mass starts at one and is replaced by half of its complementary mass at each step. Its value at depth d is (1 + 2(-1/2)^d)/3."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-native-depth-side-law"),
                DeclarationHandle.Create(Owner + ".sideLawAfterMore_formula"),
                H("The probability of each endpoint class"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four axial classes share the zero-residue mass equally. The eight trigram classes share the complementary mass equally."))),
                DescribeRole.Theorem))));
}
