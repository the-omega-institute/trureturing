using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class RamifiedThreeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At a positive power of three, unrestricted permutation tuples are counted by the ring size times four times the cube of the reduction kernel size.",
        H("Cubic permutation counts at powers of three"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("p3-perm-card"),
                DeclarationHandle.Create("D5/S3/Algebra/FiniteRings/Telveenus/RamifiedThree.p3_perm_card"),
                H("Unrestricted permutation count at three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let R be the quadratic algebra modulo 3ᵉ with e > 0, and let K be the "
                    + "size of the kernel of reduction to 𝔽₃. The number of coefficient tuples "
                    + "whose evaluation is bijective is |R| · 4K³. The cubic coefficient may "
                    + "vanish, and every constant is included."))),
                DescribeRole.Theorem))));
}
