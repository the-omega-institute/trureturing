using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class RamifiedTwoDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unrestricted complete permutation count vanishes at every positive power of two.",
        H("The obstruction to completeness at powers of two"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("p2-complete-card"),
                DeclarationHandle.Create("D5/S3/Algebra/FiniteRings/Telveenus/RamifiedTwo.p2_complete_card"),
                H("Zero complete count at two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For e > 0, the quadratic algebra modulo 2ᵉ has no coefficient tuple "
                    + "for which both Ax³ + Bx² + Cx + D and Ax³ + Bx² + Cx + D + x "
                    + "evaluate bijectively. The count ranges over all four coefficients."))),
                DescribeRole.Theorem))));
}
