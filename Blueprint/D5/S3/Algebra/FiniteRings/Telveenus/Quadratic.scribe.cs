using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class QuadraticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The quadratic algebra modulo a nonzero n is the product of the corresponding prime-power algebras.",
        H("Chinese remainder decomposition of the quadratic algebra"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-crt-ring-equivalence"),
                DeclarationHandle.Create("D5/S3/Algebra/FiniteRings/Telveenus/Quadratic.equivPi"),
                H("Quadratic Chinese remainder ring equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a nonzero modulus n, apply the scalar Chinese remainder map to both "
                    + "coordinates of w + at with t² = −3. This gives a ring equivalence with "
                    + "the product of the same quadratic algebras modulo the maximal prime powers "
                    + "dividing n, one factor for each distinct prime divisor."))),
                DescribeRole.Definition))));
}
